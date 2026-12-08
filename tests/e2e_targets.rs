use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use clarity::ast::Target;
use clarity::codegen;
use clarity::compile_path;
use clarity::compile_source;
use clarity::diagnostics::render_diagnostics;
use clarity::types::CheckedProgram;

fn run_cmd_capture(dir: &Path, program: &str, args: &[&str]) -> String {
    let output = Command::new(program)
        .args(args)
        .current_dir(dir)
        .output()
        .unwrap_or_else(|e| panic!("Failed to launch '{}' in {}: {}", program, dir.display(), e));
    if !output.status.success() {
        panic!(
            "Command '{} {}' failed in {} (status {}):\n--- STDOUT ---\n{}\n--- STDERR ---\n{}",
            program,
            args.join(" "),
            dir.display(),
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    }
    String::from_utf8_lossy(&output.stdout).to_string()
}

fn build_and_run_target(program: &CheckedProgram, base_dir: &Path, target: Target) -> String {
    let target_dir = base_dir.join(target.as_str());
    let _ = fs::remove_dir_all(&target_dir);
    let generated = codegen::generate_for_target(program, target);
    generated
        .write_to_dir(&target_dir)
        .expect("write generated target files");

    match target {
        Target::TypeScript => {
            run_cmd_capture(&target_dir, "pnpm", &["install", "--silent"]);
            run_cmd_capture(&target_dir, "pnpm", &["exec", "tsc"]);
            run_cmd_capture(&target_dir, "node", &["dist/main.js"])
        }
        Target::Go => {
            run_cmd_capture(&target_dir, "go", &["mod", "tidy"]);
            run_cmd_capture(&target_dir, "go", &["run", "."])
        }
        Target::Rust => run_cmd_capture(&target_dir, "cargo", &["run", "--quiet"]),
    }
}

fn work_dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join("clarity_e2e").join(name);
    let _ = fs::create_dir_all(&dir);
    dir
}

#[test]
fn e2e_order_calculator_all_three_targets_identical() {
    let (_, checked) = compile_path(Path::new("examples/order-calculator"), &Target::all())
        .unwrap_or_else(|(sources, diags)| panic!("{}", render_diagnostics(&diags, &sources)));

    let dir = work_dir("order-calculator");
    let ts_out = build_and_run_target(&checked, &dir, Target::TypeScript);
    let go_out = build_and_run_target(&checked, &dir, Target::Go);
    let rs_out = build_and_run_target(&checked, &dir, Target::Rust);

    let expected = "\
First item: Coffee Beans
Valid: morning-brew-order -> 4158 cents (priority)
Recovered from [Invalid discount: Percentage must be between 0 and 100]
Batch sum: 380
Count coffee=2
Count filters=1
";
    assert_eq!(ts_out, expected, "TypeScript output mismatch");
    assert_eq!(go_out, expected, "Go output mismatch");
    assert_eq!(rs_out, expected, "Rust output mismatch");
}

#[test]
fn e2e_url_inspector_all_three_targets_identical() {
    let (_, checked) = compile_path(Path::new("examples/url-inspector"), &Target::all())
        .unwrap_or_else(|(sources, diags)| panic!("{}", render_diagnostics(&diags, &sources)));

    let dir = work_dir("url-inspector");
    let ts_out = build_and_run_target(&checked, &dir, Target::TypeScript);
    let go_out = build_and_run_target(&checked, &dir, Target::Go);
    let rs_out = build_and_run_target(&checked, &dir, Target::Rust);

    let expected = "\
OK: https://docs.clarity-lang.dev/guide -> docs.clarity-lang.dev
OK: https://api.example.com:8443/v1/orders -> api.example.com
INVALID: not a valid url
";
    assert_eq!(ts_out, expected, "TypeScript output mismatch");
    assert_eq!(go_out, expected, "Go output mismatch");
    assert_eq!(rs_out, expected, "Rust output mismatch");
}

#[test]
fn e2e_go_stdlib_demo_runs_on_go() {
    let (_, checked) = compile_path(Path::new("examples/go-stdlib-demo"), &[Target::Go])
        .unwrap_or_else(|(sources, diags)| panic!("{}", render_diagnostics(&diags, &sources)));

    let dir = work_dir("go-stdlib-demo");
    let go_out = build_and_run_target(&checked, &dir, Target::Go);
    assert_eq!(go_out, "Tag: CLARITY+LANG\n");
}

#[test]
fn e2e_semantic_parity_stress_all_three_targets() {
    let src = r#"
module main

define type Point {
    x: Whole
    y: Whole
}

define function parse_and_double(raw: Text) returning Whole or fails with Text {
    let n = parse_whole(raw) or fail
    return ok(n * 2)
}

define function main() {
    // Integer division truncation parity (positive & negative)
    print("div_pos={7 / 2} div_neg={-7 / 2}")

    // Safe division (never throws or panics)
    let div_err = safe_divide(10, 0)
        then transform (n) => to_text(n)
        on error transform (msg) => "err:{msg}"
        on error recover (msg) => ok(msg)
        or default "none"
    print("safe_div_0={div_err}")
    print("is_err={safe_divide(10, 0) is error} is_ok={safe_divide(10, 2) is ok}")

    // Value semantics for mutable lists (no aliasing across let copies)
    let original = [10, 20]
    let mutable copied = original
    append 30 to copied
    print("orig_len={length of original} copy_len={length of copied}")

    // Out-of-bounds item lookup returns Optional none (never panics)
    let missing = item at 99 in original
    print("missing_is_none={missing is none} missing_val={missing or default -1}")

    // Unicode text length parity
    print("unicode_len={length of "café"}")

    // Range loops, while, stop, skip
    let mutable acc = 0
    for each i in 0 through 5 {
        if i is 2 {
            skip
        }
        set acc to acc + i
    }
    print("range_acc={acc}")

    let mutable k = 0
    while k is less than 10 {
        set k to k + 1
        if k is 4 {
            stop
        }
    }
    print("while_k={k}")

    // Record equality & immutable update
    let p1 = Point { x: 1, y: 2 }
    let p2 = p1 with { y: 5 }
    print("eq_same={p1 is Point { x: 1, y: 2 }} eq_diff={p1 is not p2} p2y={p2.y}")

    // Map put, lookup, remove, contains, sorted keys_of
    let mutable scores: Map from Text to Whole = { "b": 2, "a": 1 }
    put 3 at "c" in scores
    remove "b" from scores
    print("has_a={contains(scores, "a")} has_b={contains(scores, "b")}")
    let val_c = value at "c" in scores or default 0
    print("val_c={val_c}")
    for each key in keys_of(scores) {
        print("key={key}")
    }

    // or fail propagation & or error on Optional
    let propagated = parse_and_double("21") or default 0
    let failed = parse_and_double("nope") is error
    print("prop={propagated} failed={failed}")

    let opt_res = item at 5 in original or error "out of bounds"
    match opt_res {
        when ok(v) { print("unexpected {v}") }
        when error(e) { print("opt_err={e}") }
    }
}
"#;

    let (_, checked) = compile_source("parity_stress", src, &Target::all())
        .unwrap_or_else(|(sources, diags)| panic!("{}", render_diagnostics(&diags, &sources)));

    let dir = work_dir("parity-stress");
    let ts_out = build_and_run_target(&checked, &dir, Target::TypeScript);
    let go_out = build_and_run_target(&checked, &dir, Target::Go);
    let rs_out = build_and_run_target(&checked, &dir, Target::Rust);

    let expected = "\
div_pos=3 div_neg=-3
safe_div_0=err:Division by zero
is_err=true is_ok=true
orig_len=2 copy_len=3
missing_is_none=true missing_val=-1
unicode_len=4
range_acc=13
while_k=4
eq_same=true eq_diff=true p2y=5
has_a=true has_b=false
val_c=3
key=a
key=c
prop=42 failed=true
opt_err=out of bounds
";
    assert_eq!(ts_out, expected, "TypeScript stress output mismatch");
    assert_eq!(go_out, expected, "Go stress output mismatch");
    assert_eq!(rs_out, expected, "Rust stress output mismatch");
}

#[test]
fn e2e_full_type_check_passes_for_real_http_projects() {
    clarity::check_path_with_host(Path::new("examples/http-ts-nestjs"), &[Target::TypeScript])
        .unwrap_or_else(|(s, d)| panic!("NestJS full check failed:\n{}", render_diagnostics(&d, &s)));

    clarity::check_path_with_host(Path::new("examples/http-ts-express"), &[Target::TypeScript])
        .unwrap_or_else(|(s, d)| panic!("Express full check failed:\n{}", render_diagnostics(&d, &s)));

    clarity::check_path_with_host(Path::new("examples/http-go-chi"), &[Target::Go])
        .unwrap_or_else(|(s, d)| panic!("Go chi full check failed:\n{}", render_diagnostics(&d, &s)));

    clarity::check_path_with_host(Path::new("examples/http-rust-tiny-http"), &[Target::Rust])
        .unwrap_or_else(|(s, d)| panic!("Rust tiny_http full check failed:\n{}", render_diagnostics(&d, &s)));
}

#[test]
fn e2e_full_type_check_catches_host_bugs_with_clarity_source_spans() {
    // 1. TypeScript: bad Express status() arg + bad NestJS @Get() decorator arg.
    let ts_dir = work_dir("host-check-bad-ts");
    fs::create_dir_all(ts_dir.join("src")).unwrap();
    fs::write(
        ts_dir.join("clarity.toml"),
        r#"[project]
name = "host-check-bad-ts"
entry = "src/main.clarity"

[dependencies.typescript]
"@nestjs/common" = "^11.0.0"
express = "^5.1.0"
reflect-metadata = "^0.2.2"

[dev-dependencies.typescript]
"@types/express" = "^5.0.1"
"#,
    )
    .unwrap();
    fs::write(
        ts_dir.join("src/main.clarity"),
        r#"module main

use typescript "reflect-metadata"
use typescript "express" { type Response }
use typescript "@nestjs/common" { Controller, Get, Res }

mark as Controller("")
public define class BrokenController {
    handle Get(12345)
    public define method broken(res: Response from Res()) {
        res.status("not-a-number").send("oops")
    }
}
"#,
    )
    .unwrap();
    let (ts_sources, ts_diags) =
        clarity::check_path_with_host(&ts_dir, &[Target::TypeScript]).unwrap_err();
    let ts_rendered = render_diagnostics(&ts_diags, &ts_sources);
    assert!(
        ts_diags.iter().all(|d| d.code == "E501"),
        "Expected E501 host diagnostics, got:\n{}",
        ts_rendered
    );
    assert!(
        ts_rendered.contains("handle Get(12345)"),
        "Expected decorator line mapped back to .clarity, got:\n{}",
        ts_rendered
    );
    assert!(
        ts_rendered.contains("res.status(\"not-a-number\").send(\"oops\")"),
        "Expected Express call line mapped back to .clarity, got:\n{}",
        ts_rendered
    );

    // 2. Go: wrong argument type to net/http ListenAndServe.
    let go_dir = work_dir("host-check-bad-go");
    fs::create_dir_all(go_dir.join("src")).unwrap();
    fs::write(
        go_dir.join("clarity.toml"),
        "[project]\nname = \"host-check-bad-go\"\nentry = \"src/main.clarity\"\n",
    )
    .unwrap();
    fs::write(
        go_dir.join("src/main.clarity"),
        r#"module main

use go "net/http" as http

define function main() {
    let mux = http.NewServeMux()
    let _res = http.ListenAndServe(123, mux)
}
"#,
    )
    .unwrap();
    let (go_sources, go_diags) = clarity::check_path_with_host(&go_dir, &[Target::Go]).unwrap_err();
    let go_rendered = render_diagnostics(&go_diags, &go_sources);
    assert!(
        go_diags.iter().any(|d| d.code == "E501"),
        "Expected E501 Go diagnostic, got:\n{}",
        go_rendered
    );
    assert!(
        go_rendered.contains("http.ListenAndServe(123, mux)"),
        "Expected Go call line mapped back to .clarity, got:\n{}",
        go_rendered
    );

    // 3. Rust: wrong argument type to tiny_http::Server::http.
    let rs_dir = work_dir("host-check-bad-rust");
    fs::create_dir_all(rs_dir.join("src")).unwrap();
    fs::write(
        rs_dir.join("clarity.toml"),
        "[project]\nname = \"host-check-bad-rust\"\nentry = \"src/main.clarity\"\n\n[dependencies.rust]\ntiny_http = \"0.12\"\n",
    )
    .unwrap();
    fs::write(
        rs_dir.join("src/main.clarity"),
        r#"module main

use rust "tiny_http" as tiny_http

define function start() returning Whole or fails with Text {
    let _server = tiny_http.Server.http(12345) or fail
    return ok(1)
}
"#,
    )
    .unwrap();
    let (rs_sources, rs_diags) =
        clarity::check_path_with_host(&rs_dir, &[Target::Rust]).unwrap_err();
    let rs_rendered = render_diagnostics(&rs_diags, &rs_sources);
    assert!(
        rs_diags.iter().any(|d| d.code == "E501"),
        "Expected E501 Rust diagnostic, got:\n{}",
        rs_rendered
    );
    assert!(
        rs_rendered.contains("tiny_http.Server.http(12345)"),
        "Expected Rust call line mapped back to .clarity, got:\n{}",
        rs_rendered
    );
}

#[test]
fn e2e_async_generators_and_lazy_infinite_streams_all_three_targets() {
    let src = r#"
module stream_parity

async define function formatLabel(tag: Text, num: Whole) returning Text {
    return "{tag}#{num}"
}

async define generator orderSteps(orderId: Whole) emitting Text {
    let header = await formatLabel(num: orderId, tag: "order")
    yield "{header}:received"
    yield "{header}:shipped"
}

async define generator streamBatch(ids: List of Whole) emitting Text {
    for each id in ids {
        yield all orderSteps(orderId: id)
    }
}

async define generator parseStream(inputs: List of Text) emitting Whole or fails with Text {
    for each raw in inputs {
        let parsed = parse_whole(raw) or fail
        yield ok(parsed * 2)
    }
}

async define generator countForever(start: Whole) emitting Whole {
    let mutable current = start
    while true {
        yield current
        set current to current + 1
    }
}

async define function main() {
    for each await step in streamBatch(ids: [42, 7]) {
        print(step)
    }

    for each await item in parseStream(inputs: ["10", "bad", "30"]) {
        match item {
            when ok(n) => print("parsed={n}")
            when error(reason) => print("failed={reason}")
        }
    }

    let mutable taken = 0
    for each await n in countForever(start: 5) {
        print("lazy={n}")
        set taken to taken + 1
        if taken is 3 {
            stop
        }
    }
}
"#;

    // 1. Full Clarity + host type checks across TypeScript, Go, and Rust!
    let (_, checked) = clarity::check_source_with_host("stream_parity", src, &Target::all())
        .unwrap_or_else(|(sources, diags)| {
            panic!(
                "Async generator full type check failed:\n{}",
                render_diagnostics(&diags, &sources)
            )
        });

    // 2. Build & execute on all 3 targets and prove 100% identical lazy streaming output!
    let dir = work_dir("stream-parity");
    let ts_out = build_and_run_target(&checked, &dir, Target::TypeScript);
    let go_out = build_and_run_target(&checked, &dir, Target::Go);
    let rs_out = build_and_run_target(&checked, &dir, Target::Rust);

    let expected = "\
order#42:received
order#42:shipped
order#7:received
order#7:shipped
parsed=20
failed=Invalid whole number: bad
lazy=5
lazy=6
lazy=7
";
    assert_eq!(ts_out, expected, "TypeScript async generator output mismatch");
    assert_eq!(go_out, expected, "Go async generator output mismatch");
    assert_eq!(rs_out, expected, "Rust async generator output mismatch");
}
