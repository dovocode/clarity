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
record Point {
    x: Whole
    y: Whole
}

to double parsed (raw: Text) returning Whole or fails with Text {
    n = parse whole from (raw) or fail
    succeed with n * 2
}

to main {
    // Integer division truncation parity (positive & negative)
    print("div_pos={7 / 2} div_neg={-7 / 2}")

    // Safe division & plain-English error chain
    div err = divide (10) by (0)
        then transform with (n) { text of (n) }
        then change error with (msg) { "err:" + msg }
        then recover with (msg) { ok(msg) }
        or default "none"
    print("safe_div_0={div err}")
    print("is_err={divide (10) by (0) is error} is_ok={divide (10) by (2) is ok}")

    // Value semantics for mutable lists (no aliasing across copies)
    original = [10, 20]
    mutable copied = original
    append 30 to copied
    print("orig_len={length of (original)} copy_len={length of (copied)}")

    // Safe out-of-bounds lookup returns optional T (never panics)
    missing = item at (99) in (original)
    print("missing_is_none={missing is none} missing_val={missing or default -1}")

    // Unicode text length parity
    print("unicode_len={length of ("café")}")

    // Inclusive range loops, while, break, continue
    mutable acc = 0
    for each i from 0 through 5 {
        if i is 2 {
            continue
        }
        add i to acc
    }
    print("range_acc={acc}")

    mutable k = 0
    while k is below 10 {
        increase k by 1
        if k is 4 {
            break
        }
    }
    print("while_k={k}")

    // Record equality, shorthand, and immutable update
    x = 1
    p1 = Point { x, y: 2 }
    p2 = p1 with { y: 5 }
    print("eq_same={p1 is Point { x: 1, y: 2 }} eq_diff={p1 is not p2} p2y={p2.y}")

    // Map write, lookup, remove, contains, sorted keys of
    mutable scores: Map of Text to Whole = { "b": 2, "a": 1 }
    set scores at "c" to 3
    remove "b" from scores
    print("has_a={scores contains "a"} has_b={scores contains "b"}")
    val c = value for ("c") in (scores) or default 0
    print("val_c={val c}")
    for each key in keys of (scores) {
        print("key={key}")
    }

    // `or fail`, `or error`, and `name = check`
    propagated = double parsed ("21") or default 0
    failed = double parsed ("nope") is error
    print("prop={propagated} failed={failed}")

    opt msg = check item at (5) in (original) or error ("out of bounds") {
        when ok(v) { "unexpected {v}" }
        when error(e) { "opt_err={e}" }
    }
    print(opt msg)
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
fn e2e_deep_pattern_matching_all_three_targets() {
    let src = r#"
record Item {
    title: Text
    price: Whole
}

choice Load Error {
    not found(id: Whole)
    denied(role: Text)
    offline
}

to describe result (res: Item or fails with Load Error) returning Text {
    check res {
        when ok(Item { price: 0, title }) {
            return "free:{title}"
        }
        when ok(Item { title, price }) where price is at least 1000 {
            return "vip:{title}:{price}"
        }
        when ok(Item { title, price }) {
            return "std:{title}:{price}"
        }
        when error(not found(0) or offline) {
            return "missing:system"
        }
        when error(not found(id)) {
            return "missing:{id}"
        }
        when error(denied("guest")) {
            return "denied:guest"
        }
        when error(denied(role)) {
            return "denied:{role}"
        }
    }
}

to summarize list (items: List of Item) returning Text {
    check items {
        when [] {
            return "empty"
        }
        when [Item { title, price: 0 }] {
            return "one-free:{title}"
        }
        when [Item { title }] {
            return "one:{title}"
        }
        when [first, then rest] {
            return "head:{first.title}+tail:{length of (rest)}"
        }
    }
}

to main {
    print(describe result (ok(Item { title: "Sample", price: 0 })))
    print(describe result (ok(Item { title: "Grinder", price: 2500 })))
    print(describe result (ok(Item { title: "Filters", price: 600 })))
    print(describe result (error(Load Error.not found(0))))
    print(describe result (error(Load Error.offline)))
    print(describe result (error(Load Error.not found(42))))
    print(describe result (error(Load Error.denied("guest"))))
    print(describe result (error(Load Error.denied("intern"))))

    empty list: List of Item = []
    print(summarize list (empty list))
    print(summarize list ([Item { title: "Sticker", price: 0 }]))
    print(summarize list ([Item { title: "Mug", price: 1200 }]))
    print(summarize list ([
        Item { title: "Beans", price: 1800 },
        Item { title: "Filters", price: 600 },
        Item { title: "Kettle", price: 8900 },
    ]))
}
"#;

    let (_, checked) = clarity::check_source_with_host("deep_match", src, &Target::all())
        .unwrap_or_else(|(sources, diags)| {
            panic!("Deep match check failed:\n{}", render_diagnostics(&diags, &sources))
        });

    let dir = work_dir("deep-match");
    let ts_out = build_and_run_target(&checked, &dir, Target::TypeScript);
    let go_out = build_and_run_target(&checked, &dir, Target::Go);
    let rs_out = build_and_run_target(&checked, &dir, Target::Rust);

    let expected = "\
free:Sample
vip:Grinder:2500
std:Filters:600
missing:system
missing:system
missing:42
denied:guest
denied:intern
empty
one-free:Sticker
one:Mug
head:Beans+tail:2
";
    assert_eq!(ts_out, expected, "TypeScript deep match output mismatch");
    assert_eq!(go_out, expected, "Go deep match output mismatch");
    assert_eq!(rs_out, expected, "Rust deep match output mismatch");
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
    // 1. TypeScript: bad Express status() arg + bad NestJS Get() decorator arg.
    let ts_dir = work_dir("host-check-bad-ts");
    fs::create_dir_all(ts_dir.join("src")).unwrap();
    fs::write(
        ts_dir.join("clarity.toml"),
        r#"[project]
name = "host-check-bad-ts"
entry = "src/main.clarity"

[dependencies.ts]
"@nestjs/common" = "^11.0.0"
express = "^5.1.0"
reflect-metadata = "^0.2.2"

[dev-dependencies.ts]
"@types/express" = "^5.0.1"
"#,
    )
    .unwrap();
    fs::write(
        ts_dir.join("src/main.clarity"),
        r#"from typescript "reflect-metadata"
from typescript "express" use { type Response }
from typescript "@nestjs/common" use { Controller, Get, Res }

marked with Controller("")
public class Broken Controller {
    handling Get(12345)
    public to broken (res: Response from Res()) {
        tell res to status("not-a-number") then send("oops")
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
        ts_rendered.contains("handling Get(12345)"),
        "Expected decorator line mapped back to .clarity, got:\n{}",
        ts_rendered
    );
    assert!(
        ts_rendered.contains("tell res to status(\"not-a-number\") then send(\"oops\")"),
        "Expected Express call line mapped back to .clarity, got:\n{}",
        ts_rendered
    );

    // 2. TypeScript default-export binding drift caught strictly (no `as unknown as` bypass).
    let ts_def_dir = work_dir("host-check-bad-ts-default");
    fs::create_dir_all(ts_def_dir.join("src")).unwrap();
    fs::write(
        ts_def_dir.join("clarity.toml"),
        "[project]\nname = \"host-check-bad-ts-default\"\nentry = \"src/main.clarity\"\n\n[dependencies.ts]\nslugify = \"^1.6.6\"\n",
    )
    .unwrap();
    fs::write(
        ts_def_dir.join("src/main.clarity"),
        r#"from typescript "slugify" {
    to bad slug (n: Whole) returning Whole as default
}

to main {
    print(text of (bad slug (123)))
}
"#,
    )
    .unwrap();
    let (ts_def_sources, ts_def_diags) =
        clarity::check_path_with_host(&ts_def_dir, &[Target::TypeScript]).unwrap_err();
    let ts_def_rendered = render_diagnostics(&ts_def_diags, &ts_def_sources);
    assert!(
        ts_def_diags.iter().any(|d| d.code == "E501"),
        "Expected E501 for mismatched default export signature, got:\n{}",
        ts_def_rendered
    );

    // 3. Go: wrong argument type to net/http ListenAndServe.
    let go_dir = work_dir("host-check-bad-go");
    fs::create_dir_all(go_dir.join("src")).unwrap();
    fs::write(
        go_dir.join("clarity.toml"),
        "[project]\nname = \"host-check-bad-go\"\nentry = \"src/main.clarity\"\n",
    )
    .unwrap();
    fs::write(
        go_dir.join("src/main.clarity"),
        r#"from go "net/http" as http

to main {
    mux = ask http to NewServeMux()
    ignore ask http to ListenAndServe(123, mux)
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
        go_rendered.contains("ignore ask http to ListenAndServe(123, mux)"),
        "Expected Go call line mapped back to .clarity, got:\n{}",
        go_rendered
    );

    // 4. Rust: wrong argument type to tiny_http::Server::http.
    let rs_dir = work_dir("host-check-bad-rust");
    fs::create_dir_all(rs_dir.join("src")).unwrap();
    fs::write(
        rs_dir.join("clarity.toml"),
        "[project]\nname = \"host-check-bad-rust\"\nentry = \"src/main.clarity\"\n\n[dependencies.rust]\ntiny_http = \"0.12\"\n",
    )
    .unwrap();
    fs::write(
        rs_dir.join("src/main.clarity"),
        r#"from rust "tiny_http" as tiny http

to start returning Whole or fails with Text {
    ignore ask tiny http.Server to http(12345) or fail
    succeed with 1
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
        rs_rendered.contains("ignore ask tiny http.Server to http(12345) or fail"),
        "Expected Rust call line mapped back to .clarity, got:\n{}",
        rs_rendered
    );
}

#[test]
fn e2e_async_streams_and_strict_cold_laziness_all_three_targets() {
    let src = r#"
async to format label (tag: Text) numbered (num: Whole) returning Text {
    return "{tag}#{num}"
}

stream to order steps for (order id: Whole) emitting Text {
    header = wait for format label ("order") numbered (order id)
    emit "{header}:received"
    emit "{header}:shipped"
}

stream to stream batch of (ids: List of Whole) emitting Text {
    for each id in ids {
        emit all (order steps for (id))
    }
}

stream to parse stream from (inputs: List of Text) emitting Whole or fails with Text {
    for each raw in inputs {
        parsed = parse whole from (raw) or fail
        emit ok(parsed * 2)
    }
}

stream to count forever from (start: Whole) emitting Whole {
    mutable current = start
    while true {
        emit current
        increase current by 1
    }
}

stream to cold observable emitting Whole {
    print("cold:before-first-emit")
    emit 1
    print("cold:after-first-emit")
    emit 2
}

async to main {
    wait for each step in stream batch of ([42, 7]) {
        print(step)
    }

    wait for each item in parse stream from (["10", "bad", "30"]) {
        check item {
            when ok(n) { print("parsed={n}") }
            when error(reason) { print("failed={reason}") }
        }
    }

    mutable taken = 0
    wait for each n in count forever from (5) {
        print("lazy={n}")
        increase taken by 1
        if taken is 3 {
            break
        }
    }

    // Strict pull-for-pull cold laziness across TS, Go, and Rust:
    // Constructing the stream prints NOTHING until first pull,
    // and breaking after 1 item NEVER runs statements after the first emit.
    s = cold observable()
    print("cold:created")
    wait for each x in s {
        print("cold:got={x}")
        break
    }
    print("cold:done")
}
"#;

    let (_, checked) = clarity::check_source_with_host("stream_parity", src, &Target::all())
        .unwrap_or_else(|(sources, diags)| {
            panic!(
                "Stream full type check failed:\n{}",
                render_diagnostics(&diags, &sources)
            )
        });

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
cold:created
cold:before-first-emit
cold:got=1
cold:done
";
    assert_eq!(ts_out, expected, "TypeScript stream output mismatch");
    assert_eq!(go_out, expected, "Go stream output mismatch");
    assert_eq!(rs_out, expected, "Rust stream output mismatch");
}
