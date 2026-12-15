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

fn doubleParsed(raw: Text) -> Int ! Text {
    n = parse whole from (raw) or fail
    succeed n * 2
}

fn main() {
    // Integer division truncation parity (positive & negative)
    print("div_pos={7 / 2} div_neg={-7 / 2}")

    // Safe division & plain-English error chain
    divErr = divide (10) by (0)
        then transform with (n) { text of (n) }
        then change error with (msg) { "err:" + msg }
        then recover with (msg) { ok(msg) }
        or default "none"
    print("safe_div_0={divErr}")
    print("is_err={divide (10) by (0) is error} is_ok={divide (10) by (2) is ok}")

    // Value semantics for mutable lists (no aliasing across copies)
    original = [10, 20]
    var copied = original
    append 30 to copied
    print("orig_len={original.length} copy_len={copied.length}")

    // Safe out-of-bounds lookup returns optional T (never panics)
    missing = item at (99) in (original)
    print("missing_is_none={missing is none} missing_val={missing or default -1}")

    // Unicode text length parity
    print("unicode_len={length of ("café")}")

    // Inclusive range loops, while, break, continue
    var acc = 0
    for i in 0..=5 {
        if i == 2 {
            continue
        }
        acc += i
    }
    print("range_acc={acc}")

    var k = 0
    while k < 10 {
        k += 1
        if k == 4 {
            break
        }
    }
    print("while_k={k}")

    // Record equality, shorthand, and immutable update
    x = 1
    p1 = Point { x, y: 2 }
    p2 = p1 with { y: 5 }
    print("eq_same={p1 == Point { x: 1, y: 2 }} eq_diff={p1 != p2} p2y={p2.y}")

    // Map write, lookup, remove, contains, sorted keys of
    var scores: Map<Text, Int> = { "b": 2, "a": 1 }
    scores["c"] = 3
    remove "b" from scores
    print("has_a={scores contains "a"} has_b={scores contains "b"}")
    valC = value for ("c") in (scores) or default 0
    print("val_c={valC}")
    for key in keys of (scores) {
        print("key={key}")
    }

    // `or fail`, `or error`, and `name = match`
    propagated = doubleParsed("21") or default 0
    failed = doubleParsed("nope") is error
    print("prop={propagated} failed={failed}")

    optMsg = match item at (5) in (original) or error ("out of bounds") {
        when ok(v) => "unexpected {v}"
        when error(e) => "opt_err={e}"
    }
    print(optMsg)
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
    price: Int
}

choice LoadError {
    notFound(id: Int)
    denied(role: Text)
    offline
}

fn describeResult(res: Item ! LoadError) -> Text {
    match res {
        when ok(Item { price: 0, title }) => return "free:{title}"
        when ok(Item { title, price }) if price >= 1000 => return "vip:{title}:{price}"
        when ok(Item { title, price }) => return "std:{title}:{price}"
        when error(notFound(0) or offline) => return "missing:system"
        when error(notFound(id)) => return "missing:{id}"
        when error(denied("guest")) => return "denied:guest"
        when error(denied(role)) => return "denied:{role}"
    }
}

fn summarizeList(items: Item[]) -> Text {
    match items {
        when [] => return "empty"
        when [Item { title, price: 0 }] => return "one-free:{title}"
        when [Item { title }] => return "one:{title}"
        when [first, then rest] => return "head:{first.title}+tail:{rest.length}"
    }
}

fn main() {
    print(describeResult(ok(Item { title: "Sample", price: 0 })))
    print(describeResult(ok(Item { title: "Grinder", price: 2500 })))
    print(describeResult(ok(Item { title: "Filters", price: 600 })))
    print(describeResult(error(LoadError.notFound(0))))
    print(describeResult(error(LoadError.offline)))
    print(describeResult(error(LoadError.notFound(42))))
    print(describeResult(error(LoadError.denied("guest"))))
    print(describeResult(error(LoadError.denied("intern"))))

    emptyList: Item[] = []
    print(summarizeList(emptyList))
    print(summarizeList([Item { title: "Sticker", price: 0 }]))
    print(summarizeList([Item { title: "Mug", price: 1200 }]))
    print(summarizeList([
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
pub class BrokenController {
    handling Get(12345)
    pub fn broken(res: Response from Res()) {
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
    fn badSlug(n: Int) -> Int as default
}

fn main() {
    print(text of (badSlug(123)))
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
        r#"from rust "tiny_http" as tinyHttp

fn start() -> Int ! Text {
    ignore ask tinyHttp.Server to http(12345) or fail
    succeed 1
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
        rs_rendered.contains("ignore ask tinyHttp.Server to http(12345) or fail"),
        "Expected Rust call line mapped back to .clarity, got:\n{}",
        rs_rendered
    );
}

#[test]
fn e2e_async_streams_and_strict_cold_laziness_all_three_targets() {
    let src = r#"
async fn formatLabel(tag: Text, num: Int) -> Text {
    return "{tag}#{num}"
}

stream fn orderSteps(orderId: Int) -> Text {
    header = await formatLabel("order", orderId)
    emit "{header}:received"
    emit "{header}:shipped"
}

stream fn streamBatch(ids: Int[]) -> Text {
    for id in ids {
        emit all (orderSteps(id))
    }
}

stream fn parseStream(inputs: Text[]) -> Int ! Text {
    for raw in inputs {
        parsed = parse whole from (raw) or fail
        emit ok(parsed * 2)
    }
}

stream fn countForever(start: Int) -> Int {
    var current = start
    while true {
        emit current
        current += 1
    }
}

stream fn coldObservable() -> Int {
    print("cold:before-first-emit")
    emit 1
    print("cold:after-first-emit")
    emit 2
}

async fn main() {
    await for step in streamBatch([42, 7]) {
        print(step)
    }

    await for item in parseStream(["10", "bad", "30"]) {
        match item {
            when ok(n) => print("parsed={n}")
            when error(reason) => print("failed={reason}")
        }
    }

    var taken = 0
    await for n in countForever(5) {
        print("lazy={n}")
        taken += 1
        if taken == 3 {
            break
        }
    }

    // Strict pull-for-pull cold laziness across TS, Go, and Rust:
    // Constructing the stream prints NOTHING until first pull,
    // and breaking after 1 item NEVER runs statements after the first emit.
    s = coldObservable()
    print("cold:created")
    await for x in s {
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

#[test]
fn e2e_imports_real_local_ts_go_and_rust_files_and_runs_each_target() {
    // 1. Real TypeScript + JavaScript local files (named, type-only, default, transitive .ts, extensionless .js)
    let ts_dir = work_dir("local-native-ts");
    fs::create_dir_all(ts_dir.join("src")).unwrap();
    fs::write(
        ts_dir.join("clarity.toml"),
        "[project]\nname = \"local-native-ts\"\nentry = \"src/main.clarity\"\n",
    )
    .unwrap();
    fs::write(
        ts_dir.join("src/tax.ts"),
        "export function withTax(cents: number, ratePercent: number): number {\n  return cents + Math.round((cents * ratePercent) / 100);\n}\n",
    )
    .unwrap();
    fs::write(
        ts_dir.join("src/pricing.ts"),
        r#"import { withTax } from "./tax.js";

export interface PriceConfig {
  currency: string;
  taxPercent: number;
}

export function formatPrice(cfg: PriceConfig, cents: number): string {
  const total = withTax(cents, cfg.taxPercent);
  return `${cfg.currency} ${(total / 100).toFixed(2)}`;
}

export default function describeTag(tag: string): string {
  return `[ts:${tag}]`;
}
"#,
    )
    .unwrap();
    fs::write(
        ts_dir.join("src/legacy.js"),
        "export function legacyBanner(name) {\n  return `legacy:${name}`;\n}\n",
    )
    .unwrap();
    fs::write(
        ts_dir.join("src/main.clarity"),
        r#"from "./pricing.ts" use { formatPrice, type PriceConfig }
from "./pricing.ts" use default as describeTag
from "./legacy" use { legacyBanner }

function render(cfg: PriceConfig, cents: Whole) returning Text {
    return formatPrice(cfg, cents)
}

function main() {
    let cfg: PriceConfig = { currency: "EUR", taxPercent: 20 }
    print(render(cfg, 1000))
    print(describeTag("ready"))
    print(legacyBanner("ok"))
}
"#,
    )
    .unwrap();

    let (_, ts_checked) = clarity::check_path_with_host(&ts_dir, &[Target::TypeScript])
        .unwrap_or_else(|(sources, diags)| {
            panic!(
                "Local TS import host check failed:\n{}",
                render_diagnostics(&diags, &sources)
            )
        });
    let ts_run = build_and_run_target(&ts_checked, &work_dir("local-native-ts-out"), Target::TypeScript);
    assert_eq!(ts_run, "EUR 12.00\n[ts:ready]\nlegacy:ok\n");

    // Verify `tsc` catches type errors when calling a real local `.ts` file with wrong args
    let ts_bad_dir = work_dir("local-native-ts-bad");
    fs::create_dir_all(ts_bad_dir.join("src")).unwrap();
    fs::write(
        ts_bad_dir.join("clarity.toml"),
        "[project]\nname = \"local-native-ts-bad\"\nentry = \"src/main.clarity\"\n",
    )
    .unwrap();
    fs::write(
        ts_bad_dir.join("src/math.ts"),
        "export function addOne(n: number): number { return n + 1; }\n",
    )
    .unwrap();
    fs::write(
        ts_bad_dir.join("src/main.clarity"),
        "from \"./math.ts\" use { addOne }\n\nfunction main() {\n    print(text of (addOne(\"oops\")))\n}\n",
    )
    .unwrap();
    let (bad_sources, bad_diags) =
        clarity::check_path_with_host(&ts_bad_dir, &[Target::TypeScript]).unwrap_err();
    let bad_rendered = render_diagnostics(&bad_diags, &bad_sources);
    assert!(
        bad_diags.iter().any(|d| d.code == "E501"),
        "Expected E501 tsc error for local .ts mismatch, got:\n{}",
        bad_rendered
    );

    // 2. Real Go local files (library package + sibling file + Go int/error auto-adaptation + package main file)
    let go_dir = work_dir("local-native-go");
    fs::create_dir_all(go_dir.join("src/pricing")).unwrap();
    fs::write(
        go_dir.join("clarity.toml"),
        "[project]\nname = \"local-native-go\"\nentry = \"src/main.clarity\"\n",
    )
    .unwrap();
    fs::write(
        go_dir.join("src/pricing/pricing.go"),
        r#"package pricing

import "fmt"

func FormatPrice(currency string, cents int) string {
	total := addTax(cents, 20)
	return fmt.Sprintf("%s %.2f", currency, float64(total)/100.0)
}

func DivideCents(a int, b int) (int, error) {
	if b == 0 {
		return 0, fmt.Errorf("zero")
	}
	return a / b, nil
}
"#,
    )
    .unwrap();
    fs::write(
        go_dir.join("src/pricing/tax.go"),
        "package pricing\n\nfunc addTax(cents int, rate int) int {\n\treturn cents + (cents*rate)/100\n}\n",
    )
    .unwrap();
    fs::write(
        go_dir.join("src/banner.go"),
        "package main\n\nfunc LocalBanner(tag string) string {\n\treturn \"[go:\" + tag + \"]\"\n}\n",
    )
    .unwrap();
    fs::write(
        go_dir.join("src/main.clarity"),
        r#"from "./pricing/pricing.go" as pricing
from "./pricing/pricing.go" use { DivideCents }
from "./banner.go" use { LocalBanner }

function computeHalf(n: Whole) returning Whole or fails with Text {
    let half = DivideCents(n, 2) or fail
    succeed half
}

function main() {
    print(pricing.FormatPrice("EUR", 1000))
    print(LocalBanner("ready"))
    match computeHalf(84) {
        when ok(v) { print("half={v}") }
        when error(e) { print("err={e}") }
    }
}
"#,
    )
    .unwrap();

    let (_, go_checked) = clarity::check_path_with_host(&go_dir, &[Target::Go])
        .unwrap_or_else(|(sources, diags)| {
            panic!(
                "Local Go import host check failed:\n{}",
                render_diagnostics(&diags, &sources)
            )
        });
    let go_run = build_and_run_target(&go_checked, &work_dir("local-native-go-out"), Target::Go);
    assert_eq!(go_run, "EUR 12.00\n[go:ready]\nhalf=42\n");

    // 3. Real Rust local files (namespace, named, &str borrow, usize cast, &'static str return, child mod)
    let rs_dir = work_dir("local-native-rust");
    fs::create_dir_all(rs_dir.join("src/pricing")).unwrap();
    fs::write(
        rs_dir.join("clarity.toml"),
        "[project]\nname = \"local-native-rust\"\nentry = \"src/main.clarity\"\n",
    )
    .unwrap();
    fs::write(
        rs_dir.join("src/pricing.rs"),
        r#"mod tax;

pub fn format_price(currency: &str, cents: i64) -> String {
    let total = tax::add_tax(cents, 20);
    format!("{} {:.2}", currency, total as f64 / 100.0)
}

pub fn repeat_label(tag: &str, times: usize) -> String {
    vec![tag; times].join("-")
}

pub fn currency_code() -> &'static str {
    "EUR"
}
"#,
    )
    .unwrap();
    fs::write(
        rs_dir.join("src/pricing/tax.rs"),
        "pub fn add_tax(cents: i64, rate: i64) -> i64 {\n    cents + (cents * rate) / 100\n}\n",
    )
    .unwrap();
    fs::write(
        rs_dir.join("src/main.clarity"),
        r#"from "./pricing.rs" as pricing
from "./pricing.rs" use { repeat_label, currency_code }

function main() {
    let code = currency_code()
    print(pricing.format_price(code, 1000))
    print(repeat_label("rs", 3))
}
"#,
    )
    .unwrap();

    let (_, rs_checked) = clarity::check_path_with_host(&rs_dir, &[Target::Rust])
        .unwrap_or_else(|(sources, diags)| {
            panic!(
                "Local Rust import host check failed:\n{}",
                render_diagnostics(&diags, &sources)
            )
        });
    let rs_run = build_and_run_target(&rs_checked, &work_dir("local-native-rust-out"), Target::Rust);
    assert_eq!(rs_run, "EUR 12.00\nrs-rs-rs\n");

    // 4. Polyglot project combining real local .ts, .go, and .rs files via `for target`
    let poly_dir = work_dir("local-native-polyglot");
    fs::create_dir_all(poly_dir.join("src")).unwrap();
    fs::write(
        poly_dir.join("clarity.toml"),
        "[project]\nname = \"local-native-polyglot\"\nentry = \"src/main.clarity\"\n",
    )
    .unwrap();
    fs::write(
        poly_dir.join("src/native_ts.ts"),
        "export function doubleIt(n: number): number { return n * 2; }\n",
    )
    .unwrap();
    fs::write(
        poly_dir.join("src/native_go.go"),
        "package nativego\n\nfunc DoubleIt(n int64) int64 { return n * 2 }\n",
    )
    .unwrap();
    fs::write(
        poly_dir.join("src/native_rs.rs"),
        "pub fn double_it(n: i64) -> i64 { n * 2 }\n",
    )
    .unwrap();
    fs::write(
        poly_dir.join("src/main.clarity"),
        r#"from "./native_ts.ts" use { doubleIt }
from "./native_go.go" as nativeGo
from "./native_rs.rs" use { double_it }

function compute(n: Whole) returning Whole {
    for target {
        on typescript { return doubleIt(n) }
        on go { return nativeGo.DoubleIt(n) }
        on rust { return double_it(n) }
    }
}

function main() {
    let answer = compute(21)
    print("answer={answer}")
}
"#,
    )
    .unwrap();

    let (_, poly_checked) = clarity::check_path_with_host(&poly_dir, &Target::all())
        .unwrap_or_else(|(sources, diags)| {
            panic!(
                "Polyglot local native imports failed:\n{}",
                render_diagnostics(&diags, &sources)
            )
        });
    let poly_out = work_dir("local-native-polyglot-out");
    assert_eq!(build_and_run_target(&poly_checked, &poly_out, Target::TypeScript), "answer=42\n");
    assert_eq!(build_and_run_target(&poly_checked, &poly_out, Target::Go), "answer=42\n");
    assert_eq!(build_and_run_target(&poly_checked, &poly_out, Target::Rust), "answer=42\n");
}

#[test]
fn e2e_node_register_runs_clarity_and_mixed_ts_cjs_without_manual_transpiling() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let register_mjs = repo_root.join("node/register.mjs");
    let register_cjs = repo_root.join("node/register.cjs");
    let clarity_node_bin = repo_root.join("node/bin/clarity-node.mjs");
    let clarity_bin = env!("CARGO_BIN_EXE_clarity");

    let dir = work_dir("node-register-e2e");
    fs::create_dir_all(dir.join("src/billing")).unwrap();
    fs::create_dir_all(dir.join("src/shared")).unwrap();

    fs::write(
        dir.join("src/shared/money.clarity"),
        r#"public record Money {
    currency: Text
    cents: Whole
}

public function addCents(a: Whole, b: Whole) returning Whole {
    return a + b
}
"#,
    )
    .unwrap();
    fs::write(
        dir.join("src/billing/tax.ts"),
        "export function calcTax(cents: number, percent: number): number {\n  return Math.round((cents * percent) / 100);\n}\n",
    )
    .unwrap();
    fs::write(
        dir.join("src/billing/format.ts"),
        "import { calcTax } from \"./tax.js\";\nexport function formatWithTax(currency: string, cents: number, percent: number): string {\n  const total = cents + calcTax(cents, percent);\n  return `${currency} ${(total / 100).toFixed(2)}`;\n}\n",
    )
    .unwrap();
    fs::write(
        dir.join("src/billing/pricing.clarity"),
        r#"from "../shared/money" use { Money, addCents }
from "./format.ts" use { formatWithTax }

public class Pricer {
    needs taxPercent: Whole

    public function quote(currency: Text, base: Whole, extra: Whole) returning Text {
        let m = Money { currency: currency, cents: addCents(base, extra) }
        return formatWithTax(m.currency, m.cents, taxPercent)
    }
}

public function quickQuote(currency: Text, base: Whole, extra: Whole) returning Text {
    let p = new Pricer(20)
    return p.quote(currency, base, extra)
}
"#,
    )
    .unwrap();
    fs::write(
        dir.join("src/main.clarity"),
        r#"from "./billing/pricing" use { quickQuote }

public function helperOnly() returning Text {
    return "helper-ok"
}

function main() {
    print("entry:" + quickQuote("EUR", 800, 200))
}
"#,
    )
    .unwrap();
    // Real .ts file importing .clarity via `.clarity`, extensionless, and NodeNext `.js`,
    // plus importing `main.clarity` without triggering its `main()` side-effect!
    fs::write(
        dir.join("src/app.ts"),
        r#"import { quickQuote } from "./billing/pricing.js";
import { addCents } from "./shared/money";
import { helperOnly } from "./main.clarity";
console.log("ts-entry:" + quickQuote("USD", addCents(500, 500), 0) + ":" + helperOnly());
"#,
    )
    .unwrap();
    fs::write(
        dir.join("src/caller.cjs"),
        "const { quickQuote } = require(\"./billing/pricing.clarity\");\nconsole.log(\"cjs-entry:\" + quickQuote(\"GBP\", 700, 300));\n",
    )
    .unwrap();
    fs::write(
        dir.join("src/broken.clarity"),
        "function bad() returning Whole {\n    return \"not-a-number\"\n}\n",
    )
    .unwrap();

    let run_node = |args: &[&str]| -> std::process::Output {
        Command::new("node")
            .args(args)
            .env("CLARITY_BIN", clarity_bin)
            .output()
            .expect("node executable must run")
    };

    // 1. `node --import node/register.mjs src/main.clarity`
    let out1 = run_node(&[
        "--import",
        register_mjs.to_str().unwrap(),
        dir.join("src/main.clarity").to_str().unwrap(),
    ]);
    assert!(
        out1.status.success(),
        "node --import main.clarity failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out1.stdout),
        String::from_utf8_lossy(&out1.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out1.stdout), "entry:EUR 12.00\n");

    // 2. `node --import node/register.mjs src/app.ts` (NodeNext `.js` -> `.clarity`, extensionless, and `--no-main` on imported `main.clarity`)
    let out2 = run_node(&[
        "--import",
        register_mjs.to_str().unwrap(),
        dir.join("src/app.ts").to_str().unwrap(),
    ]);
    assert!(
        out2.status.success(),
        "node --import app.ts failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out2.stdout),
        String::from_utf8_lossy(&out2.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out2.stdout),
        "ts-entry:USD 12.00:helper-ok\n"
    );

    // 3. `node -r node/register.cjs src/caller.cjs` AND `node -r node/register.cjs src/main.clarity`
    let out3 = run_node(&[
        "-r",
        register_cjs.to_str().unwrap(),
        dir.join("src/caller.cjs").to_str().unwrap(),
    ]);
    assert!(
        out3.status.success(),
        "node -r caller.cjs failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out3.stdout),
        String::from_utf8_lossy(&out3.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out3.stdout), "cjs-entry:GBP 12.00\n");

    let out3b = run_node(&[
        "-r",
        register_cjs.to_str().unwrap(),
        dir.join("src/main.clarity").to_str().unwrap(),
    ]);
    assert!(
        out3b.status.success(),
        "node -r main.clarity failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out3b.stdout),
        String::from_utf8_lossy(&out3b.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out3b.stdout), "entry:EUR 12.00\n");

    // 4. `clarity-node src/main.clarity` wrapper CLI
    let out4 = Command::new(&clarity_node_bin)
        .arg(dir.join("src/main.clarity"))
        .env("CLARITY_BIN", clarity_bin)
        .output()
        .expect("clarity-node must run");
    assert!(
        out4.status.success(),
        "clarity-node failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out4.stdout),
        String::from_utf8_lossy(&out4.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out4.stdout), "entry:EUR 12.00\n");

    // 5. Type error in `.clarity` surfaces clean Clarity diagnostic and exits non-zero
    let out5 = run_node(&[
        "--import",
        register_mjs.to_str().unwrap(),
        dir.join("src/broken.clarity").to_str().unwrap(),
    ]);
    assert!(!out5.status.success(), "expected broken.clarity to fail");
    let stderr5 = String::from_utf8_lossy(&out5.stderr);
    assert!(
        stderr5.contains("Clarity compilation failed") && stderr5.contains("E303"),
        "expected Clarity E303 diagnostic on stderr, got:\n{}",
        stderr5
    );
}

#[test]
fn e2e_rust_clarity_build_compiles_clarity_and_cross_language_files_via_cargo() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let clarity_build_crate = repo_root.join("rust/clarity-build");
    let clarity_bin = env!("CARGO_BIN_EXE_clarity");

    let dir = work_dir("rust-clarity-build-e2e");
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::create_dir_all(dir.join("node_modules/ts-tax-lib/src")).unwrap();

    fs::write(
        dir.join("Cargo.toml"),
        format!(
            r#"[package]
name = "rust-clarity-host"
version = "0.1.0"
edition = "2024"

[build-dependencies]
clarity-build = {{ path = {:?} }}
"#,
            clarity_build_crate.to_string_lossy()
        ),
    )
    .unwrap();

    fs::write(
        dir.join("build.rs"),
        r#"fn main() {
    clarity_build::Builder::new()
        .add_dir("src")
        .add_file("src/go_discount.go")
        .add_package("typescript", "ts-tax-lib")
        .compile();
}
"#,
    )
    .unwrap();

    // Source-available npm TypeScript package.
    fs::write(
        dir.join("node_modules/ts-tax-lib/package.json"),
        r#"{"name":"ts-tax-lib","version":"1.0.0","source":"src/index.ts"}"#,
    )
    .unwrap();
    fs::write(
        dir.join("node_modules/ts-tax-lib/src/index.ts"),
        "export function addTax(cents: number, pct: number): number {\n  return cents + Math.trunc((cents * pct) / 100);\n}\n",
    )
    .unwrap();

    // Clarity helper module.
    fs::write(
        dir.join("src/money.clarity"),
        r#"public fn addCents(a: Whole, b: Whole) -> Whole {
    return a + b
}
"#,
    )
    .unwrap();

    // Real local Rust module imported natively by Clarity.
    fs::write(
        dir.join("src/native_rust_math.rs"),
        "pub fn double_bonus(v: i64) -> i64 {\n    v * 2\n}\n",
    )
    .unwrap();

    // Real local TS file imported by Clarity via `transpile from`.
    fs::write(
        dir.join("src/ts_fee.ts"),
        "export function addFee(cents: number, fee: number): number {\n  return cents + fee;\n}\n",
    )
    .unwrap();

    // Real local Go file compiled directly into Rust via `clarity-build::Builder::add_file`.
    fs::write(
        dir.join("src/go_discount.go"),
        "package godiscount\n\nfunc ApplyDiscount(cents int64, off int64) int64 {\n\treturn cents - off\n}\n",
    )
    .unwrap();

    // Clarity module combining another Clarity module, native Rust, and transpiled TS.
    fs::write(
        dir.join("src/pricing.clarity"),
        r#"from "./money" use { addCents }
from "./native_rust_math.rs" use { double_bonus }
transpile from "./ts_fee.ts" use { addFee }

public fn finalPrice(base: Whole, extra: Whole, fee: Whole) -> Whole {
    let sub = addCents(base, extra)
    let withBonus = addCents(sub, double_bonus(5))
    return addFee(withBonus, fee)
}
"#,
    )
    .unwrap();

    // Normal Rust entry point + unit test using generated modules from `$OUT_DIR/clarity/mod.rs`.
    fs::write(
        dir.join("src/main.rs"),
        r#"include!(concat!(env!("OUT_DIR"), "/clarity/mod.rs"));

fn compute_all() -> (i64, i64, i64) {
    let p = pricing::final_price(800, 200, 50);
    let d = go_discount::apply_discount(p, 60);
    let t = ts_tax_lib::add_tax(d, 10);
    (p, d, t)
}

fn main() {
    let (p, d, t) = compute_all();
    println!("rust-build:p={},d={},t={}", p, d, t);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn clarity_and_cross_lang_modules_work() {
        assert_eq!(compute_all(), (1060, 1000, 1100));
    }
}
"#,
    )
    .unwrap();

    let src_files_before: Vec<String> = fs::read_dir(dir.join("src"))
        .unwrap()
        .flatten()
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .collect();

    // 1. Run `cargo run --quiet`
    let run_out = Command::new("cargo")
        .args(["run", "--quiet"])
        .current_dir(&dir)
        .env("CLARITY_BIN", clarity_bin)
        .output()
        .expect("cargo run must launch");
    assert!(
        run_out.status.success(),
        "cargo run failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run_out.stdout),
        "rust-build:p=1060,d=1000,t=1100\n"
    );

    // 2. Run `cargo test --quiet`
    let test_out = Command::new("cargo")
        .args(["test", "--quiet"])
        .current_dir(&dir)
        .env("CLARITY_BIN", clarity_bin)
        .output()
        .expect("cargo test must launch");
    assert!(
        test_out.status.success(),
        "cargo test failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&test_out.stdout),
        String::from_utf8_lossy(&test_out.stderr)
    );

    // 3. Verify zero generated files were written into `src/`
    let mut src_files_after: Vec<String> = fs::read_dir(dir.join("src"))
        .unwrap()
        .flatten()
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .collect();
    let mut expected = src_files_before;
    expected.sort();
    src_files_after.sort();
    assert_eq!(
        src_files_after, expected,
        "clarity-build must not write generated files into src/"
    );
}

#[test]
fn e2e_go_clarity_overlay_runner_compiles_clarity_and_cross_language_files_without_touching_repo() {
    let clarity_bin = env!("CARGO_BIN_EXE_clarity");
    let dir = work_dir("go-overlay-runner-e2e");

    fs::create_dir_all(dir.join("shared")).unwrap();
    fs::create_dir_all(dir.join("pricing")).unwrap();
    fs::create_dir_all(dir.join("rs_math")).unwrap();
    fs::create_dir_all(dir.join("ts_fmt")).unwrap();

    let orig_go_mod = "module example.com/claritygoapp\n\ngo 1.24\n";
    fs::write(dir.join("go.mod"), orig_go_mod).unwrap();

    fs::write(
        dir.join("shared/money.clarity"),
        r#"public fn addCents(a: Whole, b: Whole) -> Whole {
    return a + b
}
"#,
    )
    .unwrap();

    fs::write(
        dir.join("rs_math/math.rs"),
        "pub fn add_tax(cents: i64, pct: i64) -> i64 {\n    cents + (cents * pct) / 100\n}\n",
    )
    .unwrap();

    fs::write(
        dir.join("ts_fmt/label.ts"),
        "export function formatTag(name: string, total: number): string {\n  return `${name}=${total}`;\n}\n",
    )
    .unwrap();

    fs::write(
        dir.join("pricing/native_helper.go"),
        "package pricing\n\nfunc DoubleFee(v int64) int64 {\n\treturn v * 2\n}\n",
    )
    .unwrap();

    fs::write(
        dir.join("pricing/pricing.clarity"),
        r#"from "../shared/money" use { addCents }
from "./native_helper.go" use { DoubleFee }
transpile from "../rs_math/math.rs" use { addTax }
transpile from "../ts_fmt/label.ts" use { formatTag }

public fn quote(name: Text, base: Whole, fee: Whole) -> Text {
    let sub = addCents(base, DoubleFee(fee))
    let total = addTax(sub, 10)
    return formatTag(name, total)
}
"#,
    )
    .unwrap();

    fs::write(
        dir.join("main.go"),
        r#"package main

import (
	"fmt"
	"example.com/claritygoapp/pricing"
)

func main() {
	fmt.Println("go-overlay:" + pricing.Quote("order", 900, 50))
}
"#,
    )
    .unwrap();

    fs::write(
        dir.join("main_test.go"),
        r#"package main

import (
	"testing"
	"example.com/claritygoapp/pricing"
)

func TestPricingQuote(t *testing.T) {
	got := pricing.Quote("order", 900, 50)
	if got != "order=1100" {
		t.Fatalf("expected order=1100, got %s", got)
	}
}
"#,
    )
    .unwrap();

    let run_clarity_go = |args: &[&str]| -> std::process::Output {
        let mut full = vec!["go"];
        full.extend_from_slice(args);
        Command::new(clarity_bin)
            .args(&full)
            .current_dir(&dir)
            .output()
            .expect("clarity go must launch")
    };

    // 1. `clarity go run .`
    let run_out = run_clarity_go(&["run", "."]);
    assert!(
        run_out.status.success(),
        "clarity go run . failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run_out.stdout),
        "go-overlay:order=1100\n"
    );

    // 2. `clarity go test -v ./...`
    let test_out = run_clarity_go(&["test", "-v", "./..."]);
    assert!(
        test_out.status.success(),
        "clarity go test ./... failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&test_out.stdout),
        String::from_utf8_lossy(&test_out.stderr)
    );
    assert!(
        String::from_utf8_lossy(&test_out.stdout).contains("PASS: TestPricingQuote"),
        "expected TestPricingQuote to pass:\n{}",
        String::from_utf8_lossy(&test_out.stdout)
    );

    // 3. `clarity go vet ./...`
    let vet_out = run_clarity_go(&["vet", "./..."]);
    assert!(
        vet_out.status.success(),
        "clarity go vet ./... failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&vet_out.stdout),
        String::from_utf8_lossy(&vet_out.stderr)
    );

    // 4. Verify `go.mod` is completely untouched and zero `.clarity.go` files exist in the repo.
    assert_eq!(fs::read_to_string(dir.join("go.mod")).unwrap(), orig_go_mod);
    assert!(!dir.join("pricing/pricing.clarity.go").exists());
    assert!(!dir.join("shared/money.clarity.go").exists());
}

#[test]
fn e2e_node_magic_transpiler_imports_rust_go_and_source_packages() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let register_mjs = repo_root.join("node/register.mjs");
    let clarity_bin = env!("CARGO_BIN_EXE_clarity");

    let dir = work_dir("node-magic-transpiler-e2e");
    fs::create_dir_all(dir.join("crates/rust-discount/src")).unwrap();
    fs::create_dir_all(dir.join("node_modules/ts-fee-pkg/src")).unwrap();
    fs::create_dir_all(dir.join("go_vendor/mygolib")).unwrap();

    // Local Cargo workspace so `cargo metadata` resolves `rust-discount` cleanly offline.
    fs::write(
        dir.join("Cargo.toml"),
        "[workspace]\nresolver = \"2\"\nmembers = [\"crates/rust-discount\"]\n",
    )
    .unwrap();
    fs::write(
        dir.join("crates/rust-discount/Cargo.toml"),
        "[package]\nname = \"rust-discount\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    fs::write(
        dir.join("crates/rust-discount/src/lib.rs"),
        "pub fn apply_discount(cents: i64, off: i64) -> i64 {\n    cents - off\n}\n",
    )
    .unwrap();

    // Local Go module with `replace` so `go list` resolves `example.com/mygolib` cleanly offline.
    fs::write(
        dir.join("go_vendor/mygolib/go.mod"),
        "module example.com/mygolib\n\ngo 1.24\n",
    )
    .unwrap();
    fs::write(
        dir.join("go_vendor/mygolib/bonus.go"),
        "package mygolib\n\nfunc AddBonus(v int64, bonus int64) int64 {\n\treturn v + bonus\n}\n",
    )
    .unwrap();
    fs::write(
        dir.join("go.mod"),
        "module example.com/nodebridge\n\ngo 1.24\n\nrequire example.com/mygolib v0.0.0\n\nreplace example.com/mygolib => ./go_vendor/mygolib\n",
    )
    .unwrap();

    // Local source-available npm TypeScript package inside `node_modules/`.
    fs::write(
        dir.join("node_modules/ts-fee-pkg/package.json"),
        r#"{"name":"ts-fee-pkg","version":"1.0.0","source":"src/index.ts"}"#,
    )
    .unwrap();
    fs::write(
        dir.join("node_modules/ts-fee-pkg/src/index.ts"),
        "export function addFee(cents: number, fee: number): number {\n  return cents + fee;\n}\n",
    )
    .unwrap();

    // Local standalone `.rs` and `.go` files.
    fs::write(
        dir.join("math.rs"),
        "pub fn add_tax(cents: i64, pct: i64) -> i64 {\n    cents + (cents * pct) / 100\n}\n",
    )
    .unwrap();
    fs::write(
        dir.join("banner.go"),
        "package banner\n\nimport \"fmt\"\n\nfunc FormatBanner(label string, amount int64) string {\n\treturn fmt.Sprintf(\"%s:%d\", label, amount)\n}\n",
    )
    .unwrap();

    // 1. Real TypeScript entry importing `.rs`, `.go`, `clarity:rust/...`, `clarity:go/...`, and `clarity:ts/...` directly!
    fs::write(
        dir.join("app.ts"),
        r#"import { addTax } from "./math.rs";
import { formatBanner } from "./banner.go";
import { applyDiscount } from "clarity:rust/rust-discount";
import { addBonus } from "clarity:go/example.com/mygolib";
import { addFee } from "clarity:ts/ts-fee-pkg";

const step1 = addFee(900, 100);
const step2 = applyDiscount(step1, 50);
const step3 = addBonus(step2, 50);
const step4 = addTax(step3, 20);
console.log("ts-magic:" + formatBanner("total", step4));
"#,
    )
    .unwrap();

    // 2. Clarity entry using `transpile from` for all four cross-language sources!
    fs::write(
        dir.join("bridge.clarity"),
        r#"transpile from "./math.rs" use { addTax }
transpile from "./banner.go" use { formatBanner }
transpile from rust "rust-discount" use { applyDiscount }
transpile from go "example.com/mygolib" use { addBonus }
transpile from typescript "ts-fee-pkg" use { addFee }

fn main() {
    let step1 = addFee(900, 100)
    let step2 = applyDiscount(step1, 50)
    let step3 = addBonus(step2, 50)
    let step4 = addTax(step3, 20)
    print("clarity-magic:" + formatBanner("total", step4))
}
"#,
    )
    .unwrap();

    let run_node = |script: &str| -> std::process::Output {
        Command::new("node")
            .args([
                "--import",
                register_mjs.to_str().unwrap(),
                dir.join(script).to_str().unwrap(),
            ])
            .current_dir(&dir)
            .env("CLARITY_BIN", clarity_bin)
            .output()
            .expect("node must launch")
    };

    let out_ts = run_node("app.ts");
    assert!(
        out_ts.status.success(),
        "node --import app.ts failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out_ts.stdout),
        String::from_utf8_lossy(&out_ts.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out_ts.stdout),
        "ts-magic:total:1200\n"
    );

    let out_clarity = run_node("bridge.clarity");
    assert!(
        out_clarity.status.success(),
        "node --import bridge.clarity failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out_clarity.stdout),
        String::from_utf8_lossy(&out_clarity.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out_clarity.stdout),
        "clarity-magic:total:1200\n"
    );
}

#[test]
fn e2e_transpile_from_cross_language_packages_run_identically_on_ts_go_and_rust() {
    let dir = work_dir("cross-lang-all-targets-e2e");
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::create_dir_all(dir.join("node_modules/shared-pricing/src")).unwrap();

    fs::write(
        dir.join("clarity.toml"),
        "[project]\nname = \"cross-lang-demo\"\nversion = \"0.1.0\"\nentry = \"src/main.clarity\"\n",
    )
    .unwrap();

    fs::write(
        dir.join("node_modules/shared-pricing/package.json"),
        r#"{"name":"shared-pricing","version":"1.0.0","source":"src/index.ts"}"#,
    )
    .unwrap();
    fs::write(
        dir.join("node_modules/shared-pricing/src/index.ts"),
        "export function addShipping(cents: number, shipping: number): number {\n  return cents + shipping;\n}\n",
    )
    .unwrap();

    fs::write(
        dir.join("src/rust_tax.rs"),
        "pub fn add_tax(cents: i64, pct: i64) -> i64 {\n    cents + (cents * pct) / 100\n}\n",
    )
    .unwrap();

    fs::write(
        dir.join("src/go_label.go"),
        "package golabel\n\nimport \"fmt\"\n\nfunc FormatReceipt(currency string, total int64) string {\n\treturn fmt.Sprintf(\"%s %d\", currency, total)\n}\n",
    )
    .unwrap();

    fs::write(
        dir.join("src/main.clarity"),
        r#"transpile from typescript "shared-pricing" use { addShipping }
transpile from "./rust_tax.rs" use { addTax }
transpile from "./go_label.go" use { formatReceipt }

fn main() {
    let withShip = addShipping(950, 50)
    let total = addTax(withShip, 15)
    print(formatReceipt("EUR", total))
}
"#,
    )
    .unwrap();

    let (_, checked) = clarity::compile_path(&dir, &Target::all()).unwrap_or_else(|(sources, diags)| {
        panic!(
            "cross-language project failed to compile:\n{}",
            clarity::diagnostics::render_diagnostics(&diags, &sources)
        )
    });

    let out_dir = work_dir("cross-lang-all-targets-out");
    let ts_out = build_and_run_target(&checked, &out_dir, Target::TypeScript);
    let go_out = build_and_run_target(&checked, &out_dir, Target::Go);
    let rs_out = build_and_run_target(&checked, &out_dir, Target::Rust);

    assert_eq!(ts_out, "EUR 1150\n");
    assert_eq!(go_out, ts_out);
    assert_eq!(rs_out, ts_out);
}

#[test]
fn e2e_native_first_compiled_npm_js_dts_and_exports_transpile_natively_across_all_targets() {
    let clarity_bin = env!("CARGO_BIN_EXE_clarity");
    let dir = work_dir("compiled-npm-native-first-e2e");
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::create_dir_all(dir.join("node_modules/compiled-tax/dist")).unwrap();

    fs::write(
        dir.join("clarity.toml"),
        "[project]\nname = \"compiled-npm-demo\"\nversion = \"0.1.0\"\nentry = \"src/main.clarity\"\n",
    )
    .unwrap();

    // Real compiled npm package: NO `.ts` source, only `.mjs` + `.d.ts` + `exports` map with subpath!
    fs::write(
        dir.join("node_modules/compiled-tax/package.json"),
        r#"{
  "name": "compiled-tax",
  "version": "1.0.0",
  "type": "module",
  "exports": {
    ".": { "types": "./dist/index.d.ts", "import": "./dist/index.mjs" },
    "./extra": { "types": "./dist/extra.d.ts", "import": "./dist/extra.mjs" }
  }
}"#,
    )
    .unwrap();
    fs::write(
        dir.join("node_modules/compiled-tax/dist/index.mjs"),
        "export function addTax(cents, pct) {\n  return cents + Math.trunc((cents * pct) / 100);\n}\n",
    )
    .unwrap();
    fs::write(
        dir.join("node_modules/compiled-tax/dist/index.d.ts"),
        "export declare function addTax(cents: number, pct: number): number;\n",
    )
    .unwrap();
    fs::write(
        dir.join("node_modules/compiled-tax/dist/extra.mjs"),
        "export function addHandling(cents, flat) {\n  return cents + flat;\n}\n",
    )
    .unwrap();
    fs::write(
        dir.join("node_modules/compiled-tax/dist/extra.d.ts"),
        "export declare function addHandling(cents: number, flat: number): number;\n",
    )
    .unwrap();

    // Even with `transpile wasm from`, native transpiling runs FIRST and wins cleanly!
    fs::write(
        dir.join("src/main.clarity"),
        r#"transpile wasm from typescript "compiled-tax" use { addTax }
transpile from typescript "compiled-tax/extra" use { addHandling }

fn main() {
    let sub = addHandling(900, 100)
    print("native:{addTax(sub, 20)}")
}
"#,
    )
    .unwrap();

    let (_, checked) =
        clarity::compile_path(&dir, &Target::all()).unwrap_or_else(|(sources, diags)| {
            panic!(
                "compiled npm project failed:\n{}",
                clarity::diagnostics::render_diagnostics(&diags, &sources)
            )
        });
    assert!(
        !checked.has_wasm_modules(),
        "Portable compiled-tax package must compile NATIVELY first, not via Wasm"
    );

    // Also verify CLI `--package ts:compiled-tax --allow-wasm --json` reports `"mode":"native"`.
    let cli_out = Command::new(clarity_bin)
        .args([
            "transpile",
            "--package",
            "ts:compiled-tax",
            "--from-dir",
            dir.to_str().unwrap(),
            "--allow-wasm",
            "--target",
            "ts",
            "--in-place",
            "--json",
        ])
        .output()
        .expect("clarity transpile must run");
    assert!(cli_out.status.success());
    let cli_json = String::from_utf8_lossy(&cli_out.stdout);
    assert!(
        cli_json.contains("\"mode\":\"native\""),
        "expected native mode first even with --allow-wasm, got:\n{}",
        cli_json
    );

    let out_dir = work_dir("compiled-npm-native-first-out");
    let ts_out = build_and_run_target(&checked, &out_dir, Target::TypeScript);
    let go_out = build_and_run_target(&checked, &out_dir, Target::Go);
    let rs_out = build_and_run_target(&checked, &out_dir, Target::Rust);

    assert_eq!(ts_out, "native:1200\n");
    assert_eq!(go_out, ts_out);
    assert_eq!(rs_out, ts_out);
}

#[test]
fn e2e_opt_in_wasm_runs_real_go_package_across_node_go_and_rust() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let register_mjs = repo_root.join("node/register.mjs");
    let clarity_bin = env!("CARGO_BIN_EXE_clarity");

    // Create a non-portable Go package (uses pointers `&table`, package `init()`, `regexp`, and `strings`)
    // that CANNOT be natively transpiled, proving real-compiler Go -> Wasm works across ALL 3 targets!
    let dir = work_dir("opt-in-wasm-all-targets-e2e");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::create_dir_all(dir.join("go_vendor/slugger")).unwrap();

    fs::write(
        dir.join("go_vendor/slugger/go.mod"),
        "module example.com/slugger\n\ngo 1.24\n",
    )
    .unwrap();
    fs::write(
        dir.join("go_vendor/slugger/slugger.go"),
        r#"package slugger

import (
	"fmt"
	"regexp"
	"strings"
)

var nonAlnum *regexp.Regexp
var overrides = map[string]string{"&": "and"}

func init() {
	nonAlnum = regexp.MustCompile(`[^a-z0-9]+`)
}

func MakeSlug(input string) string {
	tbl := &overrides
	s := strings.ToLower(input)
	for k, v := range *tbl {
		s = strings.ReplaceAll(s, k, " "+v+" ")
	}
	return strings.Trim(nonAlnum.ReplaceAllString(s, "-"), "-")
}

func FormatSlugScore(input string, score int64) (string, error) {
	if score < 0 {
		return "", fmt.Errorf("negative score %d", score)
	}
	return fmt.Sprintf("%s:%d", MakeSlug(input), score), nil
}
"#,
    )
    .unwrap();

    fs::write(
        dir.join("go.mod"),
        "module example.com/wasmconsumer\n\ngo 1.24\n\nrequire example.com/slugger v0.0.0\n\nreplace example.com/slugger => ./go_vendor/slugger\n",
    )
    .unwrap();

    // 1. Node WITHOUT `?wasm` (and without clarity.toml opt-in) MUST FAIL loudly with opt-in hint!
    fs::write(
        dir.join("no_opt_in.ts"),
        "import { makeSlug } from \"clarity:go/example.com/slugger\";\nconsole.log(makeSlug(\"Hi\"));\n",
    )
    .unwrap();
    let fail_node = Command::new("node")
        .args([
            "--import",
            register_mjs.to_str().unwrap(),
            dir.join("no_opt_in.ts").to_str().unwrap(),
        ])
        .current_dir(&dir)
        .env("CLARITY_BIN", clarity_bin)
        .output()
        .expect("node must launch");
    assert!(
        !fail_node.status.success(),
        "expected non-opted-in Go package to fail loudly in Node"
    );
    let fail_stderr = String::from_utf8_lossy(&fail_node.stderr);
    assert!(
        fail_stderr.contains("WebAssembly fallback") || fail_stderr.contains("?wasm"),
        "expected Wasm opt-in hint in stderr, got:\n{}",
        fail_stderr
    );

    // 2. Node WITH `?wasm` per-package opt-in compiles via Go -> Wasm and runs synchronously in Node!
    fs::write(
        dir.join("with_opt_in.ts"),
        r#"import { makeSlug, formatSlugScore } from "clarity:go/example.com/slugger?wasm";
const s = makeSlug("Hello & World!!!");
const okRes = formatSlugScore("Cats & Dogs", 42);
const errRes = formatSlugScore("Bad", -1);
console.log(`${s}|${okRes.isOk() ? okRes.value : "ERR"}|${errRes.isErr() ? errRes.error : "OK"}`);
"#,
    )
    .unwrap();
    let ok_node = Command::new("node")
        .args([
            "--import",
            register_mjs.to_str().unwrap(),
            dir.join("with_opt_in.ts").to_str().unwrap(),
        ])
        .current_dir(&dir)
        .env("CLARITY_BIN", clarity_bin)
        .output()
        .expect("node must launch");
    assert!(
        ok_node.status.success(),
        "Node ?wasm failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&ok_node.stdout),
        String::from_utf8_lossy(&ok_node.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&ok_node.stdout),
        "hello-and-world|cats-and-dogs:42|negative score -1\n"
    );

    // 3. Clarity project with per-package `clarity.toml` `[transpile] wasm = ["go:example.com/slugger"]`
    //    runs the EXACT SAME Wasm module identically on TypeScript (Node WASI), Go (wazero), AND Rust (wasmi)!
    fs::write(
        dir.join("clarity.toml"),
        r#"[project]
name = "wasm-polyglot-demo"
version = "0.1.0"
entry = "src/main.clarity"

[transpile]
wasm = ["go:example.com/slugger"]
"#,
    )
    .unwrap();
    fs::write(
        dir.join("src/main.clarity"),
        r#"transpile from go "example.com/slugger" use { makeSlug, formatSlugScore }

fn main() {
    let s = makeSlug("Hello & World!!!")
    let good = formatSlugScore("Cats & Dogs", 42) or default "ERR"
    let bad = check formatSlugScore("Bad", -1) {
        when ok(v) => v
        when error(msg) => msg
    }
    print(s + "|" + good + "|" + bad)
}
"#,
    )
    .unwrap();

    let (_, checked) =
        clarity::compile_path(&dir, &Target::all()).unwrap_or_else(|(sources, diags)| {
            panic!(
                "wasm polyglot project failed:\n{}",
                clarity::diagnostics::render_diagnostics(&diags, &sources)
            )
        });
    assert!(
        checked.has_wasm_modules(),
        "expected example.com/slugger to fall back to Wasm via clarity.toml opt-in"
    );

    let out_dir = work_dir("opt-in-wasm-all-targets-out");
    let ts_out = build_and_run_target(&checked, &out_dir, Target::TypeScript);
    let go_out = build_and_run_target(&checked, &out_dir, Target::Go);
    let rs_out = build_and_run_target(&checked, &out_dir, Target::Rust);

    let expected = "hello-and-world|cats-and-dogs:42|negative score -1\n";
    assert_eq!(ts_out, expected);
    assert_eq!(go_out, expected);
    assert_eq!(rs_out, expected);
}

#[test]
fn e2e_transitive_package_dependencies_transpile_natively_across_all_targets() {
    let dir = work_dir("transitive-native-deps-e2e");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::create_dir_all(dir.join("node_modules/tax-core/dist")).unwrap();
    fs::create_dir_all(dir.join("node_modules/invoice-kit/src")).unwrap();
    fs::create_dir_all(dir.join("crates/pricing-rs/src")).unwrap();

    fs::write(
        dir.join("clarity.toml"),
        "[project]\nname = \"transitive-native-demo\"\nversion = \"0.1.0\"\nentry = \"src/main.clarity\"\n",
    )
    .unwrap();

    // Transitive compiled npm package (`tax-core`: .mjs + .d.ts)
    fs::write(
        dir.join("node_modules/tax-core/package.json"),
        r#"{"name":"tax-core","version":"1.0.0","type":"module","module":"dist/index.mjs","types":"dist/index.d.ts"}"#,
    )
    .unwrap();
    fs::write(
        dir.join("node_modules/tax-core/dist/index.mjs"),
        "export function calcTax(cents, pct) {\n  return Math.trunc((cents * pct) / 100);\n}\n",
    )
    .unwrap();
    fs::write(
        dir.join("node_modules/tax-core/dist/index.d.ts"),
        "export declare function calcTax(cents: number, pct: number): number;\n",
    )
    .unwrap();

    // Top-level npm TS package importing `tax-core` transitively!
    fs::write(
        dir.join("node_modules/invoice-kit/package.json"),
        r#"{"name":"invoice-kit","version":"1.0.0","source":"src/index.ts"}"#,
    )
    .unwrap();
    fs::write(
        dir.join("node_modules/invoice-kit/src/index.ts"),
        "import { calcTax } from \"tax-core\";\nexport function invoiceTotal(cents: number, pct: number): number {\n  return cents + calcTax(cents, pct);\n}\n",
    )
    .unwrap();

    // Multi-file Rust workspace crate using `mod bonus; use bonus::bonus_cents;`!
    fs::write(
        dir.join("Cargo.toml"),
        "[workspace]\nresolver = \"2\"\nmembers = [\"crates/pricing-rs\"]\n",
    )
    .unwrap();
    fs::write(
        dir.join("crates/pricing-rs/Cargo.toml"),
        "[package]\nname = \"pricing-rs\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    fs::write(
        dir.join("crates/pricing-rs/src/bonus.rs"),
        "pub fn bonus_cents(n: i64) -> i64 {\n    n * 25\n}\n",
    )
    .unwrap();
    fs::write(
        dir.join("crates/pricing-rs/src/lib.rs"),
        "mod bonus;\nuse bonus::bonus_cents;\n\npub fn add_bonus(cents: i64, tier: i64) -> i64 {\n    cents + bonus_cents(tier)\n}\n",
    )
    .unwrap();

    fs::write(
        dir.join("src/main.clarity"),
        r#"transpile from typescript "invoice-kit" use { invoiceTotal }
transpile from rust "pricing-rs" use { addBonus }

fn main() {
    let taxed = invoiceTotal(1000, 10)
    let total = addBonus(taxed, 2)
    print("transitive-native:{total}")
}
"#,
    )
    .unwrap();

    let (_, checked) =
        clarity::compile_path(&dir, &Target::all()).unwrap_or_else(|(sources, diags)| {
            panic!(
                "transitive native project failed:\n{}",
                clarity::diagnostics::render_diagnostics(&diags, &sources)
            )
        });
    assert!(
        !checked.has_wasm_modules() && !checked.has_native_bridges(),
        "Transitive portable deps must compile 100% natively without Wasm or Native Bridge"
    );

    let out_dir = work_dir("transitive-native-deps-out");
    let ts_out = build_and_run_target(&checked, &out_dir, Target::TypeScript);
    let go_out = build_and_run_target(&checked, &out_dir, Target::Go);
    let rs_out = build_and_run_target(&checked, &out_dir, Target::Rust);

    assert_eq!(ts_out, "transitive-native:1150\n");
    assert_eq!(go_out, ts_out);
    assert_eq!(rs_out, ts_out);
}

#[test]
fn e2e_native_bridge_supports_node_crypto_async_cjs_go_os_and_rust_deps_with_zero_host_deps() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let register_mjs = repo_root.join("node/register.mjs");
    let clarity_build_crate = repo_root.join("rust/clarity-build");
    let clarity_bin = env!("CARGO_BIN_EXE_clarity");

    let dir = work_dir("native-bridge-all-ecosystems-e2e");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::create_dir_all(dir.join("node_modules/node-hash-kit")).unwrap();
    fs::create_dir_all(dir.join("node_modules/@types/node-hash-kit")).unwrap();
    fs::create_dir_all(dir.join("go_vendor/gonative")).unwrap();
    fs::create_dir_all(dir.join("crates/rs-inner/src")).unwrap();
    fs::create_dir_all(dir.join("crates/rs-outer/src")).unwrap();

    // 1. Real CJS npm package using native OpenSSL `node:crypto` + async Promise + DefinitelyTyped `@types`!
    fs::write(
        dir.join("node_modules/node-hash-kit/package.json"),
        r#"{"name":"node-hash-kit","version":"1.0.0","main":"index.cjs"}"#,
    )
    .unwrap();
    fs::write(
        dir.join("node_modules/node-hash-kit/index.cjs"),
        r#"const crypto = require("node:crypto");
function sha256Prefix(input) {
  return crypto.createHash("sha256").update(input).digest("hex").slice(0, 12);
}
async function asyncSha256Prefix(input) {
  await Promise.resolve();
  return sha256Prefix(input);
}
module.exports = { sha256Prefix, asyncSha256Prefix };
"#,
    )
    .unwrap();
    fs::write(
        dir.join("node_modules/@types/node-hash-kit/index.d.ts"),
        r#"export declare function sha256Prefix(input: string): string;
export declare function asyncSha256Prefix(input: string): Promise<string>;
"#,
    )
    .unwrap();

    // 2. Real Go package using `crypto/sha256`, `encoding/hex`, `init()`, and pointers!
    fs::write(
        dir.join("go_vendor/gonative/go.mod"),
        "module example.com/gonative\n\ngo 1.24\n",
    )
    .unwrap();
    fs::write(
        dir.join("go_vendor/gonative/native.go"),
        r#"package gonative

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
)

var prefixLen = 12

func GoSha256Prefix(input string) string {
	p := &prefixLen
	sum := sha256.Sum256([]byte(input))
	return hex.EncodeToString(sum[:])[:*p]
}

func CheckNonEmpty(s string) (string, error) {
	if len(s) == 0 {
		return "", fmt.Errorf("empty input")
	}
	return "ok:" + s, nil
}
"#,
    )
    .unwrap();

    // 3. Real multi-crate Rust package using transitive Cargo dependency + `AsRef<str>` + `for &b`!
    fs::write(
        dir.join("Cargo.toml"),
        "[workspace]\nresolver = \"2\"\nmembers = [\"crates/rs-inner\", \"crates/rs-outer\"]\n",
    )
    .unwrap();
    fs::write(
        dir.join("crates/rs-inner/Cargo.toml"),
        "[package]\nname = \"rs-inner\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    fs::write(
        dir.join("crates/rs-inner/src/lib.rs"),
        "pub fn is_alnum(b: u8) -> bool {\n    b.is_ascii_alphanumeric()\n}\n",
    )
    .unwrap();
    fs::write(
        dir.join("crates/rs-outer/Cargo.toml"),
        "[package]\nname = \"rs-outer\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\nrs-inner = { path = \"../rs-inner\" }\n",
    )
    .unwrap();
    fs::write(
        dir.join("crates/rs-outer/src/lib.rs"),
        r#"use rs_inner::is_alnum;

pub fn count_alnum<S: AsRef<str>>(s: S) -> i64 {
    let mut n = 0i64;
    for &b in s.as_ref().as_bytes() {
        if is_alnum(b) {
            n += 1;
        }
    }
    n
}
"#,
    )
    .unwrap();

    fs::write(
        dir.join("go.mod"),
        "module example.com/nativebridgeconsumer\n\ngo 1.24\n\nrequire example.com/gonative v0.0.0\n\nreplace example.com/gonative => ./go_vendor/gonative\n",
    )
    .unwrap();

    // A. Single Clarity project calling ALL THREE via per-package `clarity.toml` `[transpile] native`!
    fs::write(
        dir.join("clarity.toml"),
        r#"[project]
name = "native-bridge-demo"
version = "0.1.0"
entry = "src/main.clarity"

[transpile]
native = ["ts:node-hash-kit", "go:example.com/gonative", "rust:rs-outer"]
"#,
    )
    .unwrap();
    fs::write(
        dir.join("src/main.clarity"),
        r#"transpile from typescript "node-hash-kit" use { sha256Prefix, asyncSha256Prefix }
transpile from go "example.com/gonative" use { goSha256Prefix, checkNonEmpty }
transpile from rust "rs-outer" use { countAlnum }

fn main() {
    let nHash = sha256Prefix("clarity")
    let aHash = asyncSha256Prefix("clarity")
    let gHash = goSha256Prefix("clarity")
    let chk = checkNonEmpty("hi") or default "err"
    let cnt = countAlnum("Clarity-2026!")
    print("{nHash}|{aHash}|{gHash}|{chk}|{cnt}")
}
"#,
    )
    .unwrap();

    let (_, checked) =
        clarity::compile_path(&dir, &Target::all()).unwrap_or_else(|(sources, diags)| {
            panic!(
                "native bridge polyglot project failed:\n{}",
                clarity::diagnostics::render_diagnostics(&diags, &sources)
            )
        });
    assert!(
        checked.has_native_bridges() && !checked.has_wasm_modules(),
        "expected all three packages to use Native Bridge with zero Wasm modules"
    );

    // Confirm generated Rust `Cargo.toml` and Go `go.mod` require ZERO third-party dependencies!
    let rs_gen = clarity::codegen::generate_for_target(&checked, Target::Rust);
    let cargo_toml = rs_gen
        .find_file(Path::new("Cargo.toml"))
        .expect("Cargo.toml emitted");
    assert!(
        !cargo_toml.content.contains("wasmi") && !cargo_toml.content.contains("serde"),
        "Native Bridge Rust host must need ZERO external crates, got:\n{}",
        cargo_toml.content
    );
    let go_gen = clarity::codegen::generate_for_target(&checked, Target::Go);
    let gen_go_mod = go_gen
        .find_file(Path::new("go.mod"))
        .expect("go.mod emitted");
    assert!(
        !gen_go_mod.content.contains("wazero"),
        "Native Bridge Go host must need ZERO external Go modules, got:\n{}",
        gen_go_mod.content
    );

    let out_dir = work_dir("native-bridge-all-ecosystems-out");
    let ts_out = build_and_run_target(&checked, &out_dir, Target::TypeScript);
    let go_out = build_and_run_target(&checked, &out_dir, Target::Go);
    let rs_out = build_and_run_target(&checked, &out_dir, Target::Rust);

    // SHA-256("clarity") prefix is deterministic across OpenSSL (Node) and Go crypto/sha256!
    assert_eq!(go_out, ts_out);
    assert_eq!(rs_out, ts_out);
    let parts: Vec<&str> = ts_out.trim().split('|').collect();
    assert_eq!(parts.len(), 5, "unexpected output: {}", ts_out);
    assert_eq!(parts[0].len(), 12);
    assert_eq!(parts[0], parts[1], "async Node crypto must match sync Node crypto");
    assert_eq!(parts[0], parts[2], "Go crypto/sha256 must match Node OpenSSL crypto");
    assert_eq!(parts[3], "ok:hi");
    assert_eq!(parts[4], "11");

    // B. Node `@clarity/node` directly calling Rust multi-crate & Go package via `?native`!
    fs::write(
        dir.join("node_direct.ts"),
        r#"import { countAlnum } from "clarity:rust/rs-outer?native";
import { goSha256Prefix } from "clarity:go/example.com/gonative?native";
console.log(`${goSha256Prefix("clarity")}|${countAlnum("Clarity-2026!")}`);
"#,
    )
    .unwrap();
    let node_out = Command::new("node")
        .args([
            "--import",
            register_mjs.to_str().unwrap(),
            dir.join("node_direct.ts").to_str().unwrap(),
        ])
        .current_dir(&dir)
        .env("CLARITY_BIN", clarity_bin)
        .output()
        .expect("node must launch");
    assert!(
        node_out.status.success(),
        "Node ?native failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&node_out.stdout),
        String::from_utf8_lossy(&node_out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&node_out.stdout),
        format!("{}|11\n", parts[0])
    );

    // C. Real Rust host project (`clarity-build`) calling async CJS npm (`node:crypto`) + Go package
    //    with ZERO `[dependencies]` in `Cargo.toml`!
    let rust_host = work_dir("native-bridge-rust-host-e2e");
    let _ = fs::remove_dir_all(&rust_host);
    fs::create_dir_all(rust_host.join("src")).unwrap();
    fs::create_dir_all(rust_host.join("node_modules/node-hash-kit")).unwrap();
    fs::create_dir_all(rust_host.join("node_modules/@types/node-hash-kit")).unwrap();
    fs::copy(
        dir.join("node_modules/node-hash-kit/package.json"),
        rust_host.join("node_modules/node-hash-kit/package.json"),
    )
    .unwrap();
    fs::copy(
        dir.join("node_modules/node-hash-kit/index.cjs"),
        rust_host.join("node_modules/node-hash-kit/index.cjs"),
    )
    .unwrap();
    fs::copy(
        dir.join("node_modules/@types/node-hash-kit/index.d.ts"),
        rust_host.join("node_modules/@types/node-hash-kit/index.d.ts"),
    )
    .unwrap();
    fs::write(
        rust_host.join("Cargo.toml"),
        format!(
            "[package]\nname = \"zero-dep-rust-host\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[build-dependencies]\nclarity-build = {{ path = {:?} }}\n",
            clarity_build_crate.to_string_lossy()
        ),
    )
    .unwrap();
    fs::write(
        rust_host.join("build.rs"),
        r#"fn main() {
    clarity_build::Builder::new()
        .add_native_package("typescript", "node-hash-kit")
        .compile();
}
"#,
    )
    .unwrap();
    fs::write(
        rust_host.join("src/main.rs"),
        r#"include!(concat!(env!("OUT_DIR"), "/clarity/mod.rs"));

fn main() {
    let h1 = node_hash_kit::sha256_prefix("clarity".to_string());
    let h2 = node_hash_kit::async_sha256_prefix("clarity".to_string());
    println!("rust-host:{}|{}", h1, h2);
}
"#,
    )
    .unwrap();
    let rust_run = Command::new("cargo")
        .args(["run", "--quiet"])
        .current_dir(&rust_host)
        .env("CLARITY_BIN", clarity_bin)
        .output()
        .expect("cargo run must launch");
    assert!(
        rust_run.status.success(),
        "zero-dep Rust host calling npm node:crypto failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&rust_run.stdout),
        String::from_utf8_lossy(&rust_run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&rust_run.stdout),
        format!("rust-host:{}|{}\n", parts[0], parts[0])
    );

    // D. Real Go host project (`clarity go run .`) calling npm (`node:crypto`) + Rust multi-crate
    //    with `go.mod` completely untouched and ZERO external Go modules!
    let go_host = work_dir("native-bridge-go-host-e2e");
    let _ = fs::remove_dir_all(&go_host);
    fs::create_dir_all(go_host.join("bridge")).unwrap();
    fs::create_dir_all(go_host.join("node_modules/node-hash-kit")).unwrap();
    fs::create_dir_all(go_host.join("node_modules/@types/node-hash-kit")).unwrap();
    fs::copy(
        dir.join("node_modules/node-hash-kit/package.json"),
        go_host.join("node_modules/node-hash-kit/package.json"),
    )
    .unwrap();
    fs::copy(
        dir.join("node_modules/node-hash-kit/index.cjs"),
        go_host.join("node_modules/node-hash-kit/index.cjs"),
    )
    .unwrap();
    fs::copy(
        dir.join("node_modules/@types/node-hash-kit/index.d.ts"),
        go_host.join("node_modules/@types/node-hash-kit/index.d.ts"),
    )
    .unwrap();
    let orig_go_mod = "module example.com/zerodepgohost\n\ngo 1.24\n";
    fs::write(go_host.join("go.mod"), orig_go_mod).unwrap();
    fs::write(
        go_host.join("bridge/bridge.clarity"),
        r#"transpile native from typescript "node-hash-kit" use { asyncSha256Prefix }

public fn hashViaNode(input: Text) -> Text {
    return asyncSha256Prefix(input)
}
"#,
    )
    .unwrap();
    fs::write(
        go_host.join("main.go"),
        r#"package main

import (
	"fmt"
	"example.com/zerodepgohost/bridge"
)

func main() {
	fmt.Println("go-host:" + bridge.HashViaNode("clarity"))
}
"#,
    )
    .unwrap();
    let go_run = Command::new(clarity_bin)
        .args(["go", "run", "."])
        .current_dir(&go_host)
        .output()
        .expect("clarity go run must launch");
    assert!(
        go_run.status.success(),
        "clarity go host calling npm node:crypto failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&go_run.stdout),
        String::from_utf8_lossy(&go_run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&go_run.stdout),
        format!("go-host:{}\n", parts[0])
    );
    assert_eq!(fs::read_to_string(go_host.join("go.mod")).unwrap(), orig_go_mod);
}

#[test]
fn e2e_node_builtins_transpile_natively_across_ts_go_and_rust() {
    // Spawn a real live local HTTP/1.1 server on an ephemeral localhost port so `node:http`
    // (`fetch`), `node:net` (`tcpCheckOpen`), and `node:dns` (`lookup`) test real networking.
    use std::io::{Read, Write};
    use std::net::TcpListener;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, Ordering};

    let listener = TcpListener::bind("127.0.0.1:0").expect("bind local test server");
    let port = listener.local_addr().unwrap().port();
    listener.set_nonblocking(true).unwrap();
    let stop = Arc::new(AtomicBool::new(false));
    let stop_bg = Arc::clone(&stop);
    let server_thread = std::thread::spawn(move || {
        while !stop_bg.load(Ordering::Relaxed) {
            match listener.accept() {
                Ok((mut stream, _)) => {
                    let _ = stream.set_read_timeout(Some(std::time::Duration::from_millis(500)));
                    let mut buf = [0u8; 4096];
                    let n = stream.read(&mut buf).unwrap_or(0);
                    if n == 0 {
                        continue;
                    }
                    let req = String::from_utf8_lossy(&buf[..n]);
                    let first_line = req.lines().next().unwrap_or("");
                    let body = if first_line.starts_with("POST /echo") {
                        let req_body = req
                            .split_once("\r\n\r\n")
                            .map(|(_, b)| b)
                            .unwrap_or("");
                        format!("echo:{}", req_body)
                    } else if first_line.starts_with("GET /hello") {
                        "hello-from-live-http".to_string()
                    } else {
                        "not-found".to_string()
                    };
                    let resp = format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                        body.len(),
                        body
                    );
                    let _ = stream.write_all(resp.as_bytes());
                    let _ = stream.flush();
                }
                Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    std::thread::sleep(std::time::Duration::from_millis(10));
                }
                Err(_) => break,
            }
        }
    });

    let dir = work_dir("node-builtins-native-e2e");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();

    let scratch_base = dir.join("fs_scratch");
    let _ = fs::remove_dir_all(&scratch_base);

    // Real idiomatic TypeScript source using Node.js built-ins across filesystem, path, os,
    // process, crypto, url, querystring, buffer, child_process, http/fetch, net, dns, timers,
    // util, and assert — ZERO Wasm, ZERO Native Bridge, ZERO third-party dependencies!
    fs::write(
        dir.join("node_kit.ts"),
        r#"import path from "node:path";
import * as fs from "node:fs";
import * as os from "node:os";
import crypto from "node:crypto";
import qs from "node:querystring";
import cp from "node:child_process";
import net from "node:net";
import dns from "node:dns";
import timers from "node:timers";
import util from "node:util";
import assert from "node:assert";

export function runAllNodeBuiltins(scratchDir: string, port: number): string {
    // 1. node:path
    const joined = path.join("alpha", "beta", "report.json");
    const base = path.basename(joined);
    const ext = path.extname(joined);
    const norm = path.normalize("a/b/../c/./d.txt");
    const rel = path.relative("/var/app/src", "/var/app/dist/out.js");

    // 2. node:fs
    fs.mkdirSync(scratchDir, { recursive: true });
    const fpath = path.join(scratchDir, "note.txt");
    fs.writeFileSync(fpath, "hello", "utf8");
    fs.appendFileSync(fpath, "-clarity", "utf8");
    const readBack = fs.readFileSync(fpath, "utf8");
    const existsBefore = fs.existsSync(fpath);
    const st = fs.statSync(fpath);
    const isFileFlag = st.isFile();
    const isDirFlag = st.isDirectory();
    const sizeVal = st.size;
    const entries = fs.readdirSync(scratchDir);
    fs.rmSync(scratchDir, { recursive: true, force: true });
    const existsAfter = fs.existsSync(fpath);

    // 3. node:os & node:process
    const plat = os.platform();
    const archName = os.arch();
    const cpus = os.cpus().length;
    const tmp = os.tmpdir();
    const curDir = process.cwd();
    process.env.CLARITY_NODE_E2E_ENV = "env-ok";
    const envVal = process.env.CLARITY_NODE_E2E_ENV ?? "missing";

    // 4. node:crypto
    const sha256 = crypto.createHash("sha256").update("clarity").digest("hex");
    const sha512 = crypto.createHash("sha512").update("clarity").digest("hex");
    const md5 = crypto.createHash("md5").update("clarity").digest("hex");
    const hmac = crypto.createHmac("sha256", "secret").update("msg").digest("hex");
    const safeEq = crypto.timingSafeEqual(Buffer.from("same"), Buffer.from("same"));
    const safeNeq = crypto.timingSafeEqual(Buffer.from("same"), Buffer.from("diff"));
    const uuid = crypto.randomUUID();
    const randHex = crypto.randomBytes(8).toString("hex");

    // 5. node:url & node:querystring
    const parsed = new URL("https://example.com:8443/api/v1?lang=clarity#top");
    const qVal = new URL("https://example.com/?lang=clarity").searchParams.get("lang") ?? "";
    const enc = encodeURIComponent("a b+c");
    const dec = decodeURIComponent(enc);
    const qsStr = qs.stringify({ b: "2", a: "hello world" });
    const qsParsed = qs.parse("x=10&y=ok");
    const qsX = qsParsed.get("x") ?? "";

    // 6. node:buffer
    const b64 = Buffer.from("clarity-buf", "utf8").toString("base64");
    const fromB64 = Buffer.from(b64, "base64").toString("utf8");
    const hex = Buffer.from("hi").toString("hex");
    const fromHex = Buffer.from(hex, "hex").toString("utf8");
    const blen = Buffer.byteLength("clarity");

    // 7. node:child_process
    const echoOut = cp.execFileSync("echo", ["subproc-ok"]).toString();

    // 8. node:http (fetch) + node:net + node:dns
    const getResp = fetch(`http://127.0.0.1:${port}/hello`);
    const postResp = fetch(`http://127.0.0.1:${port}/echo`, { method: "POST", body: "ping42" });
    const ip4 = net.isIPv4("127.0.0.1");
    const ip6 = net.isIPv6("::1");
    const ipKind = net.isIP("127.0.0.1");
    const tcpOpen = net.tcpCheckOpen("127.0.0.1", port);
    const rawTcp = net.tcpSendReceive("127.0.0.1", port, "GET /hello HTTP/1.1\r\nHost: 127.0.0.1\r\nConnection: close\r\n\r\n") ?? "";
    const hasRawTcp = rawTcp.includes("hello-from-live-http");
    const localhostAddr = dns.lookup("localhost") ?? "";

    // 9. node:timers + node:util + node:assert
    const t0 = timers.nowMs();
    timers.sleepMs(1);
    const stripped = util.stripVTControlCharacters("\u001b[31mred\u001b[0m");
    assert.strictEqual(1 + 1, 2, "math works");

    const hasEcho = echoOut.includes("subproc-ok");
    const okDynamic =
        plat.length > 0 &&
        archName.length > 0 &&
        cpus > 0 &&
        tmp.length > 0 &&
        curDir.length > 0 &&
        uuid.length === 36 &&
        randHex.length === 16 &&
        t0 > 0 &&
        (localhostAddr === "127.0.0.1" || localhostAddr === "::1") &&
        hasEcho;

    return `path=${base}|${ext}|${norm}|${rel}\n`
        + `fs=${readBack}|${existsBefore}|${existsAfter}|${isFileFlag}|${isDirFlag}|${sizeVal}|${entries.length}\n`
        + `env=${envVal}\n`
        + `crypto=${sha256}|${sha512}|${md5}|${hmac}|${safeEq}|${safeNeq}\n`
        + `url=${parsed.protocol}|${parsed.hostname}|${parsed.port}|${parsed.pathname}|${parsed.search}|${parsed.hash}|${qVal}|${enc}|${dec}\n`
        + `qs=${qsStr}|${qsX}\n`
        + `buf=${b64}|${fromB64}|${hex}|${fromHex}|${blen}\n`
        + `http=${getResp.status}|${getResp.ok}|${getResp.body}|${postResp.body}\n`
        + `net=${ip4}|${ip6}|${ipKind}|${tcpOpen}|${hasRawTcp}\n`
        + `util=${stripped}\n`
        + `dyn=${okDynamic}`;
}
"#,
    )
    .unwrap();

    // Clarity entry importing `node_kit.ts` purely via Tier 1 native transpilation (NO wasm, NO native!).
    fs::write(
        dir.join("main.clarity"),
        format!(
            r#"transpile from "./node_kit.ts" use {{ runAllNodeBuiltins }}

fn main() {{
    let out = runAllNodeBuiltins("{}", {})
    print(out)
}}
"#,
            scratch_base.to_string_lossy().replace('\\', "/"),
            port
        ),
    )
    .unwrap();

    let (_, program) = compile_path(&dir.join("main.clarity"), &Target::all())
        .unwrap_or_else(|(sources, diags)| panic!("{}", render_diagnostics(&diags, &sources)));

    // CRITICAL PROOF: 100% Tier 1 NATIVE — ZERO Wasm, ZERO Native Bridge!
    assert!(!program.has_wasm_modules(), "must compile 100% natively without Wasm");
    assert!(!program.has_native_bridges(), "must compile 100% natively without Native Bridge");
    assert!(program.has_node_builtins(), "must use portable native node:* stdlib modules");

    // Verify ZERO third-party dependencies in TS, Go, AND Rust!
    let ts_proj = clarity::codegen::typescript::generate(&program);
    let pkg_json = ts_proj
        .files
        .iter()
        .find(|f| f.relative_path.to_str() == Some("package.json"))
        .expect("package.json");
    assert!(pkg_json.content.contains("\"dependencies\": {}"));

    let go_proj = clarity::codegen::go::generate(&program);
    let go_mod = go_proj
        .files
        .iter()
        .find(|f| f.relative_path.to_str() == Some("go.mod"))
        .expect("go.mod");
    assert!(!go_mod.content.contains("require"), "Go must use stdlib only:\n{}", go_mod.content);

    let rs_proj = clarity::codegen::rust::generate(&program);
    let cargo_toml = rs_proj
        .files
        .iter()
        .find(|f| f.relative_path.to_str() == Some("Cargo.toml"))
        .expect("Cargo.toml");
    assert!(
        !cargo_toml.content.contains("wasmi") && !cargo_toml.content.contains("serde"),
        "Rust must have ZERO external crates:\n{}",
        cargo_toml.content
    );
    let main_rs = rs_proj
        .files
        .iter()
        .find(|f| f.relative_path.to_str() == Some("src/main.rs"))
        .expect("src/main.rs");
    assert!(main_rs.content.contains("#![forbid(unsafe_code)]"));

    // Compile and run on ALL THREE targets: TypeScript, Go, AND Rust!
    let ts_stdout = build_and_run_target(&program, &dir, Target::TypeScript);
    let go_stdout = build_and_run_target(&program, &dir, Target::Go);
    let rs_stdout = build_and_run_target(&program, &dir, Target::Rust);

    stop.store(true, Ordering::Relaxed);
    let _ = server_thread.join();

    // All three native targets MUST produce byte-for-byte identical output!
    assert_eq!(ts_stdout, go_stdout, "TS vs Go mismatch:\nTS:\n{}\nGo:\n{}", ts_stdout, go_stdout);
    assert_eq!(ts_stdout, rs_stdout, "TS vs Rust mismatch:\nTS:\n{}\nRust:\n{}", ts_stdout, rs_stdout);

    // Spot-check concrete real values (SHA-256, MD5, HMAC-SHA256, Base64, Hex, URL, HTTP, TCP, VT).
    assert!(ts_stdout.contains("path=report.json|.json|a/c/d.txt|../dist/out.js"), "got:\n{}", ts_stdout);
    assert!(ts_stdout.contains("fs=hello-clarity|true|false|true|false|13|1"), "got:\n{}", ts_stdout);
    assert!(ts_stdout.contains("env=env-ok"), "got:\n{}", ts_stdout);
    assert!(
        ts_stdout.contains(
            "crypto=261b152862d1d614014496a635018719d34bb3965c5bd7a9f7bbebc7cd8b8696|162749a7988fe78f4efa81ab2a359012ebb8de27e03234475d93bc1baadf09d4cc1b560d21614c7431a1eaefe01ea04e71befc828e294bc55537b9709b47d1c3|90b2462249d7bf7404cb6cc111fc02e9|fe4f9c418f683f034f6af90d1dd5b86ac0355dd96332c59cc74598d0736107f6|true|false"
        ),
        "exact OpenSSL SHA-256/SHA-512/MD5/HMAC vectors must match across TS, Go, and Rust:\n{}",
        ts_stdout
    );
    assert!(
        ts_stdout.contains("url=https:|example.com|8443|/api/v1|?lang=clarity|#top|clarity|a%20b%2Bc|a b+c"),
        "got:\n{}",
        ts_stdout
    );
    assert!(ts_stdout.contains("qs=a=hello%20world&b=2|10"), "got:\n{}", ts_stdout);
    assert!(ts_stdout.contains("buf=Y2xhcml0eS1idWY=|clarity-buf|6869|hi|7"), "got:\n{}", ts_stdout);
    assert!(ts_stdout.contains("http=200|true|hello-from-live-http|echo:ping42"), "got:\n{}", ts_stdout);
    assert!(ts_stdout.contains("net=true|true|4|true|true"), "got:\n{}", ts_stdout);
    assert!(ts_stdout.contains("util=red"), "got:\n{}", ts_stdout);
    assert!(ts_stdout.contains("dyn=true"), "got:\n{}", ts_stdout);
}

#[test]
fn e2e_node_builtins_work_in_node_register_clarity_go_and_clarity_build() {
    let clarity_bin = env!("CARGO_BIN_EXE_clarity");
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let register_mjs = repo_root.join("node/register.mjs");
    let clarity_build_crate = repo_root.join("rust/clarity-build");

    // 1. Direct Node register (`node --import node/register.mjs`) running a `.clarity` file that
    //    imports `node:path`, `node:crypto`, and `node:buffer` directly!
    let node_dir = work_dir("node-builtins-register-e2e");
    let _ = fs::remove_dir_all(&node_dir);
    fs::create_dir_all(&node_dir).unwrap();
    fs::write(
        node_dir.join("app.clarity"),
        r#"from "node:path" use { join, basename }
from "node:crypto" use { hashDigest }
from "node:buffer" use { toBase64, fromBase64 }

fn main() {
    let p = join("dir", "file.txt")
    let h = hashDigest("sha256", "hello", "hex")
    let b = fromBase64(toBase64("roundtrip"))
    print("{basename(p)}|{h}|{b}")
}
"#,
    )
    .unwrap();
    let node_run = Command::new("node")
        .arg("--import")
        .arg(&register_mjs)
        .arg(node_dir.join("app.clarity"))
        .env("CLARITY_BIN", clarity_bin)
        .output()
        .expect("node register must launch");
    assert!(
        node_run.status.success(),
        "node register with node:* builtins failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&node_run.stdout),
        String::from_utf8_lossy(&node_run.stderr)
    );
    let expected =
        "file.txt|2cf24dba5fb0a30e26e83b2ac5b9e29e1b161e5c1fa7425e73043362938b9824|roundtrip\n";
    assert_eq!(String::from_utf8_lossy(&node_run.stdout), expected);

    // 2. Real Go host project (`clarity go run .`) calling a TypeScript npm package that uses
    //    `node:path` + `node:crypto` + `Buffer` — 100% NATIVELY with untouched zero-dep `go.mod`!
    let go_host = work_dir("node-builtins-go-host-e2e");
    let _ = fs::remove_dir_all(&go_host);
    fs::create_dir_all(go_host.join("helper")).unwrap();
    fs::create_dir_all(go_host.join("node_modules/ts-node-pkg")).unwrap();
    fs::write(
        go_host.join("node_modules/ts-node-pkg/package.json"),
        r#"{"name":"ts-node-pkg","version":"1.0.0","main":"index.ts"}"#,
    )
    .unwrap();
    fs::write(
        go_host.join("node_modules/ts-node-pkg/index.ts"),
        r#"import path from "node:path";
import crypto from "node:crypto";

export function fingerprint(dir: string, file: string, payload: string): string {
    const base = path.basename(path.join(dir, file));
    const sha = crypto.createHash("sha256").update(payload).digest("hex");
    const b64 = Buffer.from(payload).toString("base64");
    return `${base}|${sha}|${Buffer.from(b64, "base64").toString("utf8")}`;
}
"#,
    )
    .unwrap();
    let orig_go_mod = "module example.com/nodebuiltinsgo\n\ngo 1.24\n";
    fs::write(go_host.join("go.mod"), orig_go_mod).unwrap();
    fs::write(
        go_host.join("helper/helper.clarity"),
        r#"transpile from typescript "ts-node-pkg" use { fingerprint }

public fn runFingerprint(dir: Text, file: Text, payload: Text) -> Text {
    return fingerprint(dir, file, payload)
}
"#,
    )
    .unwrap();
    fs::write(
        go_host.join("main.go"),
        r#"package main

import (
	"fmt"
	"example.com/nodebuiltinsgo/helper"
)

func main() {
	fmt.Println(helper.RunFingerprint("dir", "file.txt", "hello"))
}
"#,
    )
    .unwrap();
    let go_run = Command::new(clarity_bin)
        .args(["go", "run", "."])
        .current_dir(&go_host)
        .output()
        .expect("clarity go run must launch");
    assert!(
        go_run.status.success(),
        "clarity go host calling TS node:* package natively failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&go_run.stdout),
        String::from_utf8_lossy(&go_run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&go_run.stdout),
        "file.txt|2cf24dba5fb0a30e26e83b2ac5b9e29e1b161e5c1fa7425e73043362938b9824|hello\n"
    );
    assert_eq!(fs::read_to_string(go_host.join("go.mod")).unwrap(), orig_go_mod);

    // 3. Real Rust host project (`clarity-build`) calling the same TypeScript npm package using
    //    `node:path` + `node:crypto` + `Buffer` — 100% NATIVELY with ZERO `[dependencies]`!
    let rust_host = work_dir("node-builtins-rust-host-e2e");
    let _ = fs::remove_dir_all(&rust_host);
    fs::create_dir_all(rust_host.join("src")).unwrap();
    fs::create_dir_all(rust_host.join("node_modules/ts-node-pkg")).unwrap();
    fs::copy(
        go_host.join("node_modules/ts-node-pkg/package.json"),
        rust_host.join("node_modules/ts-node-pkg/package.json"),
    )
    .unwrap();
    fs::copy(
        go_host.join("node_modules/ts-node-pkg/index.ts"),
        rust_host.join("node_modules/ts-node-pkg/index.ts"),
    )
    .unwrap();
    fs::write(
        rust_host.join("Cargo.toml"),
        format!(
            r#"[package]
name = "node_builtins_rust_host"
version = "0.1.0"
edition = "2024"

[build-dependencies]
clarity-build = {{ path = "{}" }}
"#,
            clarity_build_crate.to_string_lossy().replace('\\', "/")
        ),
    )
    .unwrap();
    fs::write(
        rust_host.join("build.rs"),
        r#"fn main() {
    clarity_build::Builder::new()
        .add_package("typescript", "ts-node-pkg")
        .compile();
}
"#,
    )
    .unwrap();
    fs::write(
        rust_host.join("src/main.rs"),
        r#"#![forbid(unsafe_code)]
include!(concat!(env!("OUT_DIR"), "/clarity/mod.rs"));

fn main() {
    println!(
        "{}",
        ts_node_pkg::fingerprint("dir".to_string(), "file.txt".to_string(), "hello".to_string())
    );
}
"#,
    )
    .unwrap();
    let rust_run = Command::new("cargo")
        .args(["run", "--quiet"])
        .current_dir(&rust_host)
        .env("CLARITY_BIN", clarity_bin)
        .output()
        .expect("cargo run must launch");
    assert!(
        rust_run.status.success(),
        "zero-dep Rust host calling TS node:* package natively failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&rust_run.stdout),
        String::from_utf8_lossy(&rust_run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&rust_run.stdout),
        "file.txt|2cf24dba5fb0a30e26e83b2ac5b9e29e1b161e5c1fa7425e73043362938b9824|hello\n"
    );
}

#[test]
fn e2e_plain_english_pseudocode_runs_identically_across_ts_go_and_rust() {
    let src = r#"
public record LineItem {
    title: Text
    cents: Integer
    quantity: Integer
}

public choice Discount {
    none
    percentage(percent: Integer)
    fixed(cents: Integer)
}

public choice BillingError {
    invalidDiscount(reason: Text)
    emptyOrder
}

public function calculateSubtotal(items: List of LineItem) returning Integer or error BillingError {
    require items is not empty, otherwise fail with BillingError.emptyOrder

    variable total = 0
    for each item in items {
        increase total by item.cents * item.quantity
    }
    return total
}

public function applyDiscount(discount: Discount, amount: Integer) returns Integer or error BillingError {
    check discount {
        when none, percentage(0), or fixed(0) {
            return amount
        }
        when percentage(percent) {
            require percent is between 0 and 100,
                otherwise fail with BillingError.invalidDiscount("Percentage must be between 0 and 100")
            let saved = (amount * percent) / 100
            return amount - saved
        }
        when fixed(cents) {
            require cents is at least 0,
                otherwise fail with BillingError.invalidDiscount("Fixed discount cannot be negative")
            if cents is above amount { return 0 }
            return amount - cents
        }
    }
}

public function describeError(err: BillingError) returns Text {
    check err {
        when invalidDiscount(reason) { return "Invalid discount: {reason}" }
        when emptyOrder { return "Order has no items" }
    }
}

public function quoteOrder(items: List of LineItem, discount: Discount) returning Integer or error Text {
    let subtotal = calculateSubtotal(items) or fail using describeError
    let discounted = applyDiscount(discount, subtotal) or fail using describeError
    return discounted
}

function traceSample(tag: Text, val: Integer) returns Integer {
    print("sample:{tag}")
    return val
}

function main() {
    let base = LineItem { title: "Coffee", cents: 1800, quantity: 1 }
    let items = [
        copy base with { quantity: 2 },
        LineItem { title: "Filters", cents: 600, quantity: 1 },
        LineItem { title: "Cup", cents: 300, quantity: 3 },
    ]

    // 1. Plain-English `require`, `between`, comma `when`, `return` auto-wrap, `or fail using`
    let okQuote = quoteOrder(items, Discount.percentage(10))
    if okQuote fails with err {
        print("UNEXPECTED:{err}")
    } otherwise {
        print("quote_ok={okQuote}")
    }

    let badQuote = quoteOrder(items, Discount.percentage(150))
    if badQuote fails with reason {
        print("quote_err={reason}")
    }

    let emptyQuote = quoteOrder([], Discount.none)
    if emptyQuote fails with reason {
        print("empty_err={reason}")
    }

    // 2. Tail-of-block narrowing + `exists` + `is missing` + `if ... exists and ...`
    let firstItem = first of items
    let firstTitle = if firstItem exists then firstItem.title otherwise "Unknown"
    let lastItem = last of items
    let lastTitle = if lastItem is missing then "None" otherwise lastItem.title
    variable premiumFirst = false
    if firstItem exists and firstItem.cents is between 1000 and 2000 {
        set premiumFirst to true
    }
    print("ends={firstTitle}|{lastTitle}|premium={premiumFirst}")

    // 3. `keep ... where ...`, `collect ... for each ...`, `sum of`, `join ... with`, `size of`
    let minCents = 500
    let expensive = keep item in items where item.cents is above minCents
    let prefix = "Item"
    let labels = collect "{prefix}:{item.title}" for each item in expensive
    let labelLine = join labels with ", "
    let lineTotals = collect item.cents * item.quantity for each item in items
    let grandTotal = sum of lineTotals
    print("col={size of expensive}|{labelLine}|{grandTotal}")

    // 4. Safe bracket reads & `lookup ... in ...` + plain-call helpers (`parseInteger`, `divide`, `allOk`)
    variable counts: Map of Text to Integer = {}
    counts["coffee"] = 2
    counts["tea"] = 5
    let c1 = counts["coffee"] or default 0
    let c2 = lookup "missing" in counts or default -1
    variable secondName = "none"
    if items[1] has value item {
        set secondName to item.title
    }
    let parsed = allOk([parseInteger("100"), parseInteger("250"), divide(90, 3)])
    if parsed succeeds with nums {
        print("helpers={c1}|{c2}|{secondName}|{sum of nums}")
    }

    // 5. `repeat N times` + `for each i from 0 up to 4` + single-evaluation `is between`
    variable repCount = 0
    repeat 3 times {
        increase repCount by 1
    }
    variable upToSum = 0
    for each i from 0 up to 4 {
        increase upToSum by i
    }
    let inRange = traceSample("in", 5) is between 1 and 5
    let outRange = traceSample("out", 13) is not between 1 and 5
    let reversed = 5 is between 10 and 1
    print("loops={repCount}|{upToSum}|{inRange}|{outRange}|{reversed}")
}
"#;
    let (_, checked) = compile_source("plain_pseudocode_e2e", src, &Target::all())
        .unwrap_or_else(|(sources, diags)| panic!("{}", render_diagnostics(&diags, &sources)));

    let dir = work_dir("plain-pseudocode-e2e");
    let ts_out = build_and_run_target(&checked, &dir, Target::TypeScript);
    let go_out = build_and_run_target(&checked, &dir, Target::Go);
    let rs_out = build_and_run_target(&checked, &dir, Target::Rust);

    let expected = "\
quote_ok=4590
quote_err=Invalid discount: Percentage must be between 0 and 100
empty_err=Order has no items
ends=Coffee|Cup|premium=true
col=2|Item:Coffee, Item:Filters|5100
helpers=2|-1|Filters|380
sample:in
sample:out
loops=3|6|true|true|false
";
    assert_eq!(ts_out, expected, "TypeScript output mismatch:\n{}", ts_out);
    assert_eq!(go_out, expected, "Go output mismatch:\n{}", go_out);
    assert_eq!(rs_out, expected, "Rust output mismatch:\n{}", rs_out);
}

#[test]
fn english_examples_run_on_all_targets() {
    for (name, expected) in [
        (
            "showcase",
            "Slow errors: orders:415ms, checkout:510ms
Services: checkout, orders, payments
Fastest: checkout, slowest: checkout
Time in failed requests: 1125ms
Total after discount and tax: 1089 cents
Clamped reading: -100, rounded bucket: 8
",
        ),
        (
            "checkout",
            "finish A\nunlock A\ncharge-2500\nfinish B\nunlock B\ndeclined\ninvalid amount\n4, item-3\nitem-1, item-2, item-3, item-4, item-5\ncheck sample\nready\ncheck \ncheck \noffline\ntimeout\n",
        ),
    ] {
        let path = format!("examples/plain-english/{name}.clarity");
        let (_, program) = compile_path(Path::new(&path), &Target::all())
            .unwrap_or_else(|(sources, diags)| panic!("{}", render_diagnostics(&diags, &sources)));
        for target in Target::all() {
            let output =
                build_and_run_target(&program, &work_dir(&format!("english-{name}")), target);
            assert_eq!(output, expected, "{name} on {target:?}");
        }
    }
}

#[test]
fn query_limits_rounding_and_optional_fields_preserve_values() {
    let source = r#"
record Sample {
    id: Integer
    note: optional Text
}
function visible(n: Integer) returns Boolean {
    print("read {n}")
    return n is positive
}
function normalize(raw: optional Float) returns Float {
    let percentage = round (raw or default 0.0) * 100.0 to nearest
    require percentage is between 0 and 50 otherwise return 0.0
    return percentage / 100.0
}
choice ServiceError {
    offline
    timeout
}
retryable async function ping() returns Integer or error ServiceError {
    fail with offline
}
function trace() returns Text {
    print("arguments")
    return "probe"
}
retryable async function probe(name: Text) returns Integer or error Text {
    print(name)
    fail with "offline"
}
async function main() {
    let samples = [
        Sample { id: -1, note: none },
        Sample { id: 2, note: some("second") },
        Sample { id: 1, note: none },
    ]
    let matches = from samples where visible(id) take 1 select id
    let empty = from samples where visible(id) take 0
    let sortedEmpty = from samples where visible(id) order by id take 0
    print(size of sortedEmpty)
    let noneFound = from empty first
    let missing = noneFound?.note or default "missing"
    let note = samples[1]?.note or default "missing"
    let selected = matches[0] or default 0
    print("{selected} {missing} {note}")
    let low = -5 plus 10 percent rounded to nearest
    let high = 5 plus 10 percent rounded to nearest
    let neg = round -1.5 to nearest
    let fraction = normalize(some(0.126))
    let small = clamp -5.0 between -2 and 3
    print("{low} {high} {neg} {fraction} {small}")
    let expired = ping() retry up to 2 times timeout after 0 milliseconds
    if expired fails with reason {
        check reason {
            when offline { print("unexpected") }
            when timeout { print("deadline") }
        }
    }
    let answer = probe(trace()) retry up to 2 times
    if answer fails with reason { print(reason) }
}
"#;
    let (_, program) = compile_source("query_edges", source, &Target::all())
        .unwrap_or_else(|(sources, diags)| panic!("{}", render_diagnostics(&diags, &sources)));
    for target in Target::all() {
        let actual = build_and_run_target(&program, &work_dir("query-edges"), target);
        assert_eq!(
            actual,
            "read -1\nread 2\n0\n2 missing second\n-5 6 -1 0.13 -2\ndeadline\narguments\nprobe\nprobe\nprobe\noffline\n",
            "{target:?}"
        );
    }
}
