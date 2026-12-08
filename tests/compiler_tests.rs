use std::fs;
use std::path::Path;

use clarity::ast::Target;
use clarity::codegen;
use clarity::compile_path;
use clarity::compile_source;
use clarity::diagnostics::render_diagnostics;

fn assert_err_code(src: &str, targets: &[Target], expected_code: &str) {
    match compile_source("test_case", src, targets) {
        Ok(_) => panic!(
            "Expected error code {} but compilation succeeded",
            expected_code
        ),
        Err((sources, diags)) => {
            let rendered = render_diagnostics(&diags, &sources);
            assert!(
                diags.iter().any(|d| d.code == expected_code),
                "Expected error code {}, got:\n{}",
                expected_code,
                rendered
            );
        }
    }
}

#[test]
fn parses_and_checks_plain_english_error_chain_and_coalesce() {
    let src = r#"
choice AppError {
    badNumber(raw: Text)
    tooSmall(value: Whole)
}

to ensurePositive (n: Whole) returning Whole or fails with AppError {
    if n is at most 0 {
        fail with AppError.tooSmall(n)
    }
    succeed with n
}

to formatErr (e: AppError) returning Text {
    check e {
        when badNumber(raw) { return "bad:{raw}" }
        when tooSmall(v) { return "small:{v}" }
    }
}

to runPipeline (raw: Text) returning Text {
    return parse whole from (raw)
        then change error with (msg) { AppError.badNumber(msg) }
        then try via ensurePositive
        then transform with (n) { "value={n * 2}" }
        then change error via formatErr
        then recover with (msg) { ok("recovered:{msg}") }
        or default "fallback"
}
"#;

    let (_, checked) =
        compile_source("railway", src, &Target::all()).expect("valid error chain compiles");

    let ts = codegen::generate_for_target(&checked, Target::TypeScript);
    let ts_src = ts
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("src/railway.ts"))
        .expect("ts file");
    assert!(ts_src.content.contains("from \"./_clarity_runtime.js\""));
    assert!(!ts_src.content.contains("from \"neverthrow\""));
    assert!(ts_src.content.contains(".mapErr("));
    assert!(ts_src.content.contains(".andThen("));
    assert!(ts_src.content.contains(".map("));
    assert!(ts_src.content.contains(".orElse("));
    assert!(ts_src.content.contains(".unwrapOr("));

    let runtime_ts = ts
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("src/_clarity_runtime.ts"))
        .expect("runtime ts");
    assert!(runtime_ts.content.contains("export class Ok<T, E>"));
    assert!(runtime_ts.content.contains("export class Err<T, E>"));
    assert!(runtime_ts.content.contains("export function fromThrowable"));
    assert!(runtime_ts.content.contains("export function clarityResolveDefault"));

    let pkg_json = ts
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("package.json"))
        .expect("package.json");
    assert!(!pkg_json.content.contains("neverthrow"));
    assert!(pkg_json.content.contains("\"dependencies\": {}"));

    let go = codegen::generate_for_target(&checked, Target::Go);
    let go_src = go
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("railway.go"))
        .expect("go file");
    assert!(go_src.content.contains("clarityrt.MapErr("));
    assert!(go_src.content.contains("clarityrt.AndThen("));
    assert!(go_src.content.contains("clarityrt.Map("));
    assert!(go_src.content.contains("clarityrt.OrElse("));
    assert!(go_src.content.contains(".UnwrapOr("));

    let rs = codegen::generate_for_target(&checked, Target::Rust);
    let rs_src = rs
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("src/lib.rs"))
        .expect("rust lib.rs");
    assert!(rs_src.content.contains(".map_err("));
    assert!(rs_src.content.contains(".and_then("));
    assert!(rs_src.content.contains(".map("));
    assert!(rs_src.content.contains(".or_else("));
    assert!(rs_src.content.contains(".unwrap_or("));
}

#[test]
fn rejects_immutable_reassignment() {
    let src = r#"
to demo returning Whole {
    total = 10
    set total to 20
    return total
}
"#;
    assert_err_code(src, &Target::all(), "E305");
}

#[test]
fn rejects_immutable_list_append() {
    let src = r#"
to demo {
    items = [1, 2]
    append 3 to items
}
"#;
    assert_err_code(src, &Target::all(), "E305");
}

#[test]
fn rejects_non_exhaustive_choice_check() {
    let src = r#"
choice Status {
    pending
    paid
    failed(reason: Text)
}

to label (s: Status) returning Text {
    check s {
        when pending { return "pending" }
        when paid { return "paid" }
    }
}
"#;
    assert_err_code(src, &Target::all(), "E310");
}

#[test]
fn rejects_non_exhaustive_result_check() {
    let src = r#"
to f (r: Whole or fails with Text) returning Whole {
    check r {
        when ok(v) { return v }
    }
}
"#;
    assert_err_code(src, &Target::all(), "E310");
}

#[test]
fn enforces_deep_pattern_exhaustiveness_and_unreachable_arms() {
    // Missing nested choice variant inside Result error(...)
    let missing_nested_variant = r#"
choice OrderError {
    invalidId(raw: Text)
    notFound(id: Whole)
}

to handle (r: Text or fails with OrderError) returning Text {
    check r {
        when ok(body) { return body }
        when error(invalidId(raw)) { return raw }
    }
}
"#;
    let (_, diags) = compile_source("deep_e310", missing_nested_variant, &Target::all()).unwrap_err();
    assert!(
        diags.iter().any(|d| d.code == "E310" && d.message.contains("error(notFound")),
        "Expected nested missing witness 'error(notFound(...))', got: {:?}",
        diags
    );

    // Guarded arms alone do NOT satisfy exhaustiveness
    let guarded_only = r#"
to classify (n: Whole) returning Text {
    check n {
        when x where x is above 0 { return "pos" }
        when x where x is at most 0 { return "non-pos" }
    }
}
"#;
    assert_err_code(guarded_only, &Target::all(), "E310");

    // Non-exhaustive list pattern (missing 2+ element lists)
    let missing_list_tail = r#"
to inspectList (xs: List of Whole) returning Text {
    check xs {
        when [] { return "empty" }
        when [only] { return "one" }
    }
}
"#;
    assert_err_code(missing_list_tail, &Target::all(), "E310");

    // Exhaustive list pattern (`[]` + `[first, then rest]`) compiles cleanly!
    let exhaustive_list = r#"
to inspectList (xs: List of Whole) returning Text {
    check xs {
        when [] { return "empty" }
        when [first, then rest] { return "{first}+{length of (rest)}" }
    }
}
"#;
    assert!(compile_source("list_ok", exhaustive_list, &Target::all()).is_ok());

    // Unreachable arm shadowed by earlier catch-all -> E311
    let unreachable_arm = r#"
choice Color {
    red
    blue
}

to label (c: Color) returning Text {
    check c {
        when anything else { return "any" }
        when red { return "red" }
    }
}
"#;
    assert_err_code(unreachable_arm, &Target::all(), "E311");

    // Mismatched bindings in `or` pattern -> E309
    let mismatched_or = r#"
choice Num {
    one(a: Whole)
    two(b: Whole)
}

to bad (n: Num) returning Whole {
    check n {
        when one(a) or two(b) { return a }
    }
}
"#;
    assert_err_code(mismatched_or, &Target::all(), "E309");
}

#[test]
fn rejects_missing_return_path() {
    let src = r#"
to classify (n: Whole) returning Text {
    if n is above 0 {
        return "positive"
    }
}
"#;
    assert_err_code(src, &Target::all(), "E312");
}

#[test]
fn rejects_or_fail_outside_result_action() {
    let src = r#"
to bad (raw: Text) returning Whole {
    n = parse whole from (raw) or fail
    return n
}
"#;
    assert_err_code(src, &Target::all(), "E313");
}

#[test]
fn rejects_invalid_map_key_type() {
    let src = r#"
to bad {
    m: Map of Decimal to Text = {}
    ignore m
}
"#;
    assert_err_code(src, &Target::all(), "E302");
}

#[test]
fn rejects_conflicting_cross_target_signatures() {
    let src = r#"
from typescript "slugify" version "^1.6.6" {
    to makeSlug (input: Text) returning Text as default
}

from rust "slug" version "0.1" {
    to makeSlug (input: Text) returning Whole as "slug::slugify"
}
"#;
    assert_err_code(src, &Target::all(), "E402");
}

#[test]
fn rejects_unbound_target_package_call() {
    let src = r#"
from go "strings" {
    to uppercase (s: Text) returning Text as "ToUpper"
}

to loud (s: Text) returning Text {
    return uppercase (s)
}
"#;
    assert!(compile_source("go_only", src, &[Target::Go]).is_ok());
    assert_err_code(src, &[Target::Rust], "E401");
    assert_err_code(src, &[Target::TypeScript], "E401");
}

#[test]
fn detects_circular_module_imports() {
    let dir = std::env::temp_dir().join("clarity_test_cycle");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    fs::write(
        dir.join("a.clarity"),
        "from \"./b\" use { fb }\npublic to fa returning Whole { return fb() }\n",
    )
    .unwrap();
    fs::write(
        dir.join("b.clarity"),
        "from \"./a\" use { fa }\npublic to fb returning Whole { return fa() }\n",
    )
    .unwrap();

    let err = compile_path(&dir.join("a.clarity"), &Target::all()).unwrap_err();
    assert!(
        err.1.iter().any(|d| d.code == "E203"),
        "Expected E203 circular import, got: {}",
        render_diagnostics(&err.1, &err.0)
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn rejects_importing_private_symbol() {
    let dir = std::env::temp_dir().join("clarity_test_private");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    fs::write(
        dir.join("secret.clarity"),
        "to hidden returning Whole { return 1 }\n",
    )
    .unwrap();
    fs::write(
        dir.join("main.clarity"),
        "from \"./secret\" use { hidden }\nto main { print(text of (hidden())) }\n",
    )
    .unwrap();

    let err = compile_path(&dir.join("main.clarity"), &Target::all()).unwrap_err();
    assert!(
        err.1.iter().any(|d| d.code == "E205"),
        "Expected E205 private symbol import error, got: {}",
        render_diagnostics(&err.1, &err.0)
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn go_stdlib_example_rejects_other_targets() {
    let example = Path::new("examples/go-stdlib-demo");
    assert!(compile_path(example, &[Target::Go]).is_ok());
    let rust_err = compile_path(example, &[Target::Rust]).unwrap_err();
    assert!(rust_err.1.iter().any(|d| d.code == "E401"));
    let ts_err = compile_path(example, &[Target::TypeScript]).unwrap_err();
    assert!(ts_err.1.iter().any(|d| d.code == "E401"));
}

#[test]
fn borrow_proof_rejects_mutating_captured_outer_variable_in_lambda() {
    let src = r#"
to bad returning Whole {
    mutable count = 0
    res = parse whole from ("10") then transform with (n) {
        increase count by 1
        return n
    }
    return res or default 0
}
"#;
    assert_err_code(src, &Target::all(), "E316");
}

#[test]
fn borrow_proof_rejects_mutating_collection_while_iterating() {
    let src = r#"
to bad {
    mutable items = [1, 2, 3]
    for each x in items {
        append x to items
    }
}
"#;
    assert_err_code(src, &Target::all(), "E318");
}

#[test]
fn borrow_proof_tracks_single_use_external_handles_and_allows_repeated_borrows() {
    let valid_multi_borrow = r#"
from rust "url" version "2.5" {
    type RustUrl as "url::Url"
    to parseU (borrowed raw: Text) returning RustUrl or fails with Text as "url::Url::parse"
    method host (borrowed self: RustUrl) returning optional Text as "host_str"
    method path (borrowed self: RustUrl) returning Text as "path"
    method consumeU (self: RustUrl) returning Text as "into"
}

to inspect (raw: Text) returning Text or fails with Text {
    u = parseU(raw) or fail
    h = host(u) or default ""
    p = path(u)
    full = consumeU(u)
    succeed with "{h}{p}={full}"
}
"#;
    let (_, checked) = compile_source("affine_ok", valid_multi_borrow, &[Target::Rust])
        .expect("repeated borrows followed by single consuming move must pass");
    let rs = codegen::generate_for_target(&checked, Target::Rust);
    let lib_rs = rs
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("src/lib.rs"))
        .expect("lib.rs");
    assert!(lib_rs.content.contains("#![forbid(unsafe_code)]"));

    let invalid_use_after_move = r#"
from rust "url" version "2.5" {
    type RustUrl as "url::Url"
    to parseU (borrowed raw: Text) returning RustUrl or fails with Text as "url::Url::parse"
    method host (borrowed self: RustUrl) returning optional Text as "host_str"
    method consumeU (self: RustUrl) returning Text as "into"
}

to bad (raw: Text) returning Text or fails with Text {
    u = parseU(raw) or fail
    first = consumeU(u)
    second = host(u) or default ""
    succeed with "{first}:{second}"
}
"#;
    assert_err_code(invalid_use_after_move, &[Target::Rust], "E317");
}

#[test]
fn rejects_wait_for_outside_async_action() {
    let src = r#"
from typescript "@nestjs/core" version "^11.0.0" use { NestFactory }

to bad {
    ignore wait for ask NestFactory to create({})
}
"#;
    assert_err_code(src, &[Target::TypeScript], "E319");
}

#[test]
fn inferred_host_imports_still_enforce_target_safety() {
    let src = r#"
from typescript "hono" version "^4.7.0" use { Hono }

to make {
    app = new Hono()
    return app
}
"#;
    assert!(compile_source("hono_ok", src, &[Target::TypeScript]).is_ok());
    assert_err_code(src, &[Target::Rust], "E401");
    assert_err_code(src, &[Target::Go], "E401");
}

#[test]
fn parses_and_emits_decorators_constructor_di_and_side_effect_imports() {
    let src = r#"
from typescript "reflect-metadata"
from typescript "zone.js"
from typescript "express" use { type Response }
from typescript "@nestjs/common" use {
    Controller,
    Get,
    Param,
    Res,
    Injectable,
    Inject,
    Module,
    UseGuards,
    ParseIntPipe,
}

marked with Injectable()
public class OrdersService {
    public to ping returning Text {
        return "ok"
    }
}

marked with Controller("")
public class OrdersController {
    needs ordersService: OrdersService using Inject(OrdersService)

    handling UseGuards("auth")
    handling Get("orders/:id")
    public to getOrder (rawId: Text from Param("id") from ParseIntPipe()) replying (res: Response from Res()) {
        tell res to status(200) then send(ask ordersService to ping())
    }
}

marked with Module({ controllers: [OrdersController], providers: [OrdersService] })
public class AppModule {}
"#;

    let (_, checked) =
        compile_source("server", src, &[Target::TypeScript]).expect("decorators compile");
    let ts = codegen::generate_for_target(&checked, Target::TypeScript);
    let server_ts = ts
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("src/server.ts"))
        .expect("src/server.ts");

    assert!(server_ts.content.contains("import \"reflect-metadata\";"));
    assert!(server_ts.content.contains("import \"zone.js\";"));
    assert!(server_ts.content.contains("@Injectable()"));
    assert!(server_ts.content.contains("@Controller(\"\")"));
    assert!(
        server_ts
            .content
            .contains("@Inject(OrdersService) private readonly ordersService: OrdersService")
    );
    assert!(server_ts.content.contains("@UseGuards(\"auth\")"));
    assert!(server_ts.content.contains("@Get(\"orders/:id\")"));
    assert!(
        server_ts
            .content
            .contains("@Param(\"id\") @ParseIntPipe() rawId: string")
    );
    assert!(server_ts.content.contains("@Res() res: Response"));
    assert!(
        server_ts
            .content
            .contains("@Module(({ controllers: [OrdersController], providers: [OrdersService] }))")
    );
}

#[test]
fn rejects_marked_with_on_top_level_actions() {
    let src = r#"
from typescript "@nestjs/common" use { Injectable }

marked with Injectable()
to notAClass returning Whole {
    return 1
}
"#;
    assert_err_code(src, &[Target::TypeScript], "E110");
}

#[test]
fn loads_dependencies_from_clarity_toml_manifest() {
    let dir = std::env::temp_dir().join("clarity_test_manifest_deps");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("src")).unwrap();

    fs::write(
        dir.join("clarity.toml"),
        r#"[project]
name = "manifest-demo"
version = "0.2.0"
entry = "src/main.clarity"

[dependencies.ts]
"@nestjs/common" = "^11.0.0"
express = "^5.1.0"

[dev-dependencies.ts]
"@types/express" = "^5.0.1"

[dependencies.go]
"github.com/gosimple/slug" = "v1.15.0"

[dependencies.rust]
slug = "0.1"
serde = { version = "1.0", features = ["derive"] }
"#,
    )
    .unwrap();

    fs::write(
        dir.join("src/main.clarity"),
        "to main {\n    print(\"ok\")\n}\n",
    )
    .unwrap();

    let (_, checked) = compile_path(&dir, &Target::all()).expect("manifest project compiles");

    let ts = codegen::generate_for_target(&checked, Target::TypeScript);
    let pkg_json = ts
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("package.json"))
        .expect("package.json");
    assert!(pkg_json.content.contains("\"@nestjs/common\": \"^11.0.0\""));
    assert!(pkg_json.content.contains("\"express\": \"^5.1.0\""));
    assert!(pkg_json.content.contains("\"@types/express\": \"^5.0.1\""));

    let go = codegen::generate_for_target(&checked, Target::Go);
    let go_mod = go
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("go.mod"))
        .expect("go.mod");
    assert!(go_mod.content.contains("github.com/gosimple/slug v1.15.0"));

    let rs = codegen::generate_for_target(&checked, Target::Rust);
    let cargo_toml = rs
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("Cargo.toml"))
        .expect("Cargo.toml");
    assert!(cargo_toml.content.contains("slug = \"0.1\""));
    assert!(
        cargo_toml
            .content
            .contains("serde = { version = \"1.0\", features = [\"derive\"] }")
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn loads_dependencies_from_native_package_files_with_manifest_precedence() {
    let dir = std::env::temp_dir().join("clarity_test_native_pkg_files");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("src")).unwrap();

    fs::write(
        dir.join("package.json"),
        r#"{
  "name": "native-demo",
  "dependencies": {
    "express": "^5.0.0",
    "hono": "^4.7.0"
  },
  "devDependencies": {
    "@types/express": "^5.0.1"
  }
}
"#,
    )
    .unwrap();

    fs::write(
        dir.join("go.mod"),
        r#"module example.com/native-demo

go 1.24

require (
    github.com/go-chi/chi/v5 v5.2.0
    github.com/gosimple/slug v1.15.0
)
"#,
    )
    .unwrap();

    fs::write(
        dir.join("Cargo.toml"),
        r#"[package]
name = "native_demo"
version = "0.1.0"
edition = "2024"

[dependencies]
tiny_http = "0.11"
serde = { version = "1.0", features = ["derive"] }
"#,
    )
    .unwrap();

    fs::write(
        dir.join("clarity.toml"),
        r#"[project]
name = "native-demo"
entry = "src/main.clarity"

[dependencies.typescript]
express = "^5.1.0"

[dependencies.go]
"github.com/go-chi/chi/v5" = "v5.2.1"

[dependencies.rust]
tiny_http = "0.12"
"#,
    )
    .unwrap();

    fs::write(
        dir.join("src/main.clarity"),
        "to main { print(\"ok\") }\n",
    )
    .unwrap();

    let (_, checked) = compile_path(&dir, &Target::all()).expect("native pkg project compiles");

    let ts = codegen::generate_for_target(&checked, Target::TypeScript);
    let pkg_json = ts
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("package.json"))
        .expect("package.json");
    assert!(pkg_json.content.contains("\"express\": \"^5.1.0\""));
    assert!(pkg_json.content.contains("\"hono\": \"^4.7.0\""));
    assert!(pkg_json.content.contains("\"@types/express\": \"^5.0.1\""));

    let go = codegen::generate_for_target(&checked, Target::Go);
    let go_mod = go
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("go.mod"))
        .expect("go.mod");
    assert!(go_mod.content.contains("github.com/go-chi/chi/v5 v5.2.1"));
    assert!(go_mod.content.contains("github.com/gosimple/slug v1.15.0"));

    let rs = codegen::generate_for_target(&checked, Target::Rust);
    let cargo_toml = rs
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("Cargo.toml"))
        .expect("Cargo.toml");
    assert!(cargo_toml.content.contains("tiny_http = \"0.12\""));
    assert!(
        cargo_toml
            .content
            .contains("serde = { version = \"1.0\", features = [\"derive\"] }")
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn parses_class_methods_ask_wait_and_let_check() {
    let src = r#"
from typescript "@nestjs/common" use { Injectable, Inject }

record HttpReply {
    status: Whole
    body: Text
}

marked with Injectable()
public class OrdersService {
    public to getOrderSummary (id: Text) returning Text or fails with Text {
        succeed with "order:{id}"
    }

    public async to fetchNote (id: Text) returning Text {
        return "note:{id}"
    }
}

public class OrdersController {
    needs ordersService: OrdersService using Inject(OrdersService)

    public async to handleOrder (orderId: Text) returning Text {
        reply = check ask ordersService to getOrderSummary(orderId) {
            when ok(body) { HttpReply { status: 200, body } }
            when error(msg) { HttpReply { status: 400, body: msg } }
        }
        second = ask ordersService to getOrderSummary(orderId) or default "missing"
        note = wait for ask ordersService to fetchNote(orderId)
        return "{reply.status}:{reply.body}|{second}|{note}"
    }
}
"#;

    let (_, checked) =
        compile_source("orders", src, &[Target::TypeScript]).expect("class methods compile");
    let ts = codegen::generate_for_target(&checked, Target::TypeScript);
    let orders_ts = ts
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("src/orders.ts"))
        .expect("src/orders.ts");

    assert!(orders_ts.content.contains("this.ordersService.getOrderSummary(orderId)"));
    assert!(orders_ts.content.contains("await this.ordersService.fetchNote(orderId)"));
    assert!(!orders_ts.content.contains(": any"));
    assert!(!orders_ts.content.contains("any[]"));
    assert!(!orders_ts.line_spans.is_empty());
}

#[test]
fn verifies_mixfix_phrase_signatures_and_target_casing_across_all_three_targets() {
    let src = r#"
choice PairError {
    mismatch(expected: Text, actual: Whole)
}

to formatEntry (label: Text) with (count: Whole) returning Text {
    return "{label}={count}"
}

to demo returning Text {
    a = formatEntry("items") with (7)
    div = divide (90) by (3) or default 0
    err = PairError.mismatch(actual: div, expected: a)
    check err {
        when mismatch(expected, actual) {
            return "{expected}:{actual}"
        }
    }
}
"#;

    let (_, checked) =
        compile_source("named_args", src, &Target::all()).expect("mixfix phrases compile");

    let ts = codegen::generate_for_target(&checked, Target::TypeScript);
    let ts_src = ts
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("src/named_args.ts"))
        .expect("ts file");
    assert!(ts_src.content.contains("formatEntry(\"items\", 7)"));
    assert!(ts_src.content.contains("claritySafeDivide(90, 3)"));

    let go = codegen::generate_for_target(&checked, Target::Go);
    let go_src = go
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("named_args.go"))
        .expect("go file");
    assert!(go_src.content.contains("fn_FormatEntry(\"items\", int64(7))"));
    assert!(go_src.content.contains("clarityrt.SafeDivide(int64(90), int64(3))"));

    let rs = codegen::generate_for_target(&checked, Target::Rust);
    let rs_src = rs
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("src/lib.rs"))
        .expect("rust lib.rs");
    assert!(rs_src.content.contains("format_entry(\"items\".to_string(), 7_i64)"));
    assert!(rs_src.content.contains("crate::clarity_runtime::safe_divide(90_i64, 3_i64)"));
}

#[test]
fn rejects_wrong_mixfix_phrase_and_invalid_named_arguments_with_e307() {
    // Wrong mixfix preposition (`using` instead of `to`)
    assert_err_code(
        r#"
to applyBonus (bonus: Whole) to (amount: Whole) returning Whole {
    return amount + bonus
}
to bad returning Whole {
    return applyBonus(5) using (10)
}
"#,
        &Target::all(),
        "E307",
    );

    // Invalid named argument on choice constructor
    assert_err_code(
        r#"
choice Pair {
    both(left: Whole, right: Whole)
}
to bad returning Pair {
    return Pair.both(wrong: 1, right: 2)
}
"#,
        &Target::all(),
        "E307",
    );

    // Named argument rejected on inferred host method
    assert_err_code(
        r#"
from typescript "express" use default as express
to bad {
    app = express()
    tell app to listen(port: 3000)
}
"#,
        &[Target::TypeScript],
        "E307",
    );
}

#[test]
fn parses_and_emits_stream_actions_and_class_stream_methods() {
    let src = r#"
public stream to produceTwo (prefix: Text) emitting Text {
    emit "{prefix}:1"
    emit "{prefix}:2"
}

public stream to forwardItems (inputStream: Stream of Text) emitting Text {
    emit all (inputStream)
}

public async to collectCount (inputStream: Stream of Text) returning Whole {
    mutable count = 0
    wait for each _item in inputStream {
        increase count by 1
    }
    return count
}
"#;

    let (_, checked) =
        compile_source("streams", src, &Target::all()).expect("streams compile on all targets");

    let ts = codegen::generate_for_target(&checked, Target::TypeScript);
    let ts_src = ts
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("src/streams.ts"))
        .expect("ts file");
    assert!(
        ts_src
            .content
            .contains("export async function* produceTwo(prefix: string): AsyncGenerator<string, void, void>")
    );
    assert!(ts_src.content.contains("inputStream: AsyncIterable<string>"));
    assert!(ts_src.content.contains("yield* inputStream;"));
    assert!(ts_src.content.contains("for await (const _item of inputStream)"));

    let go = codegen::generate_for_target(&checked, Target::Go);
    let go_src = go
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("streams.go"))
        .expect("go file");
    assert!(go_src.content.contains("clarityrt.Stream[string]"));
    assert!(go_src.content.contains("return func(__yield func(string) bool)"));
    assert!(go_src.content.contains("for _item := range inputStream"));

    let rs = codegen::generate_for_target(&checked, Target::Rust);
    let rs_src = rs
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("src/lib.rs"))
        .expect("rust lib.rs");
    assert!(rs_src.content.contains("crate::clarity_runtime::Stream<String>"));
    assert!(rs_src.content.contains("crate::clarity_runtime::Stream::spawn(move |__tx|"));
    assert!(rs_src.content.contains("for _item in input_stream"));

    let cls_src = r#"
public class EventFeed {
    public stream to events (topic: Text) emitting Text {
        emit "{topic}:ready"
    }
}
"#;
    let (_, cls_checked) =
        compile_source("cls_stream", cls_src, &[Target::TypeScript]).expect("class stream compiles");
    let cls_ts = codegen::generate_for_target(&cls_checked, Target::TypeScript);
    let cls_file = cls_ts
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("src/cls_stream.ts"))
        .expect("cls ts file");
    assert!(
        cls_file
            .content
            .contains("async *events(topic: string): AsyncGenerator<string, void, void>")
    );
}

#[test]
fn enforces_stream_static_safety_rules() {
    // E320: emit outside stream to
    assert_err_code("async to bad { emit 1 }", &Target::all(), "E320");

    // E320: emit inside lambda nested inside stream to
    assert_err_code(
        r#"
stream to bad emitting Whole {
    ignore parse whole from ("1") then transform with (n) {
        emit n
        return n
    }
}
"#,
        &Target::all(),
        "E320",
    );

    // E321: return value inside stream to
    assert_err_code(
        r#"
stream to bad emitting Whole {
    return 42
}
"#,
        &Target::all(),
        "E321",
    );

    // E321: `or return <value>` inside stream to
    assert_err_code(
        r#"
stream to bad (xs: List of Whole) emitting Whole {
    first = first of (xs) or return 0
    emit first
}
"#,
        &Target::all(),
        "E321",
    );

    // E319: wait for each outside async/stream
    assert_err_code(
        r#"
stream to nums emitting Whole { emit 1 }
to bad {
    wait for each n in nums() {
        print(text of (n))
    }
}
"#,
        &Target::all(),
        "E319",
    );

    // E303: synchronous `for each` on Stream
    assert_err_code(
        r#"
stream to nums emitting Whole { emit 1 }
async to bad {
    for each n in nums() {
        print(text of (n))
    }
}
"#,
        &Target::all(),
        "E303",
    );

    // E317: single-use double consumption of a Stream variable
    assert_err_code(
        r#"
stream to nums emitting Whole { emit 1 }
async to bad {
    s = nums()
    wait for each a in s { print(text of (a)) }
    wait for each b in s { print(text of (b)) }
}
"#,
        &Target::all(),
        "E317",
    );

    // E110: redundant `async stream to`
    assert_err_code(
        "async stream to bad emitting Whole { emit 1 }",
        &Target::all(),
        "E110",
    );
}

#[test]
fn enforces_for_target_exhaustiveness_and_helpful_transfer_diagnostics() {
    // Missing rust arm in `for target`
    assert_err_code(
        r#"
to pick returning Whole {
    for target {
        on typescript, go { return 1 }
    }
}
"#,
        &Target::all(),
        "E401",
    );

    // Helpful transfer diagnostics for JS/Rust/TS symbols & keywords
    assert_err_code("fn f(a: Bool, b: Bool) -> Bool { return a && b }", &Target::all(), "E101");
    assert_err_code("fn f(a: Bool, b: Bool) -> Bool { return a || b }", &Target::all(), "E101");
    assert_err_code("fn f(a: Bool) -> Bool { return !a }", &Target::all(), "E101");
    assert_err_code("fn f(a: Int, b: Int) -> Bool { return a === b }", &Target::all(), "E101");
    assert_err_code("fn f(a: Int, b: Int) -> Bool { return a !== b }", &Target::all(), "E101");
    assert_err_code("fn f(raw: Text) -> Int ! Text { n = parse whole from (raw)?\n succeed n }", &Target::all(), "E101");
    assert_err_code("fn f(x: Int?) -> Int { return x ?? 0 }", &Target::all(), "E101");
    assert_err_code("fn f() { let x = 1\n ignore x }", &Target::all(), "E110");
    assert_err_code("fn f(x: Flag) -> Bool { return x }", &Target::all(), "E301");
}

#[test]
fn compiles_balanced_clarity_v2_syntax_across_all_three_targets() {
    let src = r#"
pub record Box<T> {
    value: T
    label: Text?
}

pub choice Status {
    pending
    active(score: Int)
    done
}

pub fn describeStatus(status: Status, limit: Int) -> Text {
    match status {
        when pending => return "waiting"
        when active(score) if score >= limit => return "vip:{score}"
        when active(score) => return "ok:{score}"
        else => return "finished"
    }
}

pub fn computeTotal(items: Int[], bonus: Int?) -> Int ! Text {
    if items is empty {
        fail "empty"
    }
    var sum = 0
    for item in items {
        sum += item
    }
    for i in 0..3 {
        sum += i
    }
    for j in 1..=2 {
        sum += j
    }
    var counts: Map<Text, Int> = {}
    counts["len"] = items.length
    extra = bonus or default 0
    if sum == 0 or sum < 0 or sum != sum {
        fail "invalid"
    }
    succeed sum + extra
}

pub fn unwrapBox<T>(b: Box<T>) -> T {
    return b.value
}
"#;
    let (_, checked) = compile_source("balanced_v2", src, &Target::all())
        .unwrap_or_else(|(sources, diags)| panic!("{}", render_diagnostics(&diags, &sources)));

    let ts = codegen::generate_for_target(&checked, Target::TypeScript);
    let ts_file = ts
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("src/balanced_v2.ts"))
        .expect("ts file");
    assert!(ts_file.content.contains("export function describeStatus("), "got:\n{}", ts_file.content);
    assert!(ts_file.content.contains("export function computeTotal("), "got:\n{}", ts_file.content);
    assert!(ts_file.content.contains("export function unwrapBox<T>("), "got:\n{}", ts_file.content);

    let go = codegen::generate_for_target(&checked, Target::Go);
    let go_file = go
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("balanced_v2.go"))
        .expect("go file");
    assert!(go_file.content.contains("func DescribeStatus("), "got:\n{}", go_file.content);
    assert!(go_file.content.contains("func ComputeTotal("), "got:\n{}", go_file.content);

    let rs = codegen::generate_for_target(&checked, Target::Rust);
    let rs_file = rs
        .files
        .iter()
        .find(|f| f.content.contains("pub fn describe_status"))
        .expect("rs file");
    assert!(rs_file.content.contains("pub fn compute_total("), "got:\n{}", rs_file.content);
    assert!(rs_file.content.contains("pub fn unwrap_box<T>("), "got:\n{}", rs_file.content);
}

#[test]
fn supports_throwing_exceptions_across_all_targets_for_backwards_compatibility() {
    let src = r#"
public record NotFoundError {
    code: Whole
    message: Text
}

public to requirePositive (x: Whole) returning Whole {
    if x is below 0 {
        throw "Value must be non-negative"
    }
    if x is 0 {
        throw NotFoundError { code: 404, message: "Missing" }
    }
    return x
}
"#;
    let (_, checked) = compile_source("throws", src, &Target::all()).expect("throw compiles");

    let ts = codegen::generate_for_target(&checked, Target::TypeScript);
    let ts_file = ts
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("src/throws.ts"))
        .expect("ts file");
    assert!(ts_file.content.contains("throw new Error(\"Value must be non-negative\");"), "got:\n{}", ts_file.content);
    assert!(ts_file.content.contains("throw ({ code: 404, message: \"Missing\" });"), "got:\n{}", ts_file.content);

    let go = codegen::generate_for_target(&checked, Target::Go);
    let go_file = go
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("throws.go"))
        .expect("go file");
    assert!(go_file.content.contains("panic(\"Value must be non-negative\")"), "got:\n{}", go_file.content);
    assert!(go_file.content.contains("panic(NotFoundError{Code: int64(404), Message: \"Missing\"})"), "got:\n{}", go_file.content);

    let rs = codegen::generate_for_target(&checked, Target::Rust);
    let rs_file = rs
        .files
        .iter()
        .find(|f| f.content.contains("pub fn require_positive"))
        .expect("rs file");
    assert!(rs_file.content.contains("panic!(\"{}\", \"Value must be non-negative\".to_string());"), "got:\n{}", rs_file.content);
    assert!(rs_file.content.contains("panic!(\"{:?}\", NotFoundError { code: 404_i64, message: \"Missing\".to_string() });"), "got:\n{}", rs_file.content);
}

#[test]
fn supports_generics_and_template_literal_types_across_all_targets() {
    let src = r#"
public type ApiPath = text like "/api/v{Whole}/{Text}"
public type Prefixed of T = text like "item:{T}"

public record Page of T {
    items: List of T
    total: Whole
}

public choice Either of (L, R) {
    left(value: L)
    right(value: R)
}

public to firstPage for any T (item: T) returning Page of T {
    return Page { items: [item], total: 1 }
}

public to buildRoute (version: Whole, slug: Text) returning ApiPath {
    return "/api/v{version}/{slug}"
}

public to demo returning Whole {
    page = firstPage(42)
    return page.total
}
"#;
    let (_, checked) = compile_source("generics", src, &Target::all()).expect("generics + template literal types compile");

    let ts = codegen::generate_for_target(&checked, Target::TypeScript);
    let ts_file = ts
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("src/generics.ts"))
        .expect("ts file");
    assert!(ts_file.content.contains("export type ApiPath = `/api/v${number}/${string}`;"), "got:\n{}", ts_file.content);
    assert!(ts_file.content.contains("export type Prefixed<T> = `item:${T}`;"), "got:\n{}", ts_file.content);
    assert!(ts_file.content.contains("export interface Page<T> {"), "got:\n{}", ts_file.content);
    assert!(ts_file.content.contains("export type Either<L, R> ="), "got:\n{}", ts_file.content);
    assert!(ts_file.content.contains("export function firstPage<T>(item: T): Page<T>"), "got:\n{}", ts_file.content);
    assert!(ts_file.content.contains("const page: Page<number> = firstPage(42);"), "got:\n{}", ts_file.content);

    let go = codegen::generate_for_target(&checked, Target::Go);
    let go_file = go
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("generics.go"))
        .expect("go file");
    assert!(go_file.content.contains("type ApiPath = string"), "got:\n{}", go_file.content);
    assert!(go_file.content.contains("type Page[T any] struct {"), "got:\n{}", go_file.content);
    assert!(go_file.content.contains("type Either[L any, R any] interface {"), "got:\n{}", go_file.content);
    assert!(go_file.content.contains("func FirstPage[T any](item T) Page[T]"), "got:\n{}", go_file.content);

    let rs = codegen::generate_for_target(&checked, Target::Rust);
    let rs_file = rs
        .files
        .iter()
        .find(|f| f.content.contains("pub struct Page<T>"))
        .expect("rs file");
    assert!(rs_file.content.contains("pub type ApiPath = String;"), "got:\n{}", rs_file.content);
    assert!(rs_file.content.contains("pub enum Either<L, R> {"), "got:\n{}", rs_file.content);
    assert!(rs_file.content.contains("pub fn first_page<T>(item: T) -> Page<T>"), "got:\n{}", rs_file.content);
}

#[test]
fn rejects_spaced_identifiers_and_compiles_camel_case_identifiers() {
    let valid = r#"
public record LeaseInfo {
    expiresAt: Whole
    probesInFlight: Whole
    fromProvider: Text
    defaultTtl: Whole
}

public to refreshLease (
    lease: LeaseInfo,
    nowSec: Whole
) returning Whole {
    mutable expiresAt = lease.expiresAt
    set expiresAt to nowSec + lease.defaultTtl
    mutable scores: Map of Text to Whole = {}
    set scores at lease.fromProvider to expiresAt + lease.probesInFlight
    return expiresAt
}
"#;
    let (_, checked) =
        compile_source("leases", valid, &Target::all()).expect("camelCase + PascalCase compile");
    let ts = codegen::generate_for_target(&checked, Target::TypeScript);
    let ts_file = ts
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("src/leases.ts"))
        .expect("ts file");
    assert!(ts_file.content.contains("expiresAt: number;"), "got:\n{}", ts_file.content);
    assert!(ts_file.content.contains("probesInFlight: number;"), "got:\n{}", ts_file.content);
    assert!(ts_file.content.contains("fromProvider: string;"), "got:\n{}", ts_file.content);
    assert!(ts_file.content.contains("defaultTtl: number;"), "got:\n{}", ts_file.content);

    let rs = codegen::generate_for_target(&checked, Target::Rust);
    let rs_file = rs
        .files
        .iter()
        .find(|f| f.content.contains("pub fn refresh_lease"))
        .expect("rs file");
    assert!(rs_file.content.contains("pub expires_at: i64,"), "got:\n{}", rs_file.content);
    assert!(rs_file.content.contains("pub probes_in_flight: i64,"), "got:\n{}", rs_file.content);

    // Spaced record/variable identifiers must be rejected with a helpful hint
    let (sources, diags) = compile_source(
        "spaced_rec",
        "public record Line Item {\n    total cents: Whole\n}\n",
        &Target::all(),
    )
    .unwrap_err();
    let rendered = render_diagnostics(&diags, &sources);
    assert!(
        rendered.contains("Clarity identifiers cannot contain spaces"),
        "expected helpful hint, got:\n{}",
        rendered
    );
    assert_err_code(
        "to demo returning Whole {\n    total cents = 10\n    return total cents\n}\n",
        &Target::all(),
        "E110",
    );
}

#[test]
fn compiles_clarity_v3_compact_guards_arrow_fns_inline_choices_and_in_operators() {
    let src = r#"
pub choice SyncStatus = pending | synced | failed | needsReview

pub record JobItem {
    id: Text
    type: Text
    retries: Int
}

pub fn double(n: Int) -> Int => n * 2

pub fn classify(status: Text, blocked: Text[]) -> Text ! Text {
    if status is empty => fail "status is required"
    if status in ["synced", "needsReview"] => succeed "done"
    if status not in blocked => succeed "ready"
    else => succeed "blocked"
}

pub fn checkChoice(step: SyncStatus) -> Int {
    match step {
        when synced | needsReview => return 1
        else => return 0
    }
}

pub fn pickDelay(urgent: Bool) -> Int => if urgent => 100 else 500
"#;
    let (_, checked) = compile_source("v3compact", src, &Target::all())
        .expect("v3 compact syntax compiles across all targets");

    let ts = codegen::generate_for_target(&checked, Target::TypeScript);
    let ts_file = ts
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("src/v3compact.ts"))
        .expect("ts file");
    assert!(ts_file.content.contains("export function double(n: number): number"), "got:\n{}", ts_file.content);
    assert!(ts_file.content.contains("return (n * 2);"), "got:\n{}", ts_file.content);
    assert!(ts_file.content.contains("clarityContainsList([\"synced\", \"needsReview\"], status)"), "got:\n{}", ts_file.content);
    assert!(ts_file.content.contains("!(clarityContainsList(blocked, status))"), "got:\n{}", ts_file.content);

    let go = codegen::generate_for_target(&checked, Target::Go);
    let go_file = go
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("v3compact.go"))
        .expect("go file");
    assert!(go_file.content.contains("func Double(n int64) int64"), "got:\n{}", go_file.content);
    assert!(go_file.content.contains("func PickDelay(urgent bool) int64"), "got:\n{}", go_file.content);

    let rs = codegen::generate_for_target(&checked, Target::Rust);
    let rs_file = rs
        .files
        .iter()
        .find(|f| f.content.contains("pub fn double"))
        .expect("rs file");
    assert!(rs_file.content.contains("pub enum SyncStatus"), "got:\n{}", rs_file.content);
    assert!(rs_file.content.contains("pub fn pick_delay(urgent: bool) -> i64"), "got:\n{}", rs_file.content);
}
