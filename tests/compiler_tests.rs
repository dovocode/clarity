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
fn parses_and_checks_english_neverthrow_railway() {
    let src = r#"
module railway

define choice AppError {
    bad_number(raw: Text)
    too_small(value: Whole)
}

define function ensure_positive(n: Whole) returning Whole or fails with AppError {
    if n is at most 0 {
        return error(AppError.too_small(n))
    }
    return ok(n)
}

define function format_err(e: AppError) returning Text {
    match e {
        when bad_number(raw) { return "bad:{raw}" }
        when too_small(v) { return "small:{v}" }
    }
}

define function run_pipeline(raw: Text) returning Text {
    return parse_whole(raw)
        on error transform (msg) => AppError.bad_number(msg)
        then try ensure_positive
        then transform (n) => "value={n * 2}"
        on error transform format_err
        on error recover (msg) => ok("recovered:{msg}")
        or default "fallback"
}
"#;

    let (_, checked) =
        compile_source("railway", src, &Target::all()).expect("valid railway compiles");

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
define function demo() returning Whole {
    let total = 10
    set total to 20
    return total
}
"#;
    assert_err_code(src, &Target::all(), "E305");
}

#[test]
fn rejects_immutable_list_append() {
    let src = r#"
define function demo() {
    let items = [1, 2]
    append 3 to items
}
"#;
    assert_err_code(src, &Target::all(), "E305");
}

#[test]
fn rejects_non_exhaustive_choice_match() {
    let src = r#"
define choice Status {
    pending
    paid
    failed(reason: Text)
}

define function label(s: Status) returning Text {
    match s {
        when pending { return "pending" }
        when paid { return "paid" }
    }
}
"#;
    assert_err_code(src, &Target::all(), "E310");
}

#[test]
fn rejects_non_exhaustive_result_match() {
    let src = r#"
define function f(r: Result of Whole or Text) returning Whole {
    match r {
        when ok(v) { return v }
    }
}
"#;
    assert_err_code(src, &Target::all(), "E310");
}

#[test]
fn rejects_missing_return_path() {
    let src = r#"
define function classify(n: Whole) returning Text {
    if n is greater than 0 {
        return "positive"
    }
}
"#;
    assert_err_code(src, &Target::all(), "E312");
}

#[test]
fn rejects_or_fail_outside_result_function() {
    let src = r#"
define function bad(raw: Text) returning Whole {
    let n = parse_whole(raw) or fail
    return n
}
"#;
    assert_err_code(src, &Target::all(), "E313");
}

#[test]
fn rejects_invalid_map_key_type() {
    let src = r#"
define function bad() {
    let m: Map from Decimal to Text = {}
}
"#;
    assert_err_code(src, &Target::all(), "E302");
}

#[test]
fn rejects_conflicting_cross_target_signatures() {
    let src = r#"
use typescript package "slugify" version "^1.6.6" {
    default function slug(input: Text) returning Text
}

use rust crate "slug" version "0.1" {
    function slug(input: Text) returning Whole as "slug::slugify"
}
"#;
    assert_err_code(src, &Target::all(), "E402");
}

#[test]
fn rejects_unbound_target_package_call() {
    let src = r#"
use go package "strings" {
    function to_upper(s: Text) returning Text as "ToUpper"
}

define function loud(s: Text) returning Text {
    return to_upper(s)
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
        "module a\nimport from \"./b\" { fb }\npublic define function fa() returning Whole { return fb() }\n",
    )
    .unwrap();
    fs::write(
        dir.join("b.clarity"),
        "module b\nimport from \"./a\" { fa }\npublic define function fb() returning Whole { return fa() }\n",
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
        "module secret\ndefine function hidden() returning Whole { return 1 }\n",
    )
    .unwrap();
    fs::write(
        dir.join("main.clarity"),
        "module main\nimport from \"./secret\" { hidden }\ndefine function main() { print(to_text(hidden())) }\n",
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
define function bad() returning Whole {
    let mutable count = 0
    let res = parse_whole("10") then transform (n) => {
        set count to count + 1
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
define function bad() {
    let mutable items = [1, 2, 3]
    for each x in items {
        append x to items
    }
}
"#;
    assert_err_code(src, &Target::all(), "E318");
}

#[test]
fn borrow_proof_tracks_affine_external_handles_and_allows_repeated_borrows() {
    let valid_multi_borrow = r#"
use rust crate "url" version "2.5" {
    type RustUrl as "url::Url"
    function parse_u(borrowed raw: Text) returning RustUrl or fails with Text as "url::Url::parse"
    method host_of(borrowed self: RustUrl) returning Optional Text as "host_str"
    method path_of(borrowed self: RustUrl) returning Text as "path"
    method consume_u(self: RustUrl) returning Text as "into"
}

define function inspect(raw: Text) returning Text or fails with Text {
    let u = parse_u(raw) or fail
    let h = host_of(u) or default ""
    let p = path_of(u)
    let full = consume_u(u)
    return ok("{h}{p}={full}")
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
use rust crate "url" version "2.5" {
    type RustUrl as "url::Url"
    function parse_u(borrowed raw: Text) returning RustUrl or fails with Text as "url::Url::parse"
    method host_of(borrowed self: RustUrl) returning Optional Text as "host_str"
    method consume_u(self: RustUrl) returning Text as "into"
}

define function bad(raw: Text) returning Text or fails with Text {
    let u = parse_u(raw) or fail
    let first = consume_u(u)
    let second = host_of(u) or default ""
    return ok("{first}:{second}")
}
"#;
    assert_err_code(invalid_use_after_move, &[Target::Rust], "E317");
}

#[test]
fn rejects_await_outside_async_function() {
    let src = r#"
use typescript package "@nestjs/core" version "^11.0.0" { NestFactory }

define function bad() {
    let _app = await NestFactory.create({})
}
"#;
    assert_err_code(src, &[Target::TypeScript], "E319");
}

#[test]
fn inferred_host_imports_still_enforce_target_safety() {
    let src = r#"
use typescript package "hono" version "^4.7.0" { Hono }

define function make() {
    let app = new Hono()
    return app
}
"#;
    assert!(compile_source("hono_ok", src, &[Target::TypeScript]).is_ok());
    assert_err_code(src, &[Target::Rust], "E401");
    assert_err_code(src, &[Target::Go], "E401");
}

#[test]
fn parses_and_emits_plain_english_decorators_and_side_effect_imports() {
    let src = r#"
module server

use typescript "reflect-metadata"
use typescript "zone.js" for side effects
use typescript "express" { type Response }
use typescript "@nestjs/common" {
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

mark as Injectable()
public define class OrdersService {
    public define method ping() returning Text {
        return "ok"
    }
}

mark as Controller("")
public define class OrdersController {
    inject orders_service: OrdersService using Inject(OrdersService)

    apply UseGuards("auth")
    handle Get("orders/:id")
    public define method get_order(
        raw_id: Text from Param("id") using ParseIntPipe(),
        res: Response from Res(),
    ) {
        res.status(200).send(orders_service.ping())
    }
}

mark as Module({
    controllers: [OrdersController],
    providers: [OrdersService],
})
public define class AppModule {}
"#;

    let (_, checked) =
        compile_source("server", src, &[Target::TypeScript]).expect("plain-English decorators compile");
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
            .contains("@Inject(OrdersService) private readonly orders_service: OrdersService")
    );
    assert!(server_ts.content.contains("@UseGuards(\"auth\")"));
    assert!(server_ts.content.contains("@Get(\"orders/:id\")"));
    assert!(
        server_ts
            .content
            .contains("@Param(\"id\") @ParseIntPipe() raw_id: string")
    );
    assert!(server_ts.content.contains("@Res() res: Response"));
    assert!(
        server_ts
            .content
            .contains("@Module(({ controllers: [OrdersController], providers: [OrdersService] }))")
    );
}

#[test]
fn rejects_decorators_on_top_level_functions() {
    let src = r#"
use typescript "@nestjs/common" { Injectable }

mark as Injectable()
define function not_a_class() returning Whole {
    return 1
}
"#;
    assert_err_code(src, &[Target::TypeScript], "E114");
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

[dependencies.typescript]
"@nestjs/common" = "^11.0.0"
express = "^5.1.0"

[dev-dependencies.typescript]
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
        r#"module main

define function main() {
    print("ok")
}
"#,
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

    // clarity.toml overrides one dependency per target while keeping the rest from native files.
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
        "module main\ndefine function main() { print(\"ok\") }\n",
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
fn parses_call_on_syntax_with_named_args_this_await_and_railway() {
    let src = r#"
module orders

use typescript "@nestjs/common" { Injectable, Inject }

mark as Injectable()
public define class OrdersService {
    public define method getOrderSummary(id: Text) returning Text or fails with Text {
        return ok("order:{id}")
    }

    public async define method fetchNote(id: Text) returning Text {
        return "note:{id}"
    }
}

public define class OrdersController {
    inject ordersService: OrdersService using Inject(OrdersService)

    public async define method handleOrder(orderId: Text) returning Text {
        let call = 42
        let first = call getOrderSummary(id: orderId) on ordersService
            then transform (s) => "{s}#{call}"
            or default "fallback"
        let second = call getOrderSummary(id: orderId) on this.ordersService
            or default "missing"
        let note = await call fetchNote(id: orderId) on ordersService
        return "{first}|{second}|{note}"
    }
}
"#;

    let (_, checked) =
        compile_source("orders", src, &[Target::TypeScript]).expect("call-on compiles");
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
fn reorders_named_arguments_across_all_three_targets() {
    let src = r#"
module named_args

define choice PairError {
    mismatch(expected: Text, actual: Whole)
}

define function formatEntry(label: Text, count: Whole) returning Text {
    return "{label}={count}"
}

define function demo() returning Text {
    let a = formatEntry(count: 7, label: "items")
    let div = safe_divide(denominator: 3, numerator: 90) or default 0
    let err = PairError.mismatch(actual: div, expected: a)
    match err {
        when mismatch(expected, actual) {
            return "{expected}:{actual}"
        }
    }
}
"#;

    let (_, checked) =
        compile_source("named_args", src, &Target::all()).expect("named args compile");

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
    assert!(rs_src.content.contains("formatEntry(\"items\".to_string(), 7_i64)"));
    assert!(rs_src.content.contains("crate::clarity_runtime::safe_divide(90_i64, 3_i64)"));
}

#[test]
fn rejects_invalid_named_arguments_with_e307() {
    // Unknown argument name
    assert_err_code(
        r#"
define function add(left: Whole, right: Whole) returning Whole { return left + right }
define function bad() returning Whole { return add(wrong: 1, right: 2) }
"#,
        &Target::all(),
        "E307",
    );

    // Duplicate argument name
    assert_err_code(
        r#"
define function add(left: Whole, right: Whole) returning Whole { return left + right }
define function bad() returning Whole { return add(left: 1, left: 2) }
"#,
        &Target::all(),
        "E307",
    );

    // Missing required argument
    assert_err_code(
        r#"
define function add(left: Whole, right: Whole) returning Whole { return left + right }
define function bad() returning Whole { return add(left: 1) }
"#,
        &Target::all(),
        "E307",
    );

    // Positional argument after named argument
    assert_err_code(
        r#"
define function add(left: Whole, right: Whole) returning Whole { return left + right }
define function bad() returning Whole { return add(left: 1, 2) }
"#,
        &Target::all(),
        "E307",
    );

    // Named argument on inferred host call
    assert_err_code(
        r#"
use typescript "express" default as express
define function bad() {
    let app = express()
    app.listen(port: 3000)
}
"#,
        &[Target::TypeScript],
        "E307",
    );
}

#[test]
fn parses_single_line_match_arms_and_fluent_call_chains() {
    let src = r#"
module http_chain

use typescript "express" { type Response }

define function reply(result: Result of Text or Text, response: Response) {
    match result {
        when ok(body) => call status(200) on response then send(body)
        when error(reason) => call status(400) on response then send(reason)
    }
}
"#;

    let (_, checked) =
        compile_source("http_chain", src, &[Target::TypeScript]).expect("fluent chain compiles");
    let ts = codegen::generate_for_target(&checked, Target::TypeScript);
    let ts_src = ts
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("src/http_chain.ts"))
        .expect("ts file");
    assert!(ts_src.content.contains("response.status(200).send(body);"));
    assert!(ts_src.content.contains("response.status(400).send(reason);"));
}

#[test]
fn parses_and_emits_async_generators_and_class_generator_methods() {
    let src = r#"
module streams

public async define generator emitTwo(prefix: Text) emitting Text {
    yield "{prefix}:1"
    yield "{prefix}:2"
}

public async define generator emitForwarded(stream: Stream of Text) emitting Text {
    yield all stream
}

public async define function collectCount(stream: Stream of Text) returning Whole {
    let mutable count = 0
    for each await _item in stream {
        set count to count + 1
    }
    return count
}
"#;

    let (_, checked) =
        compile_source("streams", src, &Target::all()).expect("async generators compile on all targets");

    let ts = codegen::generate_for_target(&checked, Target::TypeScript);
    let ts_src = ts
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("src/streams.ts"))
        .expect("ts file");
    assert!(ts_src.content.contains("export async function* emitTwo(prefix: string): AsyncGenerator<string, void, void>"));
    assert!(ts_src.content.contains("stream: AsyncIterable<string>"));
    assert!(ts_src.content.contains("yield* stream;"));
    assert!(ts_src.content.contains("for await (const _item of stream)"));

    let go = codegen::generate_for_target(&checked, Target::Go);
    let go_src = go
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("streams.go"))
        .expect("go file");
    assert!(go_src.content.contains("clarityrt.Stream[string]"));
    assert!(go_src.content.contains("return func(__yield func(string) bool)"));
    assert!(go_src.content.contains("for _item := range stream"));

    let rs = codegen::generate_for_target(&checked, Target::Rust);
    let rs_src = rs
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("src/lib.rs"))
        .expect("rust lib.rs");
    assert!(rs_src.content.contains("crate::clarity_runtime::Stream<String>"));
    assert!(rs_src.content.contains("crate::clarity_runtime::Stream::spawn(move |__tx|"));
    assert!(rs_src.content.contains("for _item in stream"));

    // Class async generator method on TypeScript
    let cls_src = r#"
module cls_stream

public define class EventFeed {
    public async define generator method events(topic: Text) emitting Text {
        yield "{topic}:ready"
    }
}
"#;
    let (_, cls_checked) =
        compile_source("cls_stream", cls_src, &[Target::TypeScript]).expect("class generator compiles");
    let cls_ts = codegen::generate_for_target(&cls_checked, Target::TypeScript);
    let cls_file = cls_ts
        .files
        .iter()
        .find(|f| f.relative_path == Path::new("src/cls_stream.ts"))
        .expect("cls ts file");
    assert!(cls_file.content.contains("async *events(topic: string): AsyncGenerator<string, void, void>"));
}

#[test]
fn enforces_async_generator_static_safety_rules() {
    // E320: yield outside generator
    assert_err_code(
        r#"
async define function bad() {
    yield 1
}
"#,
        &Target::all(),
        "E320",
    );

    // E320: yield inside lambda nested inside generator
    assert_err_code(
        r#"
async define generator bad() emitting Whole {
    let _r = parse_whole("1") then transform (n) => {
        yield n
        return n
    }
}
"#,
        &Target::all(),
        "E320",
    );

    // E321: return value inside generator
    assert_err_code(
        r#"
async define generator bad() emitting Whole {
    return 42
}
"#,
        &Target::all(),
        "E321",
    );

    // E319: for each await outside async
    assert_err_code(
        r#"
async define generator nums() emitting Whole { yield 1 }
define function bad() {
    for each await n in nums() {
        print(to_text(n))
    }
}
"#,
        &Target::all(),
        "E319",
    );

    // E303: synchronous for each on Stream
    assert_err_code(
        r#"
async define generator nums() emitting Whole { yield 1 }
async define function bad() {
    for each n in nums() {
        print(to_text(n))
    }
}
"#,
        &Target::all(),
        "E303",
    );

    // E317: affine double consumption of a Stream variable
    assert_err_code(
        r#"
async define generator nums() emitting Whole { yield 1 }
async define function bad() {
    let s = nums()
    for each await a in s { print(to_text(a)) }
    for each await b in s { print(to_text(b)) }
}
"#,
        &Target::all(),
        "E317",
    );
}


