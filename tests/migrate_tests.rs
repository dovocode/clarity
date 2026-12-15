use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

use clarity::ast::Target;
use clarity::cli::run_args;
use clarity::diagnostics::render_diagnostics;
use clarity::migrate::naming::{
    to_clarity_type_name, to_clarity_value_name, to_clarity_variant_name,
};
use clarity::migrate::{MigrateOptions, SourceLanguage, detect_language, migrate_path, migrate_source};

static TEST_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn temp_dir(prefix: &str) -> PathBuf {
    let id = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "clarity-migrate-test-{}-{}-{}",
        prefix,
        std::process::id(),
        id
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn naming_converts_casing_and_avoids_clarity_keywords() {
    assert_eq!(to_clarity_type_name("LineItem"), "LineItem");
    assert_eq!(to_clarity_type_name("HTTPServer"), "HttpServer");
    assert_eq!(to_clarity_type_name("order_error"), "OrderError");

    assert_eq!(to_clarity_value_name("totalCents"), "totalCents");
    assert_eq!(to_clarity_value_name("lookup_order_text"), "lookupOrderText");
    assert_eq!(to_clarity_value_name("main"), "main");

    // Multi-word camelCase never collides with keywords; single-word reserved names get a `Val` suffix.
    assert_eq!(to_clarity_value_name("isValid"), "isValid");
    assert_eq!(to_clarity_value_name("setName"), "setName");
    assert_eq!(to_clarity_value_name("type"), "typeVal");
    assert_eq!(to_clarity_value_name("set"), "setVal");

    assert_eq!(to_clarity_variant_name("None"), "none");
    assert_eq!(to_clarity_variant_name("InvalidDiscount"), "invalidDiscount");
}

#[test]
fn migrates_multi_file_typescript_project_and_compiles_with_clarity() {
    let src_dir = temp_dir("ts-src");
    let out_dir = temp_dir("ts-out");

    fs::write(
        src_dir.join("package.json"),
        r#"{
  "name": "billing-service",
  "version": "1.2.3",
  "dependencies": {
    "slugify": "^1.6.6"
  }
}"#,
    )
    .unwrap();
    fs::create_dir_all(src_dir.join("src")).unwrap();

    fs::write(
        src_dir.join("src/pricing.ts"),
        r#"
export interface LineItem {
    title: string;
    cents: number;
    quantity: number;
}

export type Discount =
    | { kind: "none" }
    | { kind: "percentage"; percent: number }
    | { kind: "fixed"; cents: number };

export function calculateSubtotal(items: LineItem[]): number {
    let total = 0;
    for (const item of items) {
        total += item.cents * item.quantity;
    }
    return total;
}

export function applyTax(amount: number): number {
    const tax = (amount * 10) / 100;
    return amount + tax;
}
"#,
    )
    .unwrap();

    fs::write(
        src_dir.join("src/main.ts"),
        r#"
import { LineItem, calculateSubtotal, applyTax } from "./pricing.js";

function main(): void {
    const first: LineItem = { title: "Coffee Beans", cents: 1800, quantity: 2 };
    const second: LineItem = { title: "Paper Filters", cents: 600, quantity: 1 };
    const items: LineItem[] = [first, second];
    const subtotal = calculateSubtotal(items);
    const total = applyTax(subtotal);
    const tier = total >= 3000 ? "priority" : "standard";
    console.log(`Total: ${total} cents (${tier})`);
}
"#,
    )
    .unwrap();

    // Skipped files (tests, .d.ts)
    fs::write(src_dir.join("src/pricing.test.ts"), "export {};").unwrap();
    fs::write(src_dir.join("src/types.d.ts"), "declare module 'foo';").unwrap();

    assert_eq!(detect_language(&src_dir).unwrap(), SourceLanguage::TypeScript);

    let result = migrate_path(&src_dir, &MigrateOptions::default()).unwrap();
    assert_eq!(result.language, SourceLanguage::TypeScript);
    assert_eq!(result.project_name, "billing-service");
    assert_eq!(result.version, "1.2.3");
    assert_eq!(result.files.len(), 2);
    assert_eq!(result.skipped_files.len(), 2);
    assert!(result.manifest.contains("slugify = \"^1.6.6\""));

    result.write_to_dir(&out_dir, true).unwrap();
    assert!(out_dir.join("clarity.toml").exists());
    assert!(out_dir.join("MIGRATION_REPORT.md").exists());

    // Real proof bar: compile the migrated Clarity project with Clarity's own compiler!
    let compile_res = clarity::compile_path(&out_dir, &Target::all());
    if let Err((sources, diags)) = compile_res {
        let pricing = fs::read_to_string(out_dir.join("src/pricing.clarity")).unwrap_or_default();
        let main = fs::read_to_string(out_dir.join("src/main.clarity")).unwrap_or_default();
        panic!(
            "Migrated TS project failed Clarity compile:\n{}\n--- pricing.clarity ---\n{}\n--- main.clarity ---\n{}",
            render_diagnostics(&diags, &sources),
            pricing,
            main
        );
    }
}

#[test]
fn migrates_go_project_with_errors_and_compiles_with_clarity() {
    let src_dir = temp_dir("go-src");
    let out_dir = temp_dir("go-out");

    fs::write(
        src_dir.join("go.mod"),
        "module github.com/acme/order-svc\n\ngo 1.24\n\nrequire (\n\tgithub.com/go-chi/chi/v5 v5.2.1\n)\n",
    )
    .unwrap();

    fs::write(
        src_dir.join("main.go"),
        r#"package main

import (
	"errors"
	"fmt"
)

type LineItem struct {
	Title    string `json:"title"`
	Cents    int64  `json:"cents"`
	Quantity int64  `json:"quantity"`
}

func CalculateSubtotal(items []LineItem) (int64, error) {
	if len(items) == 0 {
		return 0, errors.New("order has no items")
	}
	var total int64 = 0
	for _, item := range items {
		total += item.Cents * item.Quantity
	}
	return total, nil
}

func ApplyTax(items []LineItem) (int64, error) {
	subtotal, err := CalculateSubtotal(items)
	if err != nil {
		return 0, err
	}
	tax := (subtotal * 10) / 100
	return subtotal + tax, nil
}

func main() {
	items := []LineItem{
		LineItem{Title: "Coffee", Cents: 1800, Quantity: 2},
	}
	total, err := ApplyTax(items)
	if err != nil {
		fmt.Println(err)
		return
	}
	fmt.Println(total)
}
"#,
    )
    .unwrap();

    fs::write(src_dir.join("main_test.go"), "package main\n").unwrap();

    assert_eq!(detect_language(&src_dir).unwrap(), SourceLanguage::Go);

    let result = migrate_path(&src_dir, &MigrateOptions::default()).unwrap();
    assert_eq!(result.language, SourceLanguage::Go);
    assert_eq!(result.project_name, "order-svc");
    assert!(
        result
            .manifest
            .contains("\"github.com/go-chi/chi/v5\" = \"v5.2.1\"")
    );
    assert_eq!(result.skipped_files.len(), 1);

    let main_clarity = &result.files[0].content;
    assert!(main_clarity.contains("public record LineItem"), "got:\n{}", main_clarity);
    assert!(main_clarity.contains("returns Integer or error Text"), "got:\n{}", main_clarity);
    assert!(main_clarity.contains("subtotal = calculateSubtotal(items) or fail"), "got:\n{}", main_clarity);
    assert!(main_clarity.contains("fail with \"order has no items\""), "got:\n{}", main_clarity);
    assert!(main_clarity.contains("return total"), "got:\n{}", main_clarity);

    result.write_to_dir(&out_dir, true).unwrap();

    let compile_res = clarity::compile_path(&out_dir, &Target::all());
    if let Err((sources, diags)) = compile_res {
        panic!(
            "Migrated Go project failed Clarity compile:\n{}\n--- main.clarity ---\n{}",
            render_diagnostics(&diags, &sources),
            main_clarity
        );
    }
}

#[test]
fn migrates_rust_project_with_enums_match_and_result_and_compiles_with_clarity() {
    let src_dir = temp_dir("rs-src");
    let out_dir = temp_dir("rs-out");

    fs::write(
        src_dir.join("Cargo.toml"),
        r#"[package]
name = "pricing_engine"
version = "0.4.0"
edition = "2024"

[dependencies]
slug = "0.1"
"#,
    )
    .unwrap();
    fs::create_dir_all(src_dir.join("src")).unwrap();

    fs::write(
        src_dir.join("src/pricing.rs"),
        r#"
#[derive(Debug, Clone)]
pub struct LineItem {
    pub title: String,
    pub cents: i64,
    pub quantity: i64,
}

#[derive(Debug, Clone)]
pub enum Discount {
    None,
    Percentage(i64),
    Fixed { cents: i64 },
}

pub fn calculate_subtotal(items: Vec<LineItem>) -> Result<i64, String> {
    if items.is_empty() {
        return Err("empty order".to_string());
    }
    let mut total: i64 = 0;
    for item in items {
        total += item.cents * item.quantity;
    }
    Ok(total)
}

pub fn apply_discount(discount: Discount, amount: i64) -> Result<i64, String> {
    match discount {
        Discount::None => Ok(amount),
        Discount::Percentage(p) if p < 0 || p > 100 => Err("invalid percent".to_string()),
        Discount::Percentage(p) => {
            let saved = (amount * p) / 100;
            Ok(amount - saved)
        }
        Discount::Fixed { cents } => Ok(amount - cents),
    }
}
"#,
    )
    .unwrap();

    fs::write(
        src_dir.join("src/main.rs"),
        r#"mod pricing;

use crate::pricing::{LineItem, Discount, calculate_subtotal, apply_discount};

fn quote(items: Vec<LineItem>, discount: Discount) -> Result<i64, String> {
    let subtotal = calculate_subtotal(items)?;
    let discounted = apply_discount(discount, subtotal)?;
    Ok(discounted)
}

fn main() {
    let items = vec![
        LineItem { title: "Coffee".to_string(), cents: 1800, quantity: 2 },
    ];
    match quote(items, Discount::Percentage(10)) {
        Ok(total) => println!("Quoted total: {}", total),
        Err(reason) => println!("Error: {}", reason),
    }
}
"#,
    )
    .unwrap();

    assert_eq!(detect_language(&src_dir).unwrap(), SourceLanguage::Rust);

    let result = migrate_path(&src_dir, &MigrateOptions::default()).unwrap();
    assert_eq!(result.language, SourceLanguage::Rust);
    assert_eq!(result.project_name, "pricing-engine");
    assert_eq!(result.version, "0.4.0");
    assert!(result.manifest.contains("slug = \"0.1\""));

    result.write_to_dir(&out_dir, true).unwrap();

    let compile_res = clarity::compile_path(&out_dir, &Target::all());
    if let Err((sources, diags)) = compile_res {
        let pricing = fs::read_to_string(out_dir.join("src/pricing.clarity")).unwrap_or_default();
        let main = fs::read_to_string(out_dir.join("src/main.clarity")).unwrap_or_default();
        panic!(
            "Migrated Rust project failed Clarity compile:\n{}\n--- pricing.clarity ---\n{}\n--- main.clarity ---\n{}",
            render_diagnostics(&diags, &sources),
            pricing,
            main
        );
    }
}

#[test]
fn cli_migrate_supports_dry_run_report_and_verify() {
    let src_dir = temp_dir("cli-src");
    let out_dir = temp_dir("cli-out");

    fs::write(
        src_dir.join("calc.ts"),
        r#"
export function doubleValue(n: number): number {
    return n * 2;
}
"#,
    )
    .unwrap();

    // 1. Dry run does not write output directory
    let dry_args = vec![
        "migrate".to_string(),
        src_dir.join("calc.ts").to_string_lossy().to_string(),
        "--out".to_string(),
        out_dir.to_string_lossy().to_string(),
        "--dry-run".to_string(),
    ];
    run_args(&dry_args).expect("dry-run succeeds");
    assert!(!out_dir.join("clarity.toml").exists());

    // 2. Full run with --report --verify writes files and passes Clarity verification
    let run_args_vec = vec![
        "migrate".to_string(),
        src_dir.join("calc.ts").to_string_lossy().to_string(),
        "--out".to_string(),
        out_dir.to_string_lossy().to_string(),
        "--report".to_string(),
        "--verify".to_string(),
    ];
    run_args(&run_args_vec).expect("migrate --report --verify succeeds");
    assert!(out_dir.join("clarity.toml").exists());
    assert!(out_dir.join("src/calc.clarity").exists());
    assert!(out_dir.join("MIGRATION_REPORT.md").exists());
}

#[test]
fn records_warnings_for_throws_and_todos_for_unsupported_constructs() {
    let ts_res = migrate_source(
        SourceLanguage::TypeScript,
        r#"
export function risky(x: number): number {
    if (x < 0) {
        throw new Error("negative");
    }
    return x;
}

namespace Legacy {
    export const x = 1;
}
"#,
    );
    assert!(!ts_res.warnings.is_empty());
    assert!(ts_res.clarity_code.contains("throw \"negative\""), "got:\n{}", ts_res.clarity_code);
    assert!(ts_res.clarity_code.contains("TODO(clarity-migrate)"), "got:\n{}", ts_res.clarity_code);
}

#[test]
fn handles_rust_edge_cases_self_tuples_if_let_raw_strings_and_consts() {
    let rs = migrate_source(
        SourceLanguage::Rust,
        r###"
pub const MAX_ITEMS: i64 = 100;

pub enum Mode {
    Fast,
    Safe,
}

impl Mode {
    pub fn parse(raw: &str) -> Option<Self> {
        if raw == "fast" {
            Some(Self::Fast)
        } else {
            None
        }
    }
}

pub fn summarize(opt: Option<i64>, pairs: Vec<(usize, String)>) -> String {
    let raw_tpl = r#"hello // not a comment {braces}"#;
    let count = opt.unwrap_or_else(|| 0);
    if let Some(v) = opt {
        return format!("{}: {} ({})", raw_tpl, v, pairs.len());
    } else {
        return format!("empty: {}", count);
    }
}
"###,
    );

    let code = &rs.clarity_code;
    assert!(code.contains("public constant maxItems: Integer = 100"), "got:\n{}", code);
    assert!(code.contains("returns optional Mode"), "got:\n{}", code);
    assert!(code.contains("some(Mode.fast)"), "got:\n{}", code);
    assert!(code.contains("pairs: List of (Integer, Text)"), "got:\n{}", code);
    assert!(code.contains("\"hello // not a comment {{braces}}\""), "got:\n{}", code);
    assert!(code.contains("count = opt or default 0"), "got:\n{}", code);
    assert!(code.contains("match opt {"), "got:\n{}", code);
    assert!(code.contains("when some(v) {\n            return "), "got:\n{}", code);
    assert!(code.contains("when none {\n            return "), "got:\n{}", code);
}

#[test]
fn handles_typescript_edge_cases_optional_chaining_maps_try_catch_and_forward_calls() {
    let ts = migrate_source(
        SourceLanguage::TypeScript,
        r#"
export function runCheck(items: string[], other: string[], user: any): boolean {
    const cache = new Map<string, number>();
    cache.set("a", 1);
    const hit = cache.get("a");
    const hasA = cache.has("a");
    cache.delete("a");
    const name = user?.profile?.name ?? "anon";
    try {
        if (items.length > 0 && other.length < 5 && items.includes(name)) {
            return helperCheck(hasA);
        }
    } catch (err) {
        console.log(err);
    }
    return false;
}

function helperCheck(flag: boolean): boolean {
    return flag;
}
"#,
    );

    let code = &ts.clarity_code;
    assert!(code.contains("variable cache = {}"), "got:\n{}", code);
    assert!(code.contains("set cache[\"a\"] to 1"), "got:\n{}", code);
    assert!(code.contains("hit = value for (\"a\") in (cache)"), "got:\n{}", code);
    assert!(code.contains("hasA = cache contains \"a\""), "got:\n{}", code);
    assert!(code.contains("remove \"a\" from cache"), "got:\n{}", code);
    assert!(code.contains("user?.profile?.name or default \"anon\""), "got:\n{}", code);
    assert!(!code.contains("or fail .profile"), "optional chaining should not become 'or fail':\n{}", code);
    assert!(code.contains("items is not empty and other.length is below 5"), "got:\n{}", code);
    assert!(code.contains("return helperCheck(hasA)"), "got:\n{}", code);
    assert!(code.contains("catch (err) {\n        print(err)\n    }"), "got:\n{}", code);
}

#[test]
fn handles_go_edge_cases_if_init_defer_go_make_and_sprintf() {
    let go = migrate_source(
        SourceLanguage::Go,
        r#"package worker

import (
	"fmt"
)

func ProcessOrder(id int64, name string) (string, error) {
	defer ReleaseLock(id)
	go TrackMetrics(id)
	items := make([]string, 0)
	counts := make(map[string]int64)
	if err := ValidateID(id); err != nil {
		return "", fmt.Errorf("invalid order %d: %s", id, name)
	}
	label := fmt.Sprintf("order#%d:%s", id, name)
	return label, nil
}
"#,
    );

    let code = &go.clarity_code;
    assert!(code.contains("// on exit: ReleaseLock(id)"), "got:\n{}", code);
    assert!(code.contains("// in background: TrackMetrics(id)"), "got:\n{}", code);
    assert!(code.contains("items = []"), "got:\n{}", code);
    assert!(code.contains("counts = {}"), "got:\n{}", code);
    assert!(code.contains("err = ValidateID(id)"), "got:\n{}", code);
    assert!(code.contains("if err is not none {\n        fail with \"invalid order {id}: {name}\"\n    }"), "got:\n{}", code);
    assert!(code.contains("label = \"order#{id}:{name}\""), "got:\n{}", code);
}

#[test]
fn handles_advanced_rust_edge_cases_let_else_while_let_traits_closures_and_patterns() {
    let rs = migrate_source(
        SourceLanguage::Rust,
        r###"
pub struct UserId(pub String);
pub struct Marker;

pub trait Repository {
    async fn find(&self, id: &str) -> Option<String>;
}

impl Repository for Marker {
    async fn find(&self, id: &str) -> Option<String> {
        let mut cache = HashMap::new();
        cache.insert(id.to_string(), "ok".to_string());
        cache.get(id).cloned()
    }
}

pub fn process_batch(
    input: Option<i64>,
    pair: (i64, String),
    items: Vec<(String, i64)>,
) -> Result<i64, String> {
    let Some(val) = input else {
        return Err(format!("missing input for {}", pair.1));
    };
    let (count, label) = pair;
    let mut acc = Vec::new();
    let double = |n: i64| n * 2;
    for (k, v) in items {
        if v >= 10 || matches!(k.as_str(), "vip" | "admin") {
            acc.push(double(v));
        }
    }
    let mut iter = acc.into_iter();
    let mut sum = val + count;
    let bonus = if sum > 5 { 10 } else { 0 };
    sum += bonus;
    while let Some(x) = iter.next() {
        sum += x;
    }
    match (sum, label.as_str()) {
        (0..=10, _) => Ok(sum),
        (n, "vip") => Ok(n * 2),
        _ => Ok(sum),
    }
}
"###,
    );

    let code = &rs.clarity_code;
    assert!(code.contains("bonus = if sum is above 5 then 10 otherwise 0"), "if-else expr must be plain-English 1-line and not let-else:\n{}", code);
    assert!(code.contains("public record UserId {\n    value: Text\n}"), "got:\n{}", code);
    assert!(code.contains("public record Marker {}"), "got:\n{}", code);
    assert!(code.contains("// public interface Repository"), "got:\n{}", code);
    assert!(code.contains("// implement Repository for Marker"), "got:\n{}", code);
    assert!(code.contains("variable cache = {}"), "got:\n{}", code);
    assert!(code.contains("set cache[id] to \"ok\""), "got:\n{}", code);
    assert!(code.contains("val = match input {"), "got:\n{}", code);
    assert!(code.contains("when some(val) { val }"), "got:\n{}", code);
    assert!(code.contains("fail with \"missing input for {pair.1}\""), "got:\n{}", code);
    assert!(code.contains("(count, label) = pair"), "got:\n{}", code);
    assert!(code.contains("variable acc = []"), "got:\n{}", code);
    assert!(code.contains("double = with (n: Integer) returns n * 2"), "got:\n{}", code);
    assert!(code.contains("for each k, v in items"), "got:\n{}", code);
    assert!(code.contains("match k { when \"vip\" or \"admin\" { true } otherwise { false } }"), "got:\n{}", code);
    assert!(code.contains("while true {\n        match iter.next() {"), "got:\n{}", code);
    assert!(code.contains("when (0..=10, _) {\n            return sum\n        }"), "got:\n{}", code);
    assert!(!code.contains("variant("), "tuple pattern should not become variant():\n{}", code);
}

#[test]
fn handles_advanced_typescript_edge_cases_arrows_destructuring_switch_and_types() {
    let ts = migrate_source(
        SourceLanguage::TypeScript,
        r#"
export const MAX_RETRIES: number = 3;
export const double = x => x * 2;

export async function processUsers(
    { id, name }: { id: string; name: string },
    scores: [string, number][],
    tags: Set<string>,
): Promise<number[]> {
    const { role = "member" } = { role: "admin" };
    const [first, second] = [1, 2];
    if (scores.length === 0) return [];
    const doubled = scores.map((entry) => entry[1] * 2);
    const all = await Promise.all([fetchOne(id), fetchOne(name)]);
    const keys = Object.keys(all);
    if (typeof role === "string" && tags.has("vip")) {
        switch (role) {
            case "admin":
            case "owner":
                return doubled;
            default:
                break;
        }
    }
    try {
        console.warn(keys);
    } catch (err) {
        console.error(err);
    } finally {
        console.log(first + second);
    }
    return doubled;
}
"#,
    );

    let code = &ts.clarity_code;
    assert!(code.contains("public constant MAX_RETRIES: Integer = 3"), "got:\n{}", code);
    assert!(code.contains("public function double(x: Text)"), "got:\n{}", code);
    assert!(code.contains("scores: List of (Text, Integer)"), "got:\n{}", code);
    assert!(code.contains("tags: Set of Text"), "got:\n{}", code);
    assert!(code.contains("{ role or default \"member\" } ="), "got:\n{}", code);
    assert!(code.contains("[first, second] = [1, 2]"), "got:\n{}", code);
    assert!(code.contains("if scores is empty {\n        return []\n    }"), "got:\n{}", code);
    assert!(code.contains("scores.map with (entry) returns entry[1] * 2"), "got:\n{}", code);
    assert!(!code.contains("= is above"), "arrow function => must not become '= is above':\n{}", code);
    assert!(code.contains("wait for all (["), "got:\n{}", code);
    assert!(code.contains("keys of (all)"), "got:\n{}", code);
    assert!(code.contains("when \"admin\" or \"owner\" {\n                return doubled\n            }"), "got:\n{}", code);
    assert!(code.contains("finally {"), "got:\n{}", code);
}

#[test]
fn handles_advanced_go_edge_cases_iota_interfaces_select_channels_and_switches() {
    let go = migrate_source(
        SourceLanguage::Go,
        r#"package pipeline

import "fmt"

const (
	StatePending State = iota
	StateRunning
	StateDone
)

type JobRunner interface {
	Run(id string) (int64, error)
}

type Worker struct {
	X, Y int64
	BaseModel
}

func Dispatch(ch chan string, done <-chan bool, lookup map[string]int64, anyVal any) (total int64, err error) {
	val, ok := lookup["primary"]
	if !ok {
		ch <- "missing"
	}
	scores := map[string]int64{"a": 1, "b": 2}
	fmt.Printf("val=%d scores=%v", val, scores)

	switch {
	case val > 10:
		total = val
	default:
		total = 0
	}

	switch v := anyVal.(type) {
	case string:
		fmt.Println(v)
	default:
		fmt.Println("other")
	}

	select {
	case msg := <-ch:
		fmt.Println(msg)
	case <-done:
		return 0, nil
	}
	return total, nil
}
"#,
    );

    let code = &go.clarity_code;
    assert!(code.contains("public constant statePending: State = 0"), "got:\n{}", code);
    assert!(code.contains("public constant stateRunning: State = 1"), "got:\n{}", code);
    assert!(code.contains("public constant stateDone: State = 2"), "got:\n{}", code);
    assert!(code.contains("// public interface JobRunner"), "got:\n{}", code);
    assert!(code.contains("x: Integer\n    y: Integer"), "got:\n{}", code);
    assert!(code.contains("// embeds baseModel"), "got:\n{}", code);
    assert!(code.contains("ch: Channel of Text"), "got:\n{}", code);
    assert!(code.contains("done: Channel of Boolean"), "got:\n{}", code);
    assert!(code.contains("anyVal: Any"), "got:\n{}", code);
    assert!(code.contains("returns Integer or error Text"), "got:\n{}", code);
    assert!(code.contains("(val, okVal) = value for (\"primary\") in (lookup)"), "got:\n{}", code);
    assert!(code.contains("send \"missing\" to ch"), "got:\n{}", code);
    assert!(code.contains("scores = { \"a\": 1, \"b\": 2 }"), "got:\n{}", code);
    assert!(code.contains("print(\"val={val} scores={scores}\")"), "got:\n{}", code);
    assert!(code.contains("if val is above 10 {"), "got:\n{}", code);
    assert!(code.contains("match type of (anyVal) {"), "got:\n{}", code);
    assert!(code.contains("when Text as v {\n            print(v)\n        }"), "got:\n{}", code);
    assert!(code.contains("wait for first {"), "got:\n{}", code);
    assert!(code.contains("when msg from ch {\n            print(msg)\n        }"), "got:\n{}", code);
    assert!(code.contains("when receive from done {\n            return 0\n        }"), "got:\n{}", code);
}

#[test]
fn handles_ts_test_suites_generics_chained_consts_and_param_decorators() {
    let ts = migrate_source(
        SourceLanguage::TypeScript,
        r#"
import jobConfig from "./configs/job.config.js";
export type { RequestConfig } from "./retry.js";

export const StatusSchema = z
    .enum(["issued", "due", "paid"])
    .describe("invoice status");

export function toCustomerInvoices<
    T extends { billingState: string; dueAt: string | null }
>(invoices: readonly T[]): (Omit<T, "billingState"> & { status: string })[] {
    return invoices;
}

@Injectable()
export class TokenService {
    constructor(
        @Inject(jobConfig.KEY) private readonly config: ConfigType,
    ) {}
}

describe("TokenService", () => {
    beforeEach(() => {
        resetClock();
    });

    it("reuses cached tokens", async () => {
        const first = await fetchToken();
        expect(first).toBeDefined();
    });
});
"#,
    );

    let code = &ts.clarity_code;
    assert!(code.contains("from \"./configs/job.config\" use { jobConfig }"), "got:\n{}", code);
    assert!(code.contains("public use { RequestConfig } from \"./retry.js\""), "got:\n{}", code);
    assert!(code.contains("public constant statusSchema = z"), "got:\n{}", code);
    assert!(code.contains("public function toCustomerInvoices for any (T (extending { billingState: Text, dueAt: optional Text }))(invoices: List of T) returns List of (Omit of (T, \"billingState\") and { status: Text })"), "got:\n{}", code);
    assert!(code.contains("marked with Injectable()\npublic class TokenService"), "got:\n{}", code);
    assert!(code.contains("needs config: ConfigType using Inject(jobConfig.KEY)"), "got:\n{}", code);
    assert!(code.contains("suite \"TokenService\" {"), "got:\n{}", code);
    assert!(code.contains("before each {"), "got:\n{}", code);
    assert!(code.contains("async test \"reuses cached tokens\" {"), "got:\n{}", code);
    assert!(!code.contains("TODO(clarity-migrate)"), "got:\n{}", code);
}

#[test]
fn supports_tsx_migration_and_preserves_jsx_tags() {
    let dir = temp_dir("tsx_migrate");
    fs::write(dir.join("package.json"), r#"{"name": "portal-ui"}"#).unwrap();
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::write(
        dir.join("src/StatusBadge.tsx"),
        r#"
export type Status = "issued" | "due" | "paid";

export default function StatusBadge({ status, count }: { status: Status; count: number }) {
    const label = count > 0 ? `${status} (${count})` : status;
    return (
        <span className={status === "due" ? "badge-warn" : "badge-ok"}>
            <>
                {label}
            </>
        </span>
    );
}
"#,
    )
    .unwrap();

    let res = migrate_path(
        &dir,
        &MigrateOptions {
            from: None,
            entry: None,
            dry_run: true,
            verify: false,
            write_report: false,
        },
    )
    .expect("tsx migration succeeds");

    assert_eq!(res.files.len(), 1, "expected 1 migrated tsx file, skipped: {:?}", res.skipped_files);
    let clarity = &res.files[0].content;
    assert!(clarity.contains("public choice Status"), "got:\n{}", clarity);
    assert!(clarity.contains("<span className={"), "got:\n{}", clarity);
    assert!(clarity.contains("status is \"due\""), "got:\n{}", clarity);
    assert!(clarity.contains("<>"), "got:\n{}", clarity);
    assert!(clarity.contains("</>"), "got:\n{}", clarity);
    assert!(clarity.contains("</span>"), "got:\n{}", clarity);
    assert!(!clarity.contains("is below span"), "got:\n{}", clarity);
    assert!(clarity.contains("if count is above 0 then"), "got:\n{}", clarity);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn migrates_ts_generics_template_literal_types_and_formats_nested_arrows_neatly() {
    let ts = migrate_source(
        SourceLanguage::TypeScript,
        r#"
export type ApiRoute<V extends string> = `/api/${V}/${number}`;
export interface Page<T> {
    items: T[];
    total: number;
}
export function wrap<T>(item: T): Page<T> {
    return { items: [item], total: 1 };
}
export function fetchToken(): Observable<TokenResponse> {
    return requestToken().pipe(
        tap(token => {
            this.cachedToken = { token, refreshAt: Date.now() + (token.expires_in - 60) * 1000 };
        }),
    );
}
"#,
    );

    let code = &ts.clarity_code;
    assert!(code.contains("public type ApiRoute of (V (extending Text)) = text like \"/api/{V}/{Integer}\""), "got:\n{}", code);
    assert!(code.contains("public record Page of T {"), "got:\n{}", code);
    assert!(code.contains("public function wrap for any T(item: T) returns Page of T {\n    return Page { items: [item], total: 1 }\n}"), "got:\n{}", code);
    assert!(code.contains("returns Observable of TokenResponse {"), "got:\n{}", code);
    assert!(
        code.contains("return requestToken().pipe(\n        tap with (token) {\n            set this.cachedToken to {\n                token: token,\n                refreshAt: Date.now() + (token.expires_in - 60) * 1000,\n            }\n        },\n    )"),
        "got:\n{}",
        code
    );
    assert!(!code.contains(";"), "got:\n{}", code);
}

#[test]
fn translates_ts_switch_blocks_arrays_destructured_arrows_and_utility_types_cleanly() {
    let ts = migrate_source(
        SourceLanguage::TypeScript,
        r#"
export const STATUSES = ["pending", "failed", "synced"] as const;
export type Status = (typeof STATUSES)[number];
export type Terminal = Extract<Status, "failed" | "synced">;

export const COLUMNS = [
    {
        key: "id",
        cell: (row: { id: string }) => row.id,
    },
];

export async function nextStep(
    status: Status,
    names: ReadonlyMap<string, string>,
    items: readonly { billingState: string; id: string }[],
): Promise<string> {
    const filtered = items.flatMap(({ billingState, ...rest }) =>
        billingState === "draft" ? [] : [rest],
    );
    const loaded = loadItems(await fetchAll(names));
    switch (status) {
        case "failed": {
            return loaded ? "retry" : "wait";
        }
        default: {
            return filtered.length > 0 ? "ok" : "empty";
        }
    }
}
"#,
    );

    let code = &ts.clarity_code;
    assert!(code.contains("public constant STATUSES = [\"pending\", \"failed\", \"synced\"] as constant"), "got:\n{}", code);
    assert!(code.contains("public type Status = item of STATUSES"), "got:\n{}", code);
    assert!(code.contains("public type Terminal = Extract of (Status, \"failed\" or \"synced\")"), "got:\n{}", code);
    assert!(code.contains("cell: with (row) returns row.id"), "got:\n{}", code);
    assert!(code.contains("names: Map of Text to Text"), "got:\n{}", code);
    assert!(code.contains("with ({ billingState, ...rest }) returns"), "got:\n{}", code);
    assert!(code.contains("if billingState is \"draft\" then"), "got:\n{}", code);
    assert!(code.contains("loadItems(await fetchAll(names))"), "got:\n{}", code);
    assert!(code.contains("when \"failed\" {\n            return if loaded then \"retry\" otherwise \"wait\"\n        }"), "got:\n{}", code);
}

#[test]
fn fixes_real_world_ts_class_fields_multiline_ternaries_uninit_lets_constants_and_expects() {
    let ts = migrate_source(
        SourceLanguage::TypeScript,
        r#"
import { DEFAULT_VISIBLE_COLUMNS, ITokenResponse } from "./constants.js";

export class AuthService {
    private cachedToken?: { token: ITokenResponse; refreshAt: number };

    getToken(query: { status?: string }, invoices: string[]) {
        let businessCentralRepository: Mocked<BusinessCentralRepository>;
        return query.status
            ? invoices.filter((inv) => inv === query.status)
            : invoices;
    }
}

describe("AuthService", () => {
    it("caches token", () => {
        expect(httpService.post).toHaveBeenCalledTimes(1);
        expect(DEFAULT_VISIBLE_COLUMNS).not.toEqual([]);
    });
});
"#,
    );

    let code = &ts.clarity_code;
    assert!(
        code.contains("from \"./constants\" use { DEFAULT_VISIBLE_COLUMNS, ITokenResponse }"),
        "SCREAMING_SNAKE_CASE constant should preserve exact constant name:\n{}",
        code
    );
    assert!(
        code.contains("private field cachedToken: optional { token: ITokenResponse, refreshAt: Integer }"),
        "private class field with inline object type must preserve visibility:\n{}",
        code
    );
    assert!(
        code.contains("variable businessCentralRepository: Mocked of BusinessCentralRepository"),
        "uninitialized typed let must not turn <T> into comparisons:\n{}",
        code
    );
    assert!(
        code.contains("return if query.status then invoices.filter with (inv) returns inv is query.status otherwise invoices"),
        "multiline TS ternary must stay intact and never emit 'or fail':\n{}",
        code
    );
    assert!(!code.contains("or fail"), "TS must never emit Rust 'or fail':\n{}", code);
    assert!(
        code.contains("expect(httpService.post) to be called 1 times"),
        "expect matcher should read cleanly:\n{}",
        code
    );
    assert!(
        code.contains("expect(DEFAULT_VISIBLE_COLUMNS) not to equal []"),
        "negated expect matcher should read cleanly:\n{}",
        code
    );
}

#[test]
fn improves_rust_and_go_readability_with_consistent_naming_multiline_records_and_closures() {
    let rs = migrate_source(
        SourceLanguage::Rust,
        r#"
pub struct Config {
    pub expires_at: i64,
    pub probes_in_flight: i64,
    pub from_provider: String,
}

pub fn admit_request(
    tenant: String,
    cost: i64,
    state: CircuitState,
    config: Config,
    now_ms: i64,
) -> Result<Config, String> {
    if matches!(state, CircuitState::Open { .. }) {
        return Err("open".to_string());
    }
    let active: Vec<i64> = vec![1, 2, 3].into_iter().filter(|x| *x > 1).collect();
    let probe = fetch_probe()?.parse()?;
    let updated = Config {
        expires_at: now_ms + probe,
        ..config
    };
    match state {
        CircuitState::HalfOpen { .. } => Ok(updated),
        _ => {}
    }
    Ok(Config {
        expires_at: now_ms,
        probes_in_flight: active.len() as i64,
        from_provider: tenant,
    })
}
"#,
    );
    let rcode = &rs.clarity_code;
    assert!(rcode.contains("expiresAt: Integer"), "got:\n{}", rcode);
    assert!(rcode.contains("probesInFlight: Integer"), "got:\n{}", rcode);
    assert!(rcode.contains("fromProvider: Text"), "got:\n{}", rcode);
    assert!(rcode.contains("if state is open {\n        fail with \"open\"\n    }"), "matches! should become 'is':\n{}", rcode);
    assert!(rcode.contains("filter with (x) returns *x is above 1") || rcode.contains("filter with (x) returns * x is above 1"), "inline closure should translate:\n{}", rcode);
    assert!(rcode.contains("(fetch_probe() or fail).parse() or fail") || rcode.contains("(fetchProbe() or fail).parse() or fail"), "chained ? should parenthesize:\n{}", rcode);
    assert!(rcode.contains("config with { expiresAt: nowMs + probe }"), "struct update should become 'with':\n{}", rcode);
    assert!(rcode.contains("when halfOpen {\n            ok(updated)\n        }"), "wildcard struct variant should use explicit block:\n{}", rcode);
    assert!(rcode.contains("otherwise {}"), "empty wildcard arm should collapse:\n{}", rcode);
    assert!(rcode.contains("public function admitRequest(\n    tenant: Text,"), "long 5-param signature should wrap:\n{}", rcode);
    assert!(rcode.contains("return Config { expiresAt: nowMs, probesInFlight: active.length as i64, fromProvider: tenant }"), "compact 3-field struct literal should stay 1-line:\n{}", rcode);

    let go = migrate_source(
        SourceLanguage::Go,
        r#"package queue

func Renew(lease Lease, nowSec int64, weight int64, reclaimed []string, active []Lease) (Lease, error) {
    if len(reclaimed) == 0 && len(active) >= 4 {
        base := 500 + (weight/500)*150
        double := func(n int64) int64 { return n * 2 }
        _ = double(base)
    }
    updated := Lease{
        JobID: lease.JobID,
        WorkerID: lease.WorkerID,
        ExpiresAt: nowSec + 30,
        Renewals: lease.Renewals + 1,
    }
    return updated, nil
}
"#,
    );
    let gcode = &go.clarity_code;
    assert!(gcode.contains("if reclaimed is empty and active.length is at least 4 {"), "got:\n{}", gcode);
    assert!(gcode.contains("base = 500 + (weight / 500) * 150"), "arithmetic spacing:\n{}", gcode);
    assert!(gcode.contains("double = with (n: Integer) returns n * 2"), "Go func closure:\n{}", gcode);
    assert!(gcode.contains("let updated = lease with {\n        expiresAt: nowSec + 30,\n        renewals: lease.renewals + 1,\n    }"), "Go struct copy-update folding:\n{}", gcode);
}

#[test]
fn fixes_v3_readability_and_real_world_ts_migrator_edge_cases() {
    let ts = migrate_source(
        SourceLanguage::TypeScript,
        r#"
export {
    Logger as TridensLogger,
    TridensClientOptions,
} from './client/tridens-client.js';

export type PaymentSyncStep = "import" | "wait" | "done" | "review-legacy";
export type SyncStepOutcome = PaymentSyncResult['syncStatus'] | 'waiting';

function errorMessage(error: unknown): string {
    return error instanceof Error ? error.message : String(error);
}

export function isTerminal(status: string, blocked: string[]): boolean {
    if (status === "synced" || status === "needs-review") {
        return true;
    }
    return !blocked.includes(status);
}

@Controller('payment')
export class PaymentController {
    constructor(private readonly service: PaymentService) {}

    @Get('issues')
    async listIssues() {
        return this.service.listIssues();
    }

    @Post(':paymentId/retry')
    async retryPayment(
        @Param('paymentId', ParseIntPipe) paymentId: number,
        @Body() requestBody: RetryDto,
    ) {
        return this.service.retryPayment(paymentId, requestBody.claimCount);
    }
}

export function testHelper(rows: Payment[], criteria: Record<string, unknown>, module: TestingModule) {
    const adapter = vi.fn<AxiosAdapter>((config) =>
        Promise.reject(new Error(config.url))
    );
    const first = () => rows[0]!;
    const svc = module.get(PaymentService);
    const ok = Object.entries(criteria).every(([k, expected]) => {
        const actual = rows[0][k];
        if (expected.type === "isNull") {
            return actual === null || actual === undefined;
        }
        return actual === expected;
    });
    return { adapter, first, svc, ok };
}
"#,
    );
    let code = &ts.clarity_code;
    assert!(code.contains("public use { Logger as TridensLogger, TridensClientOptions } from \"./client/tridens-client.js\""), "clean multi-line re-export:\n{}", code);
    assert!(code.contains("public choice PaymentSyncStep {\n    import\n    wait\n    done\n    reviewLegacy\n}"), "multi-line choice without waitVal:\n{}", code);
    assert!(code.contains("public type SyncStepOutcome = PaymentSyncResult.syncStatus or \"waiting\""), "indexed access type preserves dot:\n{}", code);
    assert!(code.contains("function errorMessage(err: Any) returns Text {\n    return if err is Error then err.message otherwise String(err)\n}"), "instanceof ternary in plain English:\n{}", code);
    assert!(code.contains("if status is in [\"synced\", \"needs-review\"] {\n        return true\n    }"), "repeated == folds to is in [...] with explicit block:\n{}", code);
    assert!(code.contains("return status is not in blocked"), "!xs.includes(k) folds to k is not in xs:\n{}", code);
    assert!(code.contains("handling Get('issues')\n    public async function listIssues() {\n        return this.service.listIssues()\n    }"), "controller method with decorator above:\n{}", code);
    assert!(code.contains("handling Post(':paymentId/retry')\n    public async function retryPayment(\n        paymentId: Integer (from Param('paymentId', ParseIntPipe)),\n        requestBody: RetryDto (from Body()),\n    )"), "NestJS param decorators preserved in plain English:\n{}", code);
    assert!(code.contains("vi.fn<AxiosAdapter> with (config) returns Promise.reject(new Error(config.url))"), "generic call + multiline expr arrow:\n{}", code);
    assert!(code.contains("first = with () returns rows[0]"), "TS non-null assertion stripped instead of 'not':\n{}", code);
    assert!(code.contains("svc = module.get(PaymentService)"), "DI module.get preserved:\n{}", code);
    assert!(code.contains("if expected.type is \"isNull\" {\n            return actual is none\n        }"), "arrow body translated + .type preserved + duplicate none collapsed:\n{}", code);
}

#[test]
fn preserves_ts_wire_names_constants_visibility_qualified_types_chained_indents_and_call_ternaries() {
    let ts = migrate_source(
        SourceLanguage::TypeScript,
        r#"
export const invoiceStatusSchema = z
    .enum(["issued", "due", "paid", "void"])
    .describe("invoice status");

export type InvoiceStatus = z.infer<typeof invoiceStatusSchema>;
export type RenderSlot = React.ReactNode;

const BILLING_STATE_BY_TRIDENS_STATUS: Record<string, string> = {
    DRAFT: "draft",
    OPEN: "open",
};

export interface MspTokenResponse {
    access_token: string;
    expires_in: number;
}

export class JwtService {
    private cachedToken: { token: MspTokenResponse; refreshAt: number } | undefined;

    getToken(dto: { payment_status: string; tax?: number }) {
        const label = dash(dto.tax ? formatAmount(dto.tax) : undefined);
        const mapped = BILLING_STATE_BY_TRIDENS_STATUS[dto.payment_status.toUpperCase()];
        return this.requestToken(label, mapped);
    }

    private requestToken(label: string, state: string): number {
        return this.cachedToken ? this.cachedToken.token.expires_in : 0;
    }
}
"#,
    );
    let code = &ts.clarity_code;
    assert!(
        code.contains("public constant invoiceStatusSchema = z\n    .enum([\"issued\", \"due\", \"paid\", \"void\"])\n    .describe(\"invoice status\")"),
        "chained calls must keep 4-space continuation indentation:\n{}",
        code
    );
    assert!(
        code.contains("public type InvoiceStatus = z.infer of (type of invoiceStatusSchema)"),
        "qualified generic types must not become Zinfer:\n{}",
        code
    );
    assert!(
        code.contains("public type RenderSlot = React.ReactNode"),
        "qualified non-generic types must preserve namespace dot:\n{}",
        code
    );
    assert!(
        code.contains("constant BILLING_STATE_BY_TRIDENS_STATUS: Map of Text to Text = { DRAFT: \"draft\", OPEN: \"open\" }"),
        "SCREAMING_SNAKE_CASE constants and uppercase lookup keys must stay intact:\n{}",
        code
    );
    assert!(
        code.contains("access_token: Text") && code.contains("expires_in: Integer"),
        "wire snake_case interface fields must not be camelCased:\n{}",
        code
    );
    assert!(
        code.contains("private field cachedToken: optional { token: MspTokenResponse, refreshAt: Integer }"),
        "private class field visibility must be preserved:\n{}",
        code
    );
    assert!(
        code.contains("private function requestToken("),
        "private class method visibility must be preserved:\n{}",
        code
    );
    assert!(
        code.contains("this.cachedToken.token.expires_in"),
        "wire property access token.expires_in must not be renamed:\n{}",
        code
    );
    assert!(
        code.contains("dto.payment_status.toUpperCase()"),
        "wire property access dto.payment_status must not be renamed:\n{}",
        code
    );
    assert!(
        code.contains("label = dash(if dto.tax then formatAmount(dto.tax) otherwise none)"),
        "ternary nested inside function call must translate to plain-English if/then/else:\n{}",
        code
    );

    let iface_and_cast = migrate_source(
        SourceLanguage::TypeScript,
        r#"
export interface BasePort {
    readonly endpoint: string;
}

export interface TridensPort extends BasePort {
    listInvoices(query: InvoiceQuery): Promise<ProviderInvoice[]>;
    listInvoicesForScope(scope: TridensCdrScope): Promise<ProviderInvoice[]>;
}

@Injectable()
export class JwtService extends BaseAuth implements AuthPort {
    private inFlightTokenRequest: Promise<ITokenResponse> | null = null;

    constructor(
        @Inject(jwtConfig.KEY)
        private readonly config: ConfigType<typeof jwtConfig>,
        private readonly retries: number = 3,
    ) {
        this.baseUrl = this.config.baseUrl;
    }

    public getConfig(): Readonly<AuthConfig> {
        return this.config satisfies AuthConfig;
    }
}

export function shouldRetry(err: AxiosError): boolean {
    const requestRetry = (err.config as RetryableRequestConfig | undefined)?.tridensRetry;
    return requestRetry?.retryOn429 ?? false;
}
"#,
    );
    let ic = &iface_and_cast.clarity_code;
    assert!(
        ic.contains("readonly endpoint: Text"),
        "interface readonly field modifier must be preserved:\n{}",
        ic
    );
    assert!(
        ic.contains("public record TridensPort extending BasePort {"),
        "interface extends clause must be preserved:\n{}",
        ic
    );
    assert!(
        ic.contains("async function listInvoices(query: InvoiceQuery) returns List of ProviderInvoice"),
        "TS interface method signatures must translate cleanly instead of mangling params:\n{}",
        ic
    );
    assert!(
        ic.contains("async function listInvoicesForScope(scope: TridensCdrScope) returns List of ProviderInvoice"),
        "TS interface method signatures must preserve parameter names:\n{}",
        ic
    );
    assert!(
        ic.contains("marked with Injectable()\npublic class JwtService extending BaseAuth implementing AuthPort {"),
        "class decorator, extends, and implements must all be preserved:\n{}",
        ic
    );
    assert!(
        ic.contains("private field inFlightTokenRequest: optional Promise of ITokenResponse = none"),
        "Promise type on fields must be preserved:\n{}",
        ic
    );
    assert!(
        ic.contains("needs config: ConfigType of (type of jwtConfig) using Inject(jwtConfig.KEY)"),
        "constructor @Inject decorator must be preserved:\n{}",
        ic
    );
    assert!(
        ic.contains("needs retries: Integer (default 3)"),
        "constructor default value must be preserved:\n{}",
        ic
    );
    assert!(
        ic.contains("on create {\n        set this.baseUrl to this.config.baseUrl\n    }"),
        "constructor body must be preserved inside `on create`:\n{}",
        ic
    );
    assert!(
        ic.contains("returns Readonly of AuthConfig") && ic.contains("this.config satisfying AuthConfig"),
        "Readonly<T> and satisfies must be preserved:\n{}",
        ic
    );
    assert!(
        ic.contains("let requestRetry = get tridensRetry (or none)\n        from err.config as optional RetryableRequestConfig"),
        "parenthesized TS type cast + optional member access must use goal-first Option A:\n{}",
        ic
    );
}

#[test]
fn formats_trailing_callbacks_and_multiline_pipes_across_ts_go_and_rust() {
    let ts = migrate_source(
        SourceLanguage::TypeScript,
        r#"
export function fetchData(items: number[], ms: number) {
    const stream = this.requestToken().pipe(
        tap((token) => {
            this.cachedToken = { token, refreshAt: Date.now() + (token.expires_in - 60) * 1000 };
        }),
        map((response) => response.data),
    );
    const chained = items.filter((x) => x > 0).map((x) => x * 2);
    const count = items.filter((x) => x > 0).length;
    const delayed = new Promise((resolve) => {
        const timer = setTimeout(() => {
            resolve(true);
        }, ms);
        return timer;
    });
    const reviewed = this.resolveReview(id, count, (payment) => ({
        syncStatus: "pending",
        claimCount: payment.claimCount ?? 0,
    }));
    it.each([1, 2])("handles %d", (n) => {
        expect(n).toBe(n);
    });
    return { stream, chained, count, delayed, reviewed };
}
"#,
    );
    let tcode = &ts.clarity_code;
    assert!(
        tcode.contains("this.requestToken().pipe(\n        tap with (token) {\n            set this.cachedToken to {\n                token: token,\n                refreshAt: Date.now() + (token.expires_in - 60) * 1000,\n            }\n        },\n        map with (response) returns response.data,\n    )"),
        "multi-step TS pipe must break onto one step per line with trailing with:\n{}",
        tcode
    );
    assert!(
        tcode.contains("let chained = items.filter(with (x) returns x is above 0).map with (x) returns x * 2"),
        "intermediate returns callback in chain must keep parens to preserve precedence:\n{}",
        tcode
    );
    assert!(
        tcode.contains("let count = items.filter(with (x) returns x is above 0).length"),
        "returns callback before .length must keep parens:\n{}",
        tcode
    );
    assert!(
        tcode.contains("let delayed = new Promise with (resolve) {\n        let timer = setTimeout(with () {\n            resolve(true)\n        }, ms)"),
        "new Promise uses trailing with while setTimeout keeps parens for trailing ms arg:\n{}",
        tcode
    );
    assert!(
        tcode.contains("let reviewed = this.resolveReview(id, count) with (payment) returns ({"),
        "short prefix args pull trailing callback outside parens:\n{}",
        tcode
    );
    assert!(
        tcode.contains("it.each([1, 2])(\n        \"handles %d\",\n        with (n) {\n            expect(n) to be n\n        },\n    )"),
        "curried call ending in ')' keeps multi-line parens instead of misattaching trailing with:\n{}",
        tcode
    );

    let go = migrate_source(
        SourceLanguage::Go,
        r#"package pipeline

func Run(items []int64, events Stream) {
    slices.SortFunc(items, func(a int64, b int64) int64 { return a - b })
    events.Pipe(
        tap(func(token Token) {
            save(token)
        }),
        mapFn(func(res Response) Data { return res.Data }),
    )
}
"#,
    );
    let gcode = &go.clarity_code;
    assert!(
        gcode.contains("slices.sortFunc(items) with (a: Integer, b: Integer) returns a - b"),
        "Go trailing callback with prefix arg:\n{}",
        gcode
    );
    assert!(
        gcode.contains("events.pipe(\n        tap with (token: Token) {\n            save(token)\n        },\n        mapFn with (res: Response) returns res.data,\n    )"),
        "Go multi-step pipe with trailing callbacks:\n{}",
        gcode
    );

    let rs = migrate_source(
        SourceLanguage::Rust,
        r#"
pub fn run(nums: Vec<i64>, events: Stream) {
    let doubled = nums.iter().filter(|x| *x > 1).map(|x| x * 2).collect();
    let total = nums.iter().fold(0, |acc, x| acc + x);
    events.pipe(
        tap(|token| {
            save(token);
        }),
        map(|res| res.data),
    );
}
"#,
    );
    let rcode = &rs.clarity_code;
    assert!(
        rcode.contains("let doubled = nums.filter(with (x) returns * x is above 1).map with (x) returns x * 2")
            || rcode.contains("let doubled = nums.filter(with (x) returns *x is above 1).map with (x) returns x * 2"),
        "Rust chained closure keeps parens on intermediate step and uses trailing with on final step:\n{}",
        rcode
    );
    assert!(
        rcode.contains("let total = nums.fold(0) with (acc, x) returns acc + x"),
        "Rust fold with prefix arg uses trailing with:\n{}",
        rcode
    );
    assert!(
        rcode.contains("events.pipe(\n        tap with (token) {\n            save(token)\n        },\n        map with (res) returns res.data,\n    )"),
        "Rust multi-step pipe with trailing callbacks:\n{}",
        rcode
    );
}




#[test]
fn preserves_the_scope_of_a_deferred_collection_update() {
    let result = migrate_source(
        SourceLanguage::TypeScript,
        r#"
function reserve(ctx: StageContext, deps: Deps) {
    ctx.defer(() => {
        deps.releaseLog.push("unlock");
    });
    return true;
}
"#,
    );
    assert!(
        result.clarity_code.contains(
            "ctx.defer with () {\n        deps.releaseLog.push(\"unlock\")\n    }\n    return true"
        ),
        "{}",
        result.clarity_code
    );
}
