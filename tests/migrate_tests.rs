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
    assert!(main_clarity.contains("pub record LineItem"), "got:\n{}", main_clarity);
    assert!(main_clarity.contains("-> Int ! Text"), "got:\n{}", main_clarity);
    assert!(main_clarity.contains("subtotal = calculateSubtotal(items) or fail"), "got:\n{}", main_clarity);
    assert!(main_clarity.contains("fail \"order has no items\""), "got:\n{}", main_clarity);
    assert!(main_clarity.contains("succeed total"), "got:\n{}", main_clarity);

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
    assert!(code.contains("pub const maxItems: Int = 100"), "got:\n{}", code);
    assert!(code.contains("-> Mode?"), "got:\n{}", code);
    assert!(code.contains("some(Mode.fast)"), "got:\n{}", code);
    assert!(code.contains("pairs: (Int, Text)[]"), "got:\n{}", code);
    assert!(code.contains("\"hello // not a comment {{braces}}\""), "got:\n{}", code);
    assert!(code.contains("count = opt or default 0"), "got:\n{}", code);
    assert!(code.contains("match opt {"), "got:\n{}", code);
    assert!(code.contains("when some(v) => return "), "got:\n{}", code);
    assert!(code.contains("when none => return "), "got:\n{}", code);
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
    assert!(code.contains("var cache = {}"), "got:\n{}", code);
    assert!(code.contains("cache[\"a\"] = 1"), "got:\n{}", code);
    assert!(code.contains("hit = value for (\"a\") in (cache)"), "got:\n{}", code);
    assert!(code.contains("hasA = cache contains \"a\""), "got:\n{}", code);
    assert!(code.contains("remove \"a\" from cache"), "got:\n{}", code);
    assert!(code.contains("user?.profile?.name or default \"anon\""), "got:\n{}", code);
    assert!(!code.contains("or fail .profile"), "optional chaining should not become 'or fail':\n{}", code);
    assert!(code.contains("items is not empty and other.length < 5"), "got:\n{}", code);
    assert!(code.contains("return helperCheck(hasA)"), "got:\n{}", code);
    assert!(code.contains("catch (err) => print(err)"), "got:\n{}", code);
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
    assert!(code.contains("if err != none => fail \"invalid order {id}: {name}\""), "got:\n{}", code);
    assert!(code.contains("fail \"invalid order {id}: {name}\""), "got:\n{}", code);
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
    assert!(code.contains("bonus = if sum > 5 { 10 } else { 0 }"), "if-else expr must be compact 1-line and not let-else:\n{}", code);
    assert!(code.contains("pub record UserId {\n    value: Text\n}"), "got:\n{}", code);
    assert!(code.contains("pub record Marker {}"), "got:\n{}", code);
    assert!(code.contains("// pub interface Repository"), "got:\n{}", code);
    assert!(code.contains("// implement Repository for Marker"), "got:\n{}", code);
    assert!(code.contains("var cache = {}"), "got:\n{}", code);
    assert!(code.contains("cache[id] = \"ok\""), "got:\n{}", code);
    assert!(code.contains("val = match input {"), "got:\n{}", code);
    assert!(code.contains("when some(val) => val"), "got:\n{}", code);
    assert!(code.contains("fail \"missing input for {pair.1}\""), "got:\n{}", code);
    assert!(code.contains("(count, label) = pair"), "got:\n{}", code);
    assert!(code.contains("var acc = []"), "got:\n{}", code);
    assert!(code.contains("double = (n: Int) => n * 2"), "got:\n{}", code);
    assert!(code.contains("for k, v in items"), "got:\n{}", code);
    assert!(code.contains("match k { when \"vip\" or \"admin\" => true, else => false }"), "got:\n{}", code);
    assert!(code.contains("while true {\n        match iter.next() {"), "got:\n{}", code);
    assert!(code.contains("when (0..=10, _) => succeed sum"), "got:\n{}", code);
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
    assert!(code.contains("pub const maxRetries: Int = 3"), "got:\n{}", code);
    assert!(code.contains("pub fn double(x: Text)"), "got:\n{}", code);
    assert!(code.contains("scores: (Text, Int)[]"), "got:\n{}", code);
    assert!(code.contains("tags: Set<Text>"), "got:\n{}", code);
    assert!(code.contains("{ role or default \"member\" } ="), "got:\n{}", code);
    assert!(code.contains("[first, second] = [1, 2]"), "got:\n{}", code);
    assert!(code.contains("if scores is empty => return []"), "got:\n{}", code);
    assert!(code.contains("scores.map((entry) => entry[1] * 2)"), "got:\n{}", code);
    assert!(!code.contains("= is above"), "arrow function => must not become '= is above':\n{}", code);
    assert!(code.contains("wait for all (["), "got:\n{}", code);
    assert!(code.contains("keys of (all)"), "got:\n{}", code);
    assert!(code.contains("when \"admin\" or \"owner\" => return doubled"), "got:\n{}", code);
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
    assert!(code.contains("pub const statePending: State = 0"), "got:\n{}", code);
    assert!(code.contains("pub const stateRunning: State = 1"), "got:\n{}", code);
    assert!(code.contains("pub const stateDone: State = 2"), "got:\n{}", code);
    assert!(code.contains("// pub interface JobRunner"), "got:\n{}", code);
    assert!(code.contains("x: Int\n    y: Int"), "got:\n{}", code);
    assert!(code.contains("// embeds baseModel"), "got:\n{}", code);
    assert!(code.contains("ch: Channel<Text>"), "got:\n{}", code);
    assert!(code.contains("done: Channel<Bool>"), "got:\n{}", code);
    assert!(code.contains("anyVal: Any"), "got:\n{}", code);
    assert!(code.contains("-> Int ! Text"), "got:\n{}", code);
    assert!(code.contains("(val, okVal) = value for (\"primary\") in (lookup)"), "got:\n{}", code);
    assert!(code.contains("send \"missing\" to ch"), "got:\n{}", code);
    assert!(code.contains("scores = { \"a\": 1, \"b\": 2 }"), "got:\n{}", code);
    assert!(code.contains("print(\"val={val} scores={scores}\")"), "got:\n{}", code);
    assert!(code.contains("if val > 10 {"), "got:\n{}", code);
    assert!(code.contains("match type of (anyVal) {"), "got:\n{}", code);
    assert!(code.contains("when Text as v => print(v)"), "got:\n{}", code);
    assert!(code.contains("wait for first {"), "got:\n{}", code);
    assert!(code.contains("when msg from ch => print(msg)"), "got:\n{}", code);
    assert!(code.contains("when receive from done => succeed 0"), "got:\n{}", code);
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
    assert!(code.contains("pub use { RequestConfig } from \"./retry.js\""), "got:\n{}", code);
    assert!(code.contains("pub const statusSchema = z"), "got:\n{}", code);
    assert!(code.contains("pub fn toCustomerInvoices<T>(invoices: T[])"), "got:\n{}", code);
    assert!(code.contains("needs config: ConfigType"), "got:\n{}", code);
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
    assert!(clarity.contains("pub choice Status"), "got:\n{}", clarity);
    assert!(clarity.contains("<span className={"), "got:\n{}", clarity);
    assert!(clarity.contains("status == \"due\""), "got:\n{}", clarity);
    assert!(clarity.contains("<>"), "got:\n{}", clarity);
    assert!(clarity.contains("</>"), "got:\n{}", clarity);
    assert!(clarity.contains("</span>"), "got:\n{}", clarity);
    assert!(!clarity.contains("is below span"), "got:\n{}", clarity);
    assert!(clarity.contains("if count > 0"), "got:\n{}", clarity);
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
    assert!(code.contains("pub type ApiRoute<V> = text like \"/api/{V}/{Int}\""), "got:\n{}", code);
    assert!(code.contains("pub record Page<T> {"), "got:\n{}", code);
    assert!(code.contains("pub fn wrap<T>(item: T) -> Page<T> => Page { items: [item], total: 1 }"), "got:\n{}", code);
    assert!(code.contains("-> Observable<TokenResponse> {"), "got:\n{}", code);
    assert!(code.contains("return requestToken().pipe(tap((token) => {\n        this.cachedToken = { token, refreshAt: Date.now() + (token.expiresIn - 60) * 1000 }\n    }))"), "got:\n{}", code);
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
    assert!(code.contains("pub const statuses = [\"pending\", \"failed\", \"synced\"]"), "got:\n{}", code);
    assert!(code.contains("pub type Status = item of statuses"), "got:\n{}", code);
    assert!(code.contains("pub type Terminal = Extract<Status, \"failed\" or \"synced\">"), "got:\n{}", code);
    assert!(code.contains("cell: (row) => row.id"), "got:\n{}", code);
    assert!(code.contains("names: Map<Text, Text>"), "got:\n{}", code);
    assert!(code.contains("({ billingState, ...rest }) =>"), "got:\n{}", code);
    assert!(code.contains("if billingState == \"draft\""), "got:\n{}", code);
    assert!(code.contains("loadItems(await fetchAll(names))"), "got:\n{}", code);
    assert!(code.contains("when \"failed\" => return if loaded { \"retry\" } else { \"wait\" }"), "got:\n{}", code);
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
        code.contains("from \"./constants\" use { defaultVisibleColumns, ITokenResponse }"),
        "SCREAMING_SNAKE_CASE constant should import as value name:\n{}",
        code
    );
    assert!(
        code.contains("field cachedToken: { token: ITokenResponse, refreshAt: Int }?"),
        "class field with inline object type must not be dropped:\n{}",
        code
    );
    assert!(
        code.contains("var businessCentralRepository: Mocked<BusinessCentralRepository>"),
        "uninitialized typed let must not turn <T> into comparisons:\n{}",
        code
    );
    assert!(
        code.contains("return if query.status { invoices.filter((inv) => inv == query.status) } else { invoices }"),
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
        code.contains("expect(defaultVisibleColumns) not to equal []"),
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
    assert!(rcode.contains("expiresAt: Int"), "got:\n{}", rcode);
    assert!(rcode.contains("probesInFlight: Int"), "got:\n{}", rcode);
    assert!(rcode.contains("fromProvider: Text"), "got:\n{}", rcode);
    assert!(rcode.contains("if state is open => fail \"open\""), "matches! should become 'is':\n{}", rcode);
    assert!(rcode.contains("filter((x) => *x > 1)"), "inline closure should translate:\n{}", rcode);
    assert!(rcode.contains("(fetch_probe() or fail).parse() or fail") || rcode.contains("(fetchProbe() or fail).parse() or fail"), "chained ? should parenthesize:\n{}", rcode);
    assert!(rcode.contains("config with { expiresAt: nowMs + probe }"), "struct update should become 'with':\n{}", rcode);
    assert!(rcode.contains("when halfOpen => ok(updated)"), "wildcard struct variant should be compact:\n{}", rcode);
    assert!(rcode.contains("else => {}"), "empty wildcard arm should collapse:\n{}", rcode);
    assert!(rcode.contains("pub fn admitRequest(\n    tenant: Text,"), "long 5-param signature should wrap:\n{}", rcode);
    assert!(rcode.contains("succeed Config { expiresAt: nowMs, probesInFlight: active.length as i64, fromProvider: tenant }"), "compact 3-field struct literal should stay 1-line:\n{}", rcode);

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
    assert!(gcode.contains("if reclaimed is empty and active.length >= 4 {"), "got:\n{}", gcode);
    assert!(gcode.contains("base = 500 + (weight / 500) * 150"), "arithmetic spacing:\n{}", gcode);
    assert!(gcode.contains("double = (n: Int) => n * 2"), "Go func closure:\n{}", gcode);
    assert!(gcode.contains("lease with { expiresAt: nowSec + 30, renewals: lease.renewals + 1 }"), "Go struct copy-update folding:\n{}", gcode);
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
    assert!(code.contains("pub use { Logger as TridensLogger, TridensClientOptions } from \"./client/tridens-client.js\""), "clean multi-line re-export:\n{}", code);
    assert!(code.contains("pub choice PaymentSyncStep = import | wait | done | reviewLegacy"), "inline tag-only choice without waitVal:\n{}", code);
    assert!(code.contains("pub type SyncStepOutcome = PaymentSyncResult.syncStatus or \"waiting\""), "indexed access type preserves dot:\n{}", code);
    assert!(code.contains("fn errorMessage(err: Any) -> Text => if err is Error { err.message } else { String(err) }"), "instanceof ternary + arrow fn:\n{}", code);
    assert!(code.contains("if status in [\"synced\", \"needs-review\"] => return true"), "repeated == folds to in [...] + guard arrow:\n{}", code);
    assert!(code.contains("return status not in blocked"), "!xs.includes(k) folds to k not in xs:\n{}", code);
    assert!(code.contains("async fn listIssues() handling Get('issues') => this.service.listIssues()"), "compact arrow controller method:\n{}", code);
    assert!(code.contains("async fn retryPayment(paymentId: Int, requestBody: RetryDto) handling Post(':paymentId/retry')"), "NestJS param decorators stripped:\n{}", code);
    assert!(code.contains("vi.fn<AxiosAdapter>((config) => Promise.reject(new Error(config.url)))"), "generic call + multiline expr arrow:\n{}", code);
    assert!(code.contains("first = () => rows[0]"), "TS non-null assertion stripped instead of 'not':\n{}", code);
    assert!(code.contains("svc = module.get(PaymentService)"), "DI module.get preserved:\n{}", code);
    assert!(code.contains("if expected.type == \"isNull\" => return actual == none"), "arrow body translated + .type preserved + duplicate none collapsed:\n{}", code);
}



