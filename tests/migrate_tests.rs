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
    assert_eq!(to_clarity_type_name("LineItem"), "Line Item");
    assert_eq!(to_clarity_type_name("HTTPServer"), "Http Server");
    assert_eq!(to_clarity_type_name("order_error"), "Order Error");

    assert_eq!(to_clarity_value_name("totalCents"), "total cents");
    assert_eq!(to_clarity_value_name("lookup_order_text"), "lookup order text");
    assert_eq!(to_clarity_value_name("main"), "main");

    // Hard/contextual keywords inside identifiers are sanitized so Clarity always parses cleanly.
    assert_eq!(to_clarity_value_name("isValid"), "is_valid");
    assert_eq!(to_clarity_value_name("setName"), "set_name");
    assert_eq!(to_clarity_value_name("type"), "type_val");
    assert_eq!(to_clarity_value_name("set"), "set_val");

    assert_eq!(to_clarity_variant_name("None"), "none");
    assert_eq!(to_clarity_variant_name("InvalidDiscount"), "invalid discount");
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
    assert!(main_clarity.contains("public record Line Item"));
    assert!(main_clarity.contains("returning Whole or fails with Text"));
    assert!(main_clarity.contains("subtotal = calculate subtotal(items) or fail"));
    assert!(main_clarity.contains("fail with \"order has no items\""));
    assert!(main_clarity.contains("succeed with total"));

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
fn records_warnings_and_todos_for_unsupported_constructs() {
    let ts_res = migrate_source(
        SourceLanguage::TypeScript,
        r#"
export function risky(x: number): number {
    if (x < 0) {
        throw new Error("negative");
    }
    return x;
}
"#,
    );
    assert!(!ts_res.warnings.is_empty());
    assert!(ts_res.clarity_code.contains("TODO(clarity-migrate)"));
}
