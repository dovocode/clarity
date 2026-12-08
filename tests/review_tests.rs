use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use clarity::cli::run_args;
use clarity::migrate::SourceLanguage;
use clarity::review::{
    DiffKind, ReviewFormat, ReviewOptions, diff_clarity_sources, render_diff_reviews,
    render_reviews, review_git_diff, review_path,
};

static REVIEW_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn temp_dir(prefix: &str) -> PathBuf {
    let id = REVIEW_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "clarity-review-test-{}-{}-{}",
        prefix,
        std::process::id(),
        id
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn git(dir: &Path, args: &[&str]) {
    let output = Command::new("git")
        .args(args)
        .current_dir(dir)
        .output()
        .expect("launch git");
    assert!(
        output.status.success(),
        "git {:?} failed: {}",
        args,
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn reviews_polyglot_directory_in_text_side_by_side_markdown_and_html() {
    let dir = temp_dir("polyglot");
    fs::write(
        dir.join("pricing.ts"),
        r#"
export function applyTax(amount: number): number {
    return amount + (amount * 10) / 100;
}
"#,
    )
    .unwrap();
    fs::write(
        dir.join("worker.go"),
        r#"package main

func Double(n int64) int64 {
    return n * 2
}
"#,
    )
    .unwrap();
    fs::write(
        dir.join("lib.rs"),
        r#"
pub fn is_adult(age: i64) -> bool {
    age >= 18
}
"#,
    )
    .unwrap();

    let reviews = review_path(&dir, None).expect("review polyglot dir");
    assert_eq!(reviews.len(), 3);

    // Side-by-side text
    let text = render_reviews(
        &reviews,
        &ReviewOptions {
            format: ReviewFormat::Text,
            side_by_side: true,
            ..Default::default()
        },
    );
    assert!(text.contains("pricing.ts (typescript -> Clarity)"));
    assert!(text.contains("public to apply tax (amount: Whole) returning Whole"));
    assert!(text.contains("public to double (n: Whole) returning Whole"));
    assert!(text.contains("public to is_adult (age: Whole) returning Boolean"));
    assert!(text.contains("age is at least 18"));

    // Markdown
    let md = render_reviews(
        &reviews,
        &ReviewOptions {
            format: ReviewFormat::Markdown,
            side_by_side: true,
            ..Default::default()
        },
    );
    assert!(md.contains("```clarity"));
    assert!(md.contains("<summary>Original typescript</summary>"));

    // HTML
    let html = render_reviews(
        &reviews,
        &ReviewOptions {
            format: ReviewFormat::Html,
            side_by_side: true,
            ..Default::default()
        },
    );
    assert!(html.contains("<!doctype html>"));
    assert!(html.contains("data-set-view=\"clarity\""));
    assert!(html.contains("data-set-view=\"original\""));
    assert!(html.contains("data-set-view=\"split\""));
    assert!(html.contains("pane-clarity"));
    assert!(html.contains("pane-original"));
}

#[test]
fn semantic_clarity_diff_highlights_logic_changes_and_ignores_comment_noise() {
    let before = r#"
export function applyDiscount(amount: number, percent: number): number {
    if (percent <= 0) {
        return amount;
    }
    return amount - (amount * percent) / 100;
}
"#;
    let after_comments_only = r#"
// Added documentation comment
export function applyDiscount(amount: number, percent: number): number {
    /* inline comment */
    if (percent <= 0) {
        return amount;
    }
    return amount - (amount * percent) / 100;
}
"#;
    let no_diff = diff_clarity_sources(
        "src/pricing.ts",
        SourceLanguage::TypeScript,
        before,
        after_comments_only,
        DiffKind::Modified,
        3,
    );
    assert!(no_diff.hunks.is_empty());
    assert_eq!(no_diff.added_lines, 0);
    assert_eq!(no_diff.removed_lines, 0);

    let after_logic = r#"
export function applyDiscount(amount: number, percent: number): number {
    if (percent <= 0 || percent > 100) {
        return amount;
    }
    return amount - (amount * percent) / 100;
}
"#;
    let logic_diff = diff_clarity_sources(
        "src/pricing.ts",
        SourceLanguage::TypeScript,
        before,
        after_logic,
        DiffKind::Modified,
        2,
    );
    assert_eq!(logic_diff.hunks.len(), 1);
    assert_eq!(logic_diff.added_lines, 1);
    assert_eq!(logic_diff.removed_lines, 1);

    let rendered = render_diff_reviews(&[logic_diff], &ReviewOptions::default());
    assert!(rendered.contains("-     if percent is at most 0 {"));
    assert!(rendered.contains("+     if percent is at most 0 or percent is above 100 {"));
}

#[test]
fn git_diff_review_works_for_working_tree_staged_and_commit_range_via_cli() {
    let repo = temp_dir("git-repo");
    git(&repo, &["init"]);
    git(&repo, &["config", "user.email", "test@clarity.dev"]);
    git(&repo, &["config", "user.name", "Clarity Test"]);

    fs::write(
        repo.join("pricing.ts"),
        r#"export function applyTax(amount: number): number {
    const tax = (amount * 10) / 100;
    return amount + tax;
}
"#,
    )
    .unwrap();
    git(&repo, &["add", "."]);
    git(&repo, &["commit", "-m", "Initial commit"]);

    // Modify tax rate in working tree
    fs::write(
        repo.join("pricing.ts"),
        r#"export function applyTax(amount: number): number {
    const tax = (amount * 15) / 100;
    return amount + tax;
}
"#,
    )
    .unwrap();

    // 1. Working tree diff
    let wt_diffs = review_git_diff(&repo, None, false, None, 3).expect("working tree diff");
    assert_eq!(wt_diffs.len(), 1);
    assert_eq!(wt_diffs[0].added_lines, 1);
    assert_eq!(wt_diffs[0].removed_lines, 1);

    // 2. Stage and verify `--staged` via CLI writing Markdown + HTML
    git(&repo, &["add", "pricing.ts"]);
    let md_out = repo.join("review.md");
    let html_out = repo.join("review.html");

    run_args(&[
        "review".to_string(),
        "--staged".to_string(),
        "--repo".to_string(),
        repo.to_string_lossy().to_string(),
        "--format".to_string(),
        "markdown".to_string(),
        "--out".to_string(),
        md_out.to_string_lossy().to_string(),
    ])
    .expect("cli review --staged markdown");

    let md = fs::read_to_string(&md_out).unwrap();
    assert!(md.contains("```diff"));
    assert!(md.contains("-    tax = (amount * 10) / 100"));
    assert!(md.contains("+    tax = (amount * 15) / 100"));

    // 3. Commit and verify commit-range diff (`HEAD~1..HEAD`) in HTML
    git(&repo, &["commit", "-m", "Update tax to 15%"]);
    run_args(&[
        "review".to_string(),
        "--diff".to_string(),
        "HEAD~1..HEAD".to_string(),
        "--repo".to_string(),
        repo.to_string_lossy().to_string(),
        "--format".to_string(),
        "html".to_string(),
        "--out".to_string(),
        html_out.to_string_lossy().to_string(),
    ])
    .expect("cli review --diff HEAD~1..HEAD html");

    let html = fs::read_to_string(&html_out).unwrap();
    assert!(html.contains("Clarity Diff Review"));
    assert!(html.contains("tax = (amount * 15) / 100"));
    assert!(html.contains("const tax = (amount * 15) / 100;"));
    assert!(html.contains("data-set-view=\"original\""));
    assert!(html.contains("file-toggle"));
    assert!(html.contains("diff-table"));
    assert!(html.contains("toggle-theme"));
    assert!(html.contains("viewed-cb"));
    assert!(html.contains("hl-add"));
    assert!(html.contains("nav-item[data-nav-file]"));
    assert!(!html.contains("<a class=\"nav-item\""));
}

#[test]
fn translates_and_diffs_rust_macros_and_supports_two_file_cli_diff() {
    let dir = temp_dir("rust-macros");
    let old_rs = dir.join("old.rs");
    let new_rs = dir.join("new.rs");
    let diff_out = dir.join("macro_diff.md");

    fs::write(
        &old_rs,
        r#"
macro_rules! check_positive {
    ($x:expr) => {
        assert!($x > 0, "must be positive");
    };
}

pub fn validate(n: i64, status: Option<i64>) -> Result<Vec<i64>, String> {
    check_positive!(n);
    assert_eq!(n, 5);
    let has_value = matches!(status, Some(_));
    if !has_value {
        panic!("missing status for {}", n);
    }
    let items = vec![0; 3];
    Ok(items)
}
"#,
    )
    .unwrap();

    fs::write(
        &new_rs,
        r#"
macro_rules! check_positive {
    ($x:expr) => {
        assert!($x >= 1, "must be at least one");
    };
}

pub fn validate(n: i64, status: Option<i64>) -> Result<Vec<i64>, String> {
    check_positive!(n);
    assert_eq!(n, 10);
    let has_value = matches!(status, Some(_));
    if !has_value {
        todo!("handle missing status");
    }
    let items = vec![1; 3];
    Ok(items)
}
"#,
    )
    .unwrap();

    run_args(&[
        "diff".to_string(),
        old_rs.to_string_lossy().to_string(),
        new_rs.to_string_lossy().to_string(),
        "--format".to_string(),
        "markdown".to_string(),
        "--out".to_string(),
        diff_out.to_string_lossy().to_string(),
    ])
    .expect("clarity diff old.rs new.rs");

    let md = fs::read_to_string(&diff_out).unwrap();
    assert!(md.contains("// macro check_positive"));
    assert!(md.contains("-//         assert ($x is above 0) with (\"must be positive\")"));
    assert!(md.contains("+//         assert ($x is at least 1) with (\"must be at least one\")"));
    assert!(md.contains("expand check_positive (n)"));
    assert!(md.contains("-    assert (n is 5)"));
    assert!(md.contains("+    assert (n is 10)"));
    assert!(md.contains("has value = status is some"), "got:\n{}", md);
    assert!(md.contains("@@ -") && md.contains("public to validate"), "hunk header should include enclosing decl:\n{}", md);
    assert!(md.contains("-        fail with \"missing status for {n}\""));
    assert!(md.contains("+        fail with \"handle missing status\""));
    assert!(md.contains("-    items = repeat (0) times (3)"));
    assert!(md.contains("+    items = repeat (1) times (3)"));
}

