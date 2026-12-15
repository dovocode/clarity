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
    assert!(text.contains("public function applyTax(amount: Integer) returns Integer"));
    assert!(text.contains("public function double(n: Integer) returns Integer"));
    assert!(text.contains("public function isAdult(age: Integer) returns Boolean"));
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
    assert!(rendered.contains("-     if percent is at most 0 {"), "got:\n{}", rendered);
    assert!(rendered.contains("+     if percent is at most 0 or percent is above 100 {"), "got:\n{}", rendered);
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
    assert!(md.contains("-    let tax = (amount * 10) / 100"));
    assert!(md.contains("+    let tax = (amount * 15) / 100"));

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
        "--context".into(), "3".into(),
        new_rs.to_string_lossy().to_string(),
        "--format".to_string(),
        "markdown".to_string(),
        "--out".to_string(),
        diff_out.to_string_lossy().to_string(),
    ])
    .expect("clarity diff old.rs new.rs");

    let md = fs::read_to_string(&diff_out).unwrap();
    assert!(md.contains("// macro checkPositive"));
    assert!(md.contains("-//         assert ($x is above 0) with (\"must be positive\")"), "got:\n{}", md);
    assert!(md.contains("+//         assert ($x is at least 1) with (\"must be at least one\")"), "got:\n{}", md);
    assert!(md.contains("expand checkPositive (n)"));
    assert!(md.contains("-    assert (n is 5)"));
    assert!(md.contains("+    assert (n is 10)"));
    assert!(md.contains("hasValue = status is some"), "got:\n{}", md);
    assert!(md.contains("@@ -") && md.contains("public function validate"), "hunk header should include enclosing decl:\n{}", md);
    assert!(md.contains("-        fail with \"missing status for {n}\""), "got:\n{}", md);
    assert!(md.contains("+        fail with \"handle missing status\""), "got:\n{}", md);
    assert!(md.contains("-    let items = repeat (0) times (3)"));
    assert!(md.contains("+    let items = repeat (1) times (3)"));
}

#[test]
fn folds_moved_blocks_summarizes_deleted_files_and_supports_review_focus_filters() {
    let before_cols = r#"
export const COLUMNS = [
    {
        key: "alpha",
        label: "ALPHA",
        defaultVisible: true,
        cell: (r: Row) => r.alpha,
        exportValue: (r: Row) => r.alpha,
    },
    {
        key: "beta",
        label: "BETA",
        defaultVisible: true,
        cell: (r: Row) => r.beta,
        exportValue: (r: Row) => r.beta,
    },
    {
        key: "gamma",
        label: "GAMMA",
        defaultVisible: false,
        cell: (r: Row) => r.gamma,
        exportValue: (r: Row) => r.gamma,
    },
];
"#;
    let after_cols = r#"
export const COLUMNS = [
    {
        key: "gamma",
        label: "GAMMA",
        defaultVisible: true,
        cell: (r: Row) => r.gamma,
        exportValue: (r: Row) => r.gamma,
    },
    {
        key: "alpha",
        label: "ALPHA",
        defaultVisible: true,
        cell: (r: Row) => r.alpha,
        exportValue: (r: Row) => r.alpha,
    },
    {
        key: "beta",
        label: "BETA",
        defaultVisible: true,
        cell: (r: Row) => r.beta,
        exportValue: (r: Row) => r.beta,
    },
];
"#;
    let moved_diff = diff_clarity_sources(
        "src/constants/columns.tsx",
        SourceLanguage::TypeScript,
        before_cols,
        after_cols,
        DiffKind::Modified,
        2,
    );
    // Moved block with an edit (gamma: false -> true) MUST stay visible in full — never folded!
    assert_eq!(
        moved_diff.moved_lines, 0,
        "edited moved blocks must be shown in full instead of folding away context"
    );
    assert_eq!(
        moved_diff.added_lines, moved_diff.full_added_lines,
        "edited moved block should preserve all added lines"
    );

    // Pure verbatim unchanged move (gamma moved without edits) SHOULD still fold cleanly!
    let after_verbatim_move = before_cols
        .replace("defaultVisible: false", "defaultVisible: true");
    let before_verbatim_move = r#"
export const COLUMNS = [
    {
        key: "alpha",
        label: "ALPHA",
        defaultVisible: true,
        cell: (r: Row) => r.alpha,
        exportValue: (r: Row) => r.alpha,
    },
    {
        key: "beta",
        label: "BETA",
        defaultVisible: true,
        cell: (r: Row) => r.beta,
        exportValue: (r: Row) => r.beta,
    },
    {
        key: "gamma",
        label: "GAMMA",
        defaultVisible: true,
        cell: (r: Row) => r.gamma,
        exportValue: (r: Row) => r.gamma,
    },
];
"#;
    let _ = after_verbatim_move;
    let after_verbatim = r#"
export const COLUMNS = [
    {
        key: "gamma",
        label: "GAMMA",
        defaultVisible: true,
        cell: (r: Row) => r.gamma,
        exportValue: (r: Row) => r.gamma,
    },
    {
        key: "alpha",
        label: "ALPHA",
        defaultVisible: true,
        cell: (r: Row) => r.alpha,
        exportValue: (r: Row) => r.alpha,
    },
    {
        key: "beta",
        label: "BETA",
        defaultVisible: true,
        cell: (r: Row) => r.beta,
        exportValue: (r: Row) => r.beta,
    },
];
"#;
    let verbatim_move_diff = diff_clarity_sources(
        "src/constants/columns.tsx",
        SourceLanguage::TypeScript,
        before_verbatim_move,
        after_verbatim,
        DiffKind::Modified,
        2,
    );
    assert!(
        verbatim_move_diff.moved_lines > 0,
        "100% verbatim unchanged relocated block should fold cleanly"
    );

    let deleted_src = r#"
export interface LegacyItem {
    id: string;
    total: number;
}
export function computeLegacy(items: LegacyItem[]): number {
    let sum = 0;
    for (const item of items) {
        if (item.total > 0) {
            sum += item.total;
        }
    }
    return sum;
}
export function formatLegacy(items: LegacyItem[]): string {
    return String(computeLegacy(items));
}
"#;
    let deleted_diff = diff_clarity_sources(
        "src/legacy/old.service.ts",
        SourceLanguage::TypeScript,
        deleted_src,
        "",
        DiffKind::Deleted,
        2,
    );
    // Deleted files MUST show all removed code in full while keeping a plain-English summary!
    assert!(deleted_diff.deleted_summary.is_none(), "deleted file must not hide code behind a summary hunk");
    assert_eq!(deleted_diff.removed_lines, deleted_diff.full_removed_lines, "deleted file must show every removed line");
    assert!(deleted_diff.full_removed_lines >= 12, "deleted file preserves all deleted lines");
    assert!(
        deleted_diff.explanation.summary.contains("Deleted entire file"),
        "deleted file still explains what was removed: {}",
        deleted_diff.explanation.summary
    );

    let test_diff = diff_clarity_sources(
        "src/constants/columns.test.ts",
        SourceLanguage::TypeScript,
        "it('old', () => { expect(1).toBe(1); });",
        "it('new', () => { expect(2).toBe(2); });",
        DiffKind::Modified,
        2,
    );

    let all_md = render_diff_reviews(
        &[verbatim_move_diff.clone(), test_diff.clone(), deleted_diff.clone()],
        &ReviewOptions {
            format: ReviewFormat::Markdown,
            ..Default::default()
        },
    );
    assert!(all_md.contains("| Group | File | Status | What Changed |"), "got:\n{}", all_md);
    assert!(all_md.contains("Reordered 1 block in COLUMNS (~5 lines moved)."), "got:\n{}", all_md);
    assert!(all_md.contains("Updated test (\"old\" -> \"new\")"), "got:\n{}", all_md);
    assert!(all_md.contains("moved"), "got:\n{}", all_md);
    assert!(all_md.contains("Deleted entire file"), "got:\n{}", all_md);
    assert!(all_md.contains("-public record LegacyItem"), "deleted file diff must render full removed code:\n{}", all_md);

    let prod_only_txt = render_diff_reviews(
        &[verbatim_move_diff.clone(), test_diff.clone(), deleted_diff.clone()],
        &ReviewOptions {
            format: ReviewFormat::Text,
            prod_only: true,
            ..Default::default()
        },
    );
    assert!(!prod_only_txt.contains("columns.test.ts"), "prod_only must omit test files:\n{}", prod_only_txt);

    let full_txt = render_diff_reviews(
        &[deleted_diff.clone()],
        &ReviewOptions {
            format: ReviewFormat::Text,
            full: true,
            ..Default::default()
        },
    );
    assert!(full_txt.contains("- public record LegacyItem"), "--full must show raw deleted lines:\n{}", full_txt);

    let html = render_diff_reviews(
        &[verbatim_move_diff, test_diff, deleted_diff],
        &ReviewOptions {
            format: ReviewFormat::Html,
            ..Default::default()
        },
    );
    assert!(html.contains("digest-card"), "HTML should include at-a-glance digest");
    assert!(html.contains("toggle-prod-only"), "HTML should include Prod only chip");
    assert!(html.contains("toggle-hide-deleted"), "HTML should include Hide deleted chip");
    assert!(html.contains("note-row"), "HTML should render verbatim moved note rows");
}

#[test]
fn accurate_symbols_enclosing_headers_interleaved_moves_and_prod_only_deleted_specs() {
    // 1. Class field + method body edit + private helper added in the same hunk
    let jwt_before = r#"
export class JwtService {
    constructor(private readonly http: HttpService) {}

    getToken(): Observable<ITokenResponse> {
        return this.http.post();
    }
}
"#;
    let jwt_after = r#"
export class JwtService {
    constructor(private readonly http: HttpService) {}

    private cachedToken: { token: ITokenResponse; refreshAt: number } | undefined;

    getToken(): Observable<ITokenResponse> {
        if (this.cachedToken && Date.now() < this.cachedToken.refreshAt) {
            return of(this.cachedToken.token);
        }
        return this.requestToken();
    }

    private requestToken(): Observable<ITokenResponse> {
        return this.http.post();
    }
}
"#;
    let jwt_diff = diff_clarity_sources(
        "services/billing/jwt.service.ts",
        SourceLanguage::TypeScript,
        jwt_before,
        jwt_after,
        DiffKind::Modified,
        3,
    );
    assert!(
        jwt_diff.changed_symbols.contains(&"+cachedToken".to_string())
            && jwt_diff.changed_symbols.contains(&"~getToken".to_string())
            && jwt_diff.changed_symbols.contains(&"+requestToken".to_string()),
        "jwt changed symbols should include +cachedToken, ~getToken, +requestToken, got: {:?}",
        jwt_diff.changed_symbols
    );

    // 2. Deleted symbol tagged `-` (not `~`) and top-level const kept exact
    let mapper_before = r#"
const INVOICE_STATUS_MAP: Record<string, string> = {
    DRAFT: "draft",
    OPEN: "issued",
};

export function mapInvoice(status: string): string {
    return INVOICE_STATUS_MAP[status] ?? "issued";
}
"#;
    let mapper_after = r#"
const BILLING_STATE_BY_TRIDENS_STATUS: Record<string, string> = {
    DRAFT: "draft",
    OPEN: "open",
};

export function mapInvoice(status: string): string {
    return BILLING_STATE_BY_TRIDENS_STATUS[status] ?? "open";
}
"#;
    let mapper_diff = diff_clarity_sources(
        "services/billing/tridens.mapper.ts",
        SourceLanguage::TypeScript,
        mapper_before,
        mapper_after,
        DiffKind::Modified,
        3,
    );
    assert!(
        mapper_diff.changed_symbols.contains(&"-INVOICE_STATUS_MAP".to_string()),
        "deleted constant must be tagged `-`, got: {:?}",
        mapper_diff.changed_symbols
    );
    assert!(
        mapper_diff.changed_symbols.contains(&"+BILLING_STATE_BY_TRIDENS_STATUS".to_string()),
        "added constant must be tagged `+`, got: {:?}",
        mapper_diff.changed_symbols
    );

    // 3. Single-line helper `blank` above `TRANSACTION_COLUMNS` must not leak into hunk headers
    //    or symbols; interleaved moved `tax` & `discount` sharing `defaultVisible: true` must both fold!
    let cols_before = r#"
function blank(value?: string): string {
    return value ?? "";
}

export const TRANSACTION_COLUMNS = [
    {
        key: "discount",
        labelKey: "DISCOUNT",
        defaultVisible: true,
        cell: (cdr: Cdr) => formatAmount(cdr.discount),
        exportValue: (cdr: Cdr) => formatAmount(cdr.discount),
    },
    {
        key: "discountRate",
        labelKey: "DISCOUNT_PERCENT",
        defaultVisible: false,
        cell: (cdr: Cdr) => blank(cdr.discountRate),
        exportValue: (cdr: Cdr) => blank(cdr.discountRate),
    },
    {
        key: "tax",
        labelKey: "TAX",
        defaultVisible: true,
        cell: (cdr: Cdr) => dash(cdr.tax ? formatAmount(cdr.tax) : undefined),
        exportValue: (cdr: Cdr) => formatAmount(cdr.tax),
    },
    {
        key: "taxRate",
        labelKey: "VAT_PERCENT",
        defaultVisible: false,
        cell: (cdr: Cdr) => blank(cdr.taxRate),
        exportValue: (cdr: Cdr) => blank(cdr.taxRate),
    },
    {
        key: "total",
        labelKey: "TOTAL",
        defaultVisible: true,
        cell: (cdr: Cdr) => formatAmount(cdr.total),
        exportValue: (cdr: Cdr) => formatAmount(cdr.total),
    },
];
"#;
    let cols_after = r#"
function blank(value?: string): string {
    return value ?? "";
}

export const TRANSACTION_COLUMNS = [
    {
        key: "discountRate",
        labelKey: "DISCOUNT_PERCENT",
        defaultVisible: true,
        cell: (cdr: Cdr) => blank(cdr.discountRate),
        exportValue: (cdr: Cdr) => blank(cdr.discountRate),
    },
    {
        key: "discount",
        labelKey: "DISCOUNT",
        defaultVisible: true,
        cell: (cdr: Cdr) => formatAmount(cdr.discount),
        exportValue: (cdr: Cdr) => formatAmount(cdr.discount),
    },
    {
        key: "taxRate",
        labelKey: "VAT_PERCENT",
        defaultVisible: true,
        cell: (cdr: Cdr) => blank(cdr.taxRate),
        exportValue: (cdr: Cdr) => blank(cdr.taxRate),
    },
    {
        key: "tax",
        labelKey: "TAX",
        defaultVisible: true,
        cell: (cdr: Cdr) => dash(cdr.tax ? formatAmount(cdr.tax) : undefined),
        exportValue: (cdr: Cdr) => formatAmount(cdr.tax),
    },
    {
        key: "total",
        labelKey: "TOTAL",
        defaultVisible: true,
        cell: (cdr: Cdr) => formatAmount(cdr.total),
        exportValue: (cdr: Cdr) => formatAmount(cdr.total),
    },
];
"#;
    let cols_diff = diff_clarity_sources(
        "apps/portal/src/constants/transactionColumns.tsx",
        SourceLanguage::TypeScript,
        cols_before,
        cols_after,
        DiffKind::Modified,
        2,
    );
    assert_eq!(
        cols_diff.changed_symbols,
        vec!["~TRANSACTION_COLUMNS".to_string()],
        "enclosing constant symbol must be ~TRANSACTION_COLUMNS, never ~blank"
    );
    let cols_md = render_diff_reviews(
        &[cols_diff.clone()],
        &ReviewOptions {
            format: ReviewFormat::Markdown,
            ..Default::default()
        },
    );
    assert!(
        cols_md.contains("@@ ") && cols_md.contains("public constant TRANSACTION_COLUMNS"),
        "hunk headers must point to TRANSACTION_COLUMNS:\n{}",
        cols_md
    );
    assert!(
        !cols_md.contains("@@ -") || !cols_md.contains("function blank"),
        "hunk headers must not leak closed function blank:\n{}",
        cols_md
    );
    assert!(
        cols_md.contains("moved here: key: \"discount\"") && cols_md.contains("moved here: key: \"tax\""),
        "both interleaved moved blocks (discount and tax) must fold cleanly:\n{}",
        cols_md
    );
    assert_eq!(
        (cols_diff.added_lines, cols_diff.removed_lines),
        (2, 2),
        "only the 2 defaultVisible edits should remain after folding both moved blocks:\n{}",
        cols_md
    );

    // 4. Deleted spec omitted by `--prod-only`, and deleted/emptied headers never show `+0 / -0`
    let mut big_deleted = String::new();
    for idx in 0..25 {
        big_deleted.push_str(&format!("export function helper{}(): number {{ return {}; }}\n", idx, idx));
    }
    let deleted_spec = diff_clarity_sources(
        "services/tridens/tridens.repository.spec.ts",
        SourceLanguage::TypeScript,
        &big_deleted,
        "",
        DiffKind::Deleted,
        2,
    );
    let deleted_prod = diff_clarity_sources(
        "services/tridens/tridens.repository.ts",
        SourceLanguage::TypeScript,
        &big_deleted,
        "",
        DiffKind::Deleted,
        2,
    );
    let emptied_prod = diff_clarity_sources(
        "services/tridens/payment-sync.service.ts",
        SourceLanguage::TypeScript,
        &big_deleted,
        "export function helper0(): number { return 0; }\n",
        DiffKind::Modified,
        2,
    );

    let prod_md = render_diff_reviews(
        &[jwt_diff, deleted_spec.clone(), deleted_prod.clone(), emptied_prod.clone()],
        &ReviewOptions {
            format: ReviewFormat::Markdown,
            prod_only: true,
            ..Default::default()
        },
    );
    assert!(
        !prod_md.contains("tridens.repository.spec.ts"),
        "--prod-only must omit deleted spec files:\n{}",
        prod_md
    );
    let expected_del_hdr = format!(
        "tridens.repository.ts` (deleted, typescript -> Clarity, `+0` / `-{}`)",
        deleted_prod.full_removed_lines
    );
    assert!(
        prod_md.contains(&expected_del_hdr),
        "deleted file section header must show full removed count instead of hiding lines:\n{}",
        prod_md
    );
    assert!(
        prod_md.contains(&format!(
            "Removed almost all code from this file ({} lines removed:",
            emptied_prod.full_removed_lines
        )),
        "emptied file explanation must summarize removed code while showing full diff:\n{}",
        prod_md
    );
    assert!(
        prod_md.contains("-public function helper1() returns Integer"),
        "emptied/deleted files must render full removed code lines:\n{}",
        prod_md
    );
    assert!(
        !prod_md.contains("`+0` / `-0`"),
        "deleted/emptied files must never print +0 / -0:\n{}",
        prod_md
    );

    let all_html = render_diff_reviews(
        &[deleted_spec, deleted_prod.clone()],
        &ReviewOptions {
            format: ReviewFormat::Html,
            ..Default::default()
        },
    );
    assert!(
        all_html.contains("data-cat=\"deleted\" data-test=\"true\""),
        "HTML must tag deleted test files with data-test=true so Prod only hides them"
    );
    assert!(
        all_html.contains(&format!("-{}</span>", deleted_prod.full_removed_lines)),
        "HTML deleted file header/sidebar must display removed count instead of -0"
    );
}

#[test]
fn generates_junior_friendly_reviewer_summaries_highlights_mirrored_notes_and_html_guide() {
    // 1. Choice/enum variant diff
    let types_before = "export type InvoiceStatus = 'draft' | 'issued' | 'paid' | 'overdue' | 'void';\n";
    let types_after = "export type InvoiceStatus = 'issued' | 'due' | 'paid' | 'void';\n";
    let types_diff = diff_clarity_sources(
        "apps/portal/src/services/types.ts",
        SourceLanguage::TypeScript,
        types_before,
        types_after,
        DiffKind::Modified,
        2,
    );
    assert!(
        types_diff
            .explanation
            .summary
            .contains("Updated InvoiceStatus options: removed draft, overdue; added due"),
        "choice change should explain removed/added options in plain English:\n{}",
        types_diff.explanation.summary
    );

    // 2. Controller adding HTTP endpoints
    let ctrl_before = r#"
@Controller('payment')
export class PaymentController {
    constructor(private readonly svc: PaymentService) {}
}
"#;
    let ctrl_after = r#"
@Controller('payment')
export class PaymentController {
    constructor(private readonly svc: PaymentService) {}

    @Get('sync-issues')
    async listSyncIssues() {
        return this.svc.listSyncIssues();
    }

    @Post(':paymentId/retry')
    async retryPayment(@Param('paymentId', ParseIntPipe) paymentId: number) {
        return this.svc.retryPayment(paymentId);
    }
}
"#;
    let ctrl_diff = diff_clarity_sources(
        "services/billing-service/src/modules/payment.controller.ts",
        SourceLanguage::TypeScript,
        ctrl_before,
        ctrl_after,
        DiffKind::Modified,
        2,
    );
    assert!(
        ctrl_diff.explanation.impact_tags.contains(&"API"),
        "controller with new routes should carry API impact tag"
    );
    assert!(
        ctrl_diff
            .explanation
            .summary
            .contains("Added 2 HTTP endpoints: GET sync-issues (listSyncIssues), POST :paymentId/retry (retryPayment)"),
        "controller summary should list HTTP verbs, paths, and handlers:\n{}",
        ctrl_diff.explanation.summary
    );

    // 3. Mirrored identical diff across two services
    let jwt_before = r#"
export class JwtService {
    getToken(): string {
        return this.fetch();
    }
}
"#;
    let jwt_after = r#"
export class JwtService {
    private cachedToken?: string;

    getToken(): string {
        if (this.cachedToken) {
            return this.cachedToken;
        }
        return this.requestToken();
    }

    private requestToken(): string {
        return this.fetch();
    }
}
"#;
    let jwt_a = diff_clarity_sources(
        "services/billing-service/src/jwt.service.ts",
        SourceLanguage::TypeScript,
        jwt_before,
        jwt_after,
        DiffKind::Modified,
        2,
    );
    let jwt_b = diff_clarity_sources(
        "services/tridens-integration/src/jwt.service.ts",
        SourceLanguage::TypeScript,
        jwt_before,
        jwt_after,
        DiffKind::Modified,
        2,
    );
    assert!(
        jwt_a.explanation.summary.contains("Added private field cachedToken to JwtService"),
        "private field wording should be natural:\n{}",
        jwt_a.explanation.summary
    );
    assert!(
        jwt_a.explanation.summary.contains("added early-return guard"),
        "behavior cue should call out early-return guard:\n{}",
        jwt_a.explanation.summary
    );

    let md = render_diff_reviews(
        &[types_diff.clone(), ctrl_diff.clone(), jwt_a.clone(), jwt_b.clone()],
        &ReviewOptions {
            format: ReviewFormat::Markdown,
            ..Default::default()
        },
    );
    assert!(md.contains("### Summary for Reviewers"), "got:\n{}", md);
    assert!(md.contains("- **New API endpoints:** payment.controller.ts: GET sync-issues (listSyncIssues), POST :paymentId/retry (retryPayment)"), "got:\n{}", md);
    assert!(md.contains("- **Type option changes:** InvoiceStatus in types.ts (-draft, -overdue, +due)"), "got:\n{}", md);
    assert!(md.contains("- **Mirrored changes:** tridens-integration/…/jwt.service.ts matches billing-service/…/jwt.service.ts"), "got:\n{}", md);
    assert!(md.contains("> **What changed:** Identical change to `services/billing-service/src/jwt.service.ts`."), "got:\n{}", md);
    assert!(md.contains("Plain-English Clarity:"), "Markdown should include compact Clarity legend:\n{}", md);

    let html = render_diff_reviews(
        &[types_diff, ctrl_diff, jwt_a, jwt_b],
        &ReviewOptions {
            format: ReviewFormat::Html,
            ..Default::default()
        },
    );
    assert!(html.contains("Summary for Reviewers"), "HTML should include reviewer summary card");
    assert!(html.contains("id=\"clarity-guide\""), "HTML should include collapsible Clarity guide");
    assert!(html.contains("id=\"toggle-guide\""), "HTML toolbar should include ? Guide button");
    assert!(html.contains("class=\"file-summary\""), "HTML file cards should include What changed banner");
    assert!(html.contains("impact-api"), "HTML should render API impact tag");
    assert!(html.contains("impact-mirrored"), "HTML should render Mirrored impact tag");
    assert!(html.contains("mirror-jump"), "HTML should include jump button on mirrored files");
    assert!(html.contains("In public class PaymentController"), "HTML hunk banners should use human-readable labels");
}


#[test]
fn show_source_when_translation_loses_changes_and_explain_boundaries() {
    for format in [
        ReviewFormat::Text,
        ReviewFormat::Markdown,
        ReviewFormat::Html,
    ] {
        let render = |a, b| {
            render_diff_reviews(
                &[diff_clarity_sources(
                    "test.ts",
                    SourceLanguage::TypeScript,
                    a,
                    b,
                    DiffKind::Modified,
                    1,
                )],
                &ReviewOptions {
                    format,
                    ..Default::default()
                },
            )
        };
        let lost = render(
            "export function response() { return { discount: null }; }",
            "export function response() { return { discount: undefined }; }",
        );
        assert!(
            !lost.contains("no logic change")
                && lost.contains("discount: null")
                && lost.contains("discount: undefined")
        );
        let boundary = render(
            "export function slow(ms: number) { return ms > 200; }",
            "export function slow(ms: number) { return ms >= 200; }",
        );
        assert!(
            boundary.contains("199")
                && boundary.contains("200")
                && boundary.contains("201")
                && boundary.contains("false → true"),
            "{boundary}"
        );
    }
}

#[test]
fn review_native_clarity_and_keep_original_for_ambiguous_edits() {
    let dir = temp_dir("native");
    let before = dir.join("before.clarity");
    let after = dir.join("after.clarity");
    let code = "function gross(cents: Integer) returns Integer {\n    return cents plus 19 percent rounded to nearest\n}";
    fs::write(&before, code).unwrap();
    fs::write(&after, code.replace("19 percent", "21 percent")).unwrap();
    let diff = clarity::review::review_file_pair(&before, &after, None, 1).unwrap();
    let out = render_diff_reviews(&[diff], &ReviewOptions::default());
    assert!(out.contains("1190") && out.contains("1210"), "{out}");
    let review = |a, b| {
        render_diff_reviews(
            &[diff_clarity_sources(
                "test.ts",
                SourceLanguage::TypeScript,
                a,
                b,
                DiffKind::Modified,
                1,
            )],
            &ReviewOptions::default(),
        )
    };
    let threshold = review(
        "const slow = (e: Event) => !e.ok && e.ms > 200;",
        "const slow = (e: Event) => !e.ok && e.ms >= 300;",
    );
    assert!(
        threshold.contains("e.ms is above 200")
            && threshold.contains("e.ms is at least 300")
            && threshold.contains("299 (true → false)"),
        "{threshold}"
    );
    let mixed = review(
        "const a = null;\nconst b = 1;",
        "const a = undefined;\nconst b = 2;",
    );
    assert!(
        mixed.contains("- const a = null;")
            && mixed.contains("+ const a = undefined;")
            && mixed.contains("b = 2"),
        "{mixed}"
    );
    let compound = review(
        "function high() { return base + fee > 200; }",
        "function high() { return base + fee >= 200; }",
    );
    assert!(!compound.contains("false → true"), "{compound}");
}
