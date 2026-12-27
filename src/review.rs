//! Code review tool for TypeScript, Go, and Rust code rendered in Clarity's
//! plain-English syntax — supporting single files, directories, stdin, and
//! Git diffs (working tree, staged, or commit/PR ranges) in text, Markdown,
//! and self-contained HTML formats.

use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::migrate::{SourceLanguage, migrate_source};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReviewFormat {
    Text,
    Markdown,
    Html,
}

impl ReviewFormat {
    pub fn parse_name(raw: &str) -> Option<Self> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "text" | "txt" | "plain" => Some(Self::Text),
            "markdown" | "md" => Some(Self::Markdown),
            "html" => Some(Self::Html),
            _ => None,
        }
    }
}

#[derive(Debug, Clone)]
pub struct ReviewOptions {
    pub from: Option<SourceLanguage>,
    pub format: ReviewFormat,
    pub side_by_side: bool,
    pub color: bool,
    pub context_lines: usize,
    /// When true, show raw uncollapsed deleted files and moved blocks.
    pub full: bool,
    /// When true, omit test/spec files from diff output.
    pub prod_only: bool,
    /// When true, omit import-only hunks from diff output.
    pub hide_imports: bool,
    /// When true, formally prove semantic equivalence or find diverging inputs per function.
    pub prove: bool,
    /// Solver mode used when `prove` is enabled.
    pub solver: crate::formal::smt::SolverMode,
}

impl Default for ReviewOptions {
    fn default() -> Self {
        Self {
            from: None,
            format: ReviewFormat::Text,
            side_by_side: false,
            color: false,
            context_lines: 1,
            full: false,
            prod_only: false,
            hide_imports: false,
            prove: false,
            solver: crate::formal::smt::SolverMode::Auto,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ReviewCategory {
    Domain,
    Implementation,
    Tests,
    Deleted,
}

impl ReviewCategory {
    pub fn label(&self) -> &'static str {
        match self {
            Self::Domain => "Domain & Types",
            Self::Implementation => "Implementation",
            Self::Tests => "Tests",
            Self::Deleted => "Deleted",
        }
    }

    pub fn slug(&self) -> &'static str {
        match self {
            Self::Domain => "domain",
            Self::Implementation => "impl",
            Self::Tests => "tests",
            Self::Deleted => "deleted",
        }
    }
}

#[derive(Debug, Clone)]
pub struct FileReview {
    pub display_path: String,
    pub language: SourceLanguage,
    pub original: String,
    pub clarity: String,
    pub warnings: Vec<(usize, String)>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DiffKind {
    Added,
    Modified,
    Deleted,
    Renamed,
}

impl DiffKind {
    pub fn label(&self) -> &'static str {
        match self {
            Self::Added => "added",
            Self::Modified => "modified",
            Self::Deleted => "deleted",
            Self::Renamed => "renamed",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DiffLine {
    Context(String),
    Added(String),
    Removed(String),
    Note(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiffHunk {
    pub old_start: usize,
    pub old_count: usize,
    pub new_start: usize,
    pub new_count: usize,
    pub context_header: Option<String>,
    pub is_import_only: bool,
    pub lines: Vec<DiffLine>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChoiceChangeFact {
    pub name: String,
    pub removed: Vec<String>,
    pub added: Vec<String>,
    pub final_variants: Vec<String>,
}

#[derive(Debug, Clone, Default)]
pub struct FileChangeExplanation {
    /// One-line plain-English explanation of what changed in this file.
    pub summary: String,
    /// Short impact tags for quick scanning ("API", "Entity", "Types", "Moved", "Removed", "Tests").
    pub impact_tags: Vec<&'static str>,
    /// Added HTTP endpoints (e.g. `GET sync-issues (listSyncIssues)`).
    pub added_endpoints: Vec<String>,
    /// Removed HTTP endpoints.
    pub removed_endpoints: Vec<String>,
    /// Changed `choice` (enum/union) declarations with exact removed/added options.
    pub choice_changes: Vec<ChoiceChangeFact>,
    /// Added class/record fields grouped by owner (`("Payment", ["syncAttempts", ...])`).
    pub added_fields: Vec<(String, Vec<String>)>,
    /// Removed class/record fields grouped by owner.
    pub removed_fields: Vec<(String, Vec<String>)>,
    /// Repeated key-value flip across the file (`("defaultVisible", "false", "true", 8)`).
    pub repeated_value_flip: Option<(String, String, String, usize)>,
    /// Number of folded moved blocks in this file.
    pub moved_block_count: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DiffLanguage {
    Clarity,
    Translated(SourceLanguage),
}

impl From<SourceLanguage> for DiffLanguage {
    fn from(language: SourceLanguage) -> Self {
        Self::Translated(language)
    }
}

impl DiffLanguage {
    fn detect(path: &Path) -> Option<Self> {
        if path.extension()?.eq_ignore_ascii_case("clarity") {
            Some(Self::Clarity)
        } else {
            language_from_path(path).map(Self::Translated)
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Clarity => "clarity",
            Self::Translated(l) => l.as_str(),
        }
    }

    fn label(self) -> String {
        match self {
            Self::Clarity => "Clarity".into(),
            Self::Translated(l) => format!("{} -> Clarity", l.as_str()),
        }
    }
}

#[derive(Debug, Clone)]
pub struct FileDiffReview {
    pub display_path: String,
    pub language: DiffLanguage,
    pub kind: DiffKind,
    pub category: ReviewCategory,
    /// Compact review-ready Clarity hunks (with move-folding and deleted-file summary).
    pub hunks: Vec<DiffHunk>,
    /// Full uncollapsed Clarity hunks (used by `--full` and HTML expand).
    pub full_hunks: Vec<DiffHunk>,
    pub added_lines: usize,
    pub removed_lines: usize,
    pub full_added_lines: usize,
    pub full_removed_lines: usize,
    pub moved_lines: usize,
    pub changed_symbols: Vec<String>,
    pub deleted_summary: Option<String>,
    /// Plain-English explanation and structured impact facts for junior-friendly reviews.
    pub explanation: FileChangeExplanation,
    pub original_hunks: Vec<DiffHunk>,
    pub original_added_lines: usize,
    pub original_removed_lines: usize,
    pub warnings: Vec<(usize, String)>,
    pub before_clarity: String,
    pub after_clarity: String,
    pub semantic_proofs: Vec<crate::formal::diff::FunctionDiffProof>,
}

/// Translates a single source string into a `FileReview`.
pub fn review_source(display_path: &str, language: SourceLanguage, source: &str) -> FileReview {
    let migrated = migrate_source(language, source);
    FileReview {
        display_path: display_path.to_string(),
        language,
        original: source.to_string(),
        clarity: migrated.clarity_code,
        warnings: migrated.warnings,
    }
}

/// Translates a single file or all supported TS/Go/Rust files in a directory
/// into Clarity reviews without writing any project files.
pub fn review_path(
    path: &Path,
    from: Option<SourceLanguage>,
) -> Result<Vec<FileReview>, String> {
    if !path.exists() {
        return Err(format!("Path '{}' does not exist.", path.display()));
    }

    if path.is_file() {
        let lang = match from {
            Some(l) => l,
            None => language_from_path(path).ok_or_else(|| {
                format!(
                    "Could not detect language for '{}'. Expected .ts, .go, or .rs (or pass --from ts|go|rust).",
                    path.display()
                )
            })?,
        };
        let raw = fs::read_to_string(path)
            .map_err(|e| format!("Failed to read '{}': {}", path.display(), e))?;
        return Ok(vec![review_source(
            &path.to_string_lossy(),
            lang,
            &raw,
        )]);
    }

    let mut files = Vec::new();
    collect_reviewable_files(path, path, from, &mut files);
    files.sort_by(|a, b| a.0.cmp(&b.0));

    if files.is_empty() {
        return Err(format!(
            "No supported TypeScript (.ts), Go (.go), or Rust (.rs) files found under '{}'.",
            path.display()
        ));
    }

    let mut reviews = Vec::with_capacity(files.len());
    for (rel, lang) in files {
        let full = path.join(&rel);
        let raw = fs::read_to_string(&full)
            .map_err(|e| format!("Failed to read '{}': {}", full.display(), e))?;
        reviews.push(review_source(
            &rel.to_string_lossy().replace('\\', "/"),
            lang,
            &raw,
        ));
    }
    Ok(reviews)
}

/// Translates `before_src` and `after_src` to Clarity and computes a unified
/// line diff of the Clarity representations.
pub fn diff_clarity_sources(
    display_path: &str,
    language: impl Into<DiffLanguage>,
    before_src: &str,
    after_src: &str,
    kind: DiffKind,
    context_lines: usize,
) -> FileDiffReview {
    let language = language.into();
    let translate = |src: &str| {
        let DiffLanguage::Translated(language) = language else {
            return (src.to_owned(), vec![]);
        };
        if src.trim().is_empty() {
            return (String::new(), Vec::new());
        }
        let m = migrate_source(language, src);
        (m.clarity_code, m.warnings)
    };
    let (before_clarity, before_warnings) = translate(before_src);
    let (after_clarity, mut warnings) = translate(after_src);
    warnings.extend(
        before_warnings
            .into_iter()
            .map(|(line, msg)| (line, format!("Before this change — {msg}"))),
    );

    let old_lines: Vec<&str> = if before_clarity.is_empty() {
        Vec::new()
    } else {
        before_clarity.lines().collect()
    };
    let new_lines: Vec<&str> = if after_clarity.is_empty() {
        Vec::new()
    } else {
        after_clarity.lines().collect()
    };

    let raw_hunks = compute_unified_hunks(&old_lines, &new_lines, context_lines);
    let (full_added_lines, full_removed_lines) = count_hunk_changes(&raw_hunks);
    let category = classify_file_category(display_path, kind);
    let changed_symbols = extract_changed_symbols(&raw_hunks, &old_lines, &new_lines, kind);

    // Never hide or remove deleted/emptied code from the diff; only fold
    // 100% verbatim unchanged moved blocks in modified files.
    let (hunks, moved_lines) = if kind == DiffKind::Modified {
        fold_moved_blocks(&raw_hunks)
    } else {
        (raw_hunks.clone(), 0)
    };
    let deleted_summary: Option<String> = None;
    let removed_overview = if kind == DiffKind::Deleted {
        Some(describe_removed_file_contents(&old_lines, full_removed_lines))
    } else if kind == DiffKind::Modified
        && full_added_lines <= 3
        && full_removed_lines >= 40
        && old_lines.len() >= 40
        && full_removed_lines * 100 >= old_lines.len() * 80
    {
        Some(format!(
            "emptied: {}",
            describe_removed_file_contents(&old_lines, full_removed_lines)
        ))
    } else {
        None
    };
    let (added_lines, removed_lines) = count_hunk_changes(&hunks);
    let mut explanation = explain_file_changes(
        display_path,
        kind,
        category,
        &raw_hunks,
        &hunks,
        &old_lines,
        &new_lines,
        &changed_symbols,
        removed_overview.as_deref(),
        moved_lines,
        full_added_lines,
        full_removed_lines,
    );

    if language == DiffLanguage::Clarity {
        for rule in behavior::rule_summary(&raw_hunks) {
            explanation.summary.push(' ');
            explanation.summary.push_str(&rule);
        }
    }
    let orig_old_lines: Vec<&str> = if before_src.is_empty() {
        Vec::new()
    } else {
        before_src.lines().collect()
    };
    let orig_new_lines: Vec<&str> = if after_src.is_empty() {
        Vec::new()
    } else {
        after_src.lines().collect()
    };
    let original_hunks = compute_unified_hunks(&orig_old_lines, &orig_new_lines, context_lines);
    let (original_added_lines, original_removed_lines) = count_hunk_changes(&original_hunks);

    FileDiffReview {
        display_path: display_path.to_string(),
        language,
        kind,
        category,
        hunks,
        full_hunks: raw_hunks,
        added_lines,
        removed_lines,
        full_added_lines,
        full_removed_lines,
        moved_lines,
        changed_symbols,
        deleted_summary,
        explanation,
        original_hunks,
        original_added_lines,
        original_removed_lines,
        warnings,
        before_clarity,
        after_clarity,
        semantic_proofs: Vec::new(),
    }
}

/// Runs formal semantic diff proofs (`clarity diff --prove`) across all modified files.
pub fn prove_diff_reviews(
    diffs: &mut [FileDiffReview],
    solver: crate::formal::smt::SolverMode,
) {
    for d in diffs.iter_mut() {
        if d.kind != DiffKind::Modified
            || d.before_clarity.trim().is_empty()
            || d.after_clarity.trim().is_empty()
        {
            continue;
        }
        d.semantic_proofs = crate::formal::diff::prove_clarity_source_diff(
            &d.before_clarity,
            &d.after_clarity,
            solver,
        );
    }
}

fn count_hunk_changes(hunks: &[DiffHunk]) -> (usize, usize) {
    let mut added = 0usize;
    let mut removed = 0usize;
    for h in hunks {
        for line in &h.lines {
            match line {
                DiffLine::Added(_) => added += 1,
                DiffLine::Removed(_) => removed += 1,
                DiffLine::Context(_) | DiffLine::Note(_) => {}
            }
        }
    }
    (added, removed)
}

fn is_test_file_path(path: &str) -> bool {
    let lower = path.to_ascii_lowercase();
    lower.ends_with(".test.ts")
        || lower.ends_with(".test.tsx")
        || lower.ends_with(".spec.ts")
        || lower.ends_with(".spec.tsx")
        || lower.ends_with("_test.go")
        || lower.ends_with("_tests.rs")
        || lower.contains("/tests/")
        || lower.contains("/__tests__/")
}

fn classify_file_category(path: &str, kind: DiffKind) -> ReviewCategory {
    if kind == DiffKind::Deleted {
        return ReviewCategory::Deleted;
    }
    if is_test_file_path(path) {
        return ReviewCategory::Tests;
    }
    let lower = path.to_ascii_lowercase();
    if lower.contains("/domain/")
        || lower.contains("/dto/")
        || lower.contains("/entities/")
        || lower.contains("/models/")
        || lower.contains("/constants/")
        || lower.contains("/schemas/")
        || lower.ends_with("/types.ts")
        || lower.ends_with("/types.tsx")
        || lower.contains(".dto.")
        || lower.contains(".entity.")
        || lower.contains(".schema.")
        || lower.contains(".types.")
        || lower.contains("-policy.")
    {
        return ReviewCategory::Domain;
    }
    ReviewCategory::Implementation
}

/// Compares two files directly (e.g. `clarity diff old.rs new.rs` or via
/// `git difftool -y -x 'clarity diff'`) and renders their diff in Clarity syntax.
pub fn review_file_pair(
    old_path: &Path,
    new_path: &Path,
    from: Option<SourceLanguage>,
    context_lines: usize,
) -> Result<FileDiffReview, String> {
    let lang = match from {
        Some(l) => l.into(),
        None => DiffLanguage::detect(new_path)
            .or_else(|| DiffLanguage::detect(old_path))
            .ok_or_else(|| {
                format!(
                    "Could not detect language for '{}' / '{}'. Pass --from ts|go|rust.",
                    old_path.display(),
                    new_path.display()
                )
            })?,
    };
    let read = |path: &Path| {
        fs::read_to_string(path).map_err(|e| format!("Cannot read '{}': {e}", path.display()))
    };
    let before = read(old_path)?;
    let after = read(new_path)?;
    let kind = if before.is_empty() && !after.is_empty() {
        DiffKind::Added
    } else if !before.is_empty() && after.is_empty() {
        DiffKind::Deleted
    } else {
        DiffKind::Modified
    };
    let display = if old_path == new_path {
        new_path.to_string_lossy().into_owned()
    } else {
        format!("{} -> {}", old_path.display(), new_path.display())
    };
    Ok(diff_clarity_sources(
        &display,
        lang,
        &before,
        &after,
        kind,
        context_lines,
    ))
}

/// Inspects a Git repository's diff (working tree, `--staged`, or commit/PR range)
/// and produces Clarity-syntax unified diffs for every changed Clarity, TS, Go or Rust file.
pub fn review_git_diff(
    repo_dir: &Path,
    range: Option<&str>,
    staged: bool,
    from: Option<SourceLanguage>,
    context_lines: usize,
) -> Result<Vec<FileDiffReview>, String> {
    let top_level = run_git(repo_dir, &["rev-parse", "--show-toplevel"])?;
    let git_root = PathBuf::from(top_level.trim());

    let (before_spec, after_spec, diff_args): (GitContentSource, GitContentSource, Vec<String>) =
        if staged {
            let has_head = Command::new("git")
                .args(["rev-parse", "--verify", "HEAD"])
                .current_dir(&git_root)
                .output()
                .map(|o| o.status.success())
                .unwrap_or(false);
            let before = if has_head {
                GitContentSource::GitRef("HEAD".to_string())
            } else {
                GitContentSource::Empty
            };
            (
                before,
                GitContentSource::GitIndex,
                vec![
                    "diff".to_string(),
                    "--cached".to_string(),
                    "--name-status".to_string(),
                ],
            )
        } else if let Some(r) = range {
            if let Some((left, right)) = r.split_once("...") {
                let left_ref = if left.is_empty() { "HEAD" } else { left };
                let right_ref = if right.is_empty() { "HEAD" } else { right };
                let merge_base = run_git(&git_root, &["merge-base", left_ref, right_ref])?
                    .trim()
                    .to_string();
                (
                    GitContentSource::GitRef(merge_base),
                    GitContentSource::GitRef(right_ref.to_string()),
                    vec![
                        "diff".to_string(),
                        "--name-status".to_string(),
                        r.to_string(),
                    ],
                )
            } else if let Some((left, right)) = r.split_once("..") {
                let left_ref = if left.is_empty() { "HEAD" } else { left };
                let right_ref = if right.is_empty() { "HEAD" } else { right };
                (
                    GitContentSource::GitRef(left_ref.to_string()),
                    GitContentSource::GitRef(right_ref.to_string()),
                    vec![
                        "diff".to_string(),
                        "--name-status".to_string(),
                        r.to_string(),
                    ],
                )
            } else {
                (
                    GitContentSource::GitRef(r.to_string()),
                    GitContentSource::WorkingTree,
                    vec![
                        "diff".to_string(),
                        "--name-status".to_string(),
                        r.to_string(),
                    ],
                )
            }
        } else {
            (
                GitContentSource::GitIndex,
                GitContentSource::WorkingTree,
                vec!["diff".to_string(), "--name-status".to_string()],
            )
        };

    let arg_refs: Vec<&str> = diff_args.iter().map(String::as_str).collect();
    let status_out = run_git(&git_root, &arg_refs)?;

    let mut results = Vec::new();
    for line in status_out.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let parts: Vec<&str> = trimmed.split('\t').collect();
        if parts.len() < 2 {
            continue;
        }
        let code = parts[0];
        let (kind, old_path, new_path) = if code.starts_with('R') && parts.len() >= 3 {
            (DiffKind::Renamed, parts[1], parts[2])
        } else if code.starts_with('A') {
            (DiffKind::Added, parts[1], parts[1])
        } else if code.starts_with('D') {
            (DiffKind::Deleted, parts[1], parts[1])
        } else {
            (DiffKind::Modified, parts[1], parts[1])
        };

        let check_path = Path::new(new_path);
        let Some(lang) = DiffLanguage::detect(check_path) else {
            continue;
        };
        if let Some(filter) = from
            && DiffLanguage::from(filter) != lang
        {
            continue;
        }

        let before_src = if kind == DiffKind::Added {
            String::new()
        } else {
            read_git_content(&git_root, &before_spec, old_path)?
        };
        let after_src = if kind == DiffKind::Deleted {
            String::new()
        } else {
            read_git_content(&git_root, &after_spec, new_path)?
        };

        let display = if kind == DiffKind::Renamed {
            format!("{} -> {}", old_path, new_path)
        } else {
            new_path.to_string()
        };

        results.push(diff_clarity_sources(
            &display,
            lang,
            &before_src,
            &after_src,
            kind,
            context_lines,
        ));
    }

    // Order files for review feasibility: Domain -> Implementation -> Tests -> Deleted
    results.sort_by(|a, b| a.category.cmp(&b.category).then_with(|| a.display_path.cmp(&b.display_path)));
    Ok(results)
}

#[derive(Debug, Clone)]
enum GitContentSource {
    Empty,
    GitRef(String),
    GitIndex,
    WorkingTree,
}

fn read_git_content(
    git_root: &Path,
    source: &GitContentSource,
    rel_path: &str,
) -> Result<String, String> {
    match source {
        GitContentSource::Empty => Ok(String::new()),
        GitContentSource::GitRef(rev) => run_git(git_root, &["show", &format!("{}:{}", rev, rel_path)]),
        GitContentSource::GitIndex => run_git(git_root, &["show", &format!(":{}", rel_path)]),
        GitContentSource::WorkingTree => fs::read_to_string(git_root.join(rel_path))
            .map_err(|e| format!("Failed to read '{}': {}", rel_path, e)),
    }
}

fn run_git(dir: &Path, args: &[&str]) -> Result<String, String> {
    let output = Command::new("git")
        .args(args)
        .current_dir(dir)
        .output()
        .map_err(|e| format!("Failed to run git: {}", e))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!(
            "git {} failed: {}",
            args.join(" "),
            stderr.trim()
        ));
    }
    Ok(String::from_utf8_lossy(&output.stdout).into_owned())
}

// ============================================================================
// Pure-Rust LCS Unified Diff Engine
// ============================================================================

fn compute_unified_hunks(
    old_lines: &[&str],
    new_lines: &[&str],
    context: usize,
) -> Vec<DiffHunk> {
    let ops = patience_diff_ops(old_lines, new_lines);
    let has_changes = ops.iter().any(|op| !matches!(op, DiffOp::Equal(_, _)));
    if !has_changes {
        return Vec::new();
    }

    // Find contiguous ranges of changed op indices, expanded by `context` lines.
    let mut change_ranges: Vec<(usize, usize)> = Vec::new();
    let mut i = 0;
    while i < ops.len() {
        if !matches!(ops[i], DiffOp::Equal(_, _)) {
            let start = i.saturating_sub(context);
            let mut end = i + 1;
            while end < ops.len() && !matches!(ops[end], DiffOp::Equal(_, _)) {
                end += 1;
            }
            let expanded_end = (end + context).min(ops.len());
            if let Some(last) = change_ranges.last_mut()
                && start <= last.1
            {
                last.1 = last.1.max(expanded_end);
            } else {
                change_ranges.push((start, expanded_end));
            }
            i = end;
        } else {
            i += 1;
        }
    }

    let mut hunks = Vec::with_capacity(change_ranges.len());
    for (start, end) in change_ranges {
        let mut old_start: Option<usize> = None;
        let mut new_start: Option<usize> = None;
        let mut old_count = 0usize;
        let mut new_count = 0usize;
        let mut lines = Vec::new();

        let mut first_changed_old: Option<usize> = None;
        let mut first_changed_new: Option<usize> = None;

        for op in &ops[start..end] {
            match *op {
                DiffOp::Equal(oi, ni) => {
                    if old_start.is_none() {
                        old_start = Some(oi + 1);
                    }
                    if new_start.is_none() {
                        new_start = Some(ni + 1);
                    }
                    old_count += 1;
                    new_count += 1;
                    lines.push(DiffLine::Context(old_lines[oi].to_string()));
                }
                DiffOp::Remove(oi) => {
                    if old_start.is_none() {
                        old_start = Some(oi + 1);
                    }
                    if first_changed_old.is_none() {
                        first_changed_old = Some(oi);
                    }
                    old_count += 1;
                    lines.push(DiffLine::Removed(old_lines[oi].to_string()));
                }
                DiffOp::Add(ni) => {
                    if new_start.is_none() {
                        new_start = Some(ni + 1);
                    }
                    if first_changed_new.is_none() {
                        first_changed_new = Some(ni);
                    }
                    new_count += 1;
                    lines.push(DiffLine::Added(new_lines[ni].to_string()));
                }
            }
        }

        let is_import_only = is_hunk_import_only(&lines);
        let (final_lines, final_old_start, final_old_count, final_new_start, final_new_count) =
            if is_import_only {
                trim_import_hunk_context(&ops[start..end], old_lines, new_lines)
            } else {
                (
                    lines,
                    old_start.unwrap_or(1),
                    old_count,
                    new_start.unwrap_or(1),
                    new_count,
                )
            };

        let context_header = if is_import_only {
            Some("imports".to_string())
        } else {
            first_changed_new
                .and_then(|idx| find_enclosing_decl_header(new_lines, idx))
                .or_else(|| {
                    first_changed_old.and_then(|idx| find_enclosing_decl_header(old_lines, idx))
                })
        };

        hunks.push(DiffHunk {
            old_start: final_old_start,
            old_count: final_old_count,
            new_start: final_new_start,
            new_count: final_new_count,
            context_header,
            is_import_only,
            lines: final_lines,
        });
    }

    hunks
}

fn is_import_line(line: &str) -> bool {
    let t = line.trim();
    (t.starts_with("from ") && t.contains(" use "))
        || ((t.starts_with("public use ") || t.starts_with("pub use ")) && t.contains(" from "))
        || (t.starts_with("import ") && (t.contains(" from ") || t.starts_with("import \"") || t.starts_with("import '")))
        || t.starts_with("use ")
}

fn is_hunk_import_only(lines: &[DiffLine]) -> bool {
    let mut saw_change = false;
    for l in lines {
        match l {
            DiffLine::Added(s) | DiffLine::Removed(s) => {
                if s.trim().is_empty() {
                    continue;
                }
                saw_change = true;
                if !is_import_line(s) {
                    return false;
                }
            }
            DiffLine::Context(_) | DiffLine::Note(_) => {}
        }
    }
    saw_change
}

fn trim_import_hunk_context(
    ops: &[DiffOp],
    old_lines: &[&str],
    new_lines: &[&str],
) -> (Vec<DiffLine>, usize, usize, usize, usize) {
    let mut lines = Vec::new();
    let mut old_start: Option<usize> = None;
    let mut new_start: Option<usize> = None;
    let mut old_count = 0usize;
    let mut new_count = 0usize;

    for op in ops {
        match *op {
            DiffOp::Equal(_, _) => {}
            DiffOp::Remove(oi) => {
                if old_start.is_none() {
                    old_start = Some(oi + 1);
                }
                old_count += 1;
                lines.push(DiffLine::Removed(old_lines[oi].to_string()));
            }
            DiffOp::Add(ni) => {
                if new_start.is_none() {
                    new_start = Some(ni + 1);
                }
                new_count += 1;
                lines.push(DiffLine::Added(new_lines[ni].to_string()));
            }
        }
    }

    (
        lines,
        old_start.unwrap_or(1),
        old_count,
        new_start.unwrap_or(1),
        new_count,
    )
}

/// Counts net scope-opening delimiters (`{`, `[`, `(`) minus closing delimiters
/// (`}`, `]`, `)`) outside string literals and `//` line comments.
fn scope_delim_delta(line: &str) -> isize {
    let bytes = line.as_bytes();
    let mut delta = 0isize;
    let mut quote: Option<u8> = None;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = quote {
            if b == b'\\' && q != b'`' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if b == q {
                quote = None;
            }
        } else if matches!(b, b'"' | b'\'' | b'`') {
            quote = Some(b);
        } else if b == b'/' && bytes.get(i + 1) == Some(&b'/') {
            break;
        } else if matches!(b, b'{' | b'[' | b'(') {
            delta += 1;
        } else if matches!(b, b'}' | b']' | b')') {
            delta -= 1;
        }
        i += 1;
    }
    delta
}

/// Checks whether a source or Clarity line starts a declaration header that can
/// enclose a multi-line body (functions, methods, classes, records, choices,
/// top-level constants, suites, tests).
fn is_decl_header_line(trimmed: &str, indent: usize) -> bool {
    if trimmed.is_empty() || trimmed.starts_with("//") {
        return false;
    }
    if trimmed.starts_with("suite ")
        || trimmed.starts_with("skipped suite ")
        || trimmed.starts_with("test ")
        || trimmed.starts_with("async test ")
        || trimmed.starts_with("skipped test ")
        || trimmed.starts_with("before each")
        || trimmed.starts_with("after each")
        || trimmed.starts_with("before all")
        || trimmed.starts_with("after all")
        || trimmed.starts_with("describe(")
        || trimmed.starts_with("it(")
    {
        return true;
    }
    if indent > 4 {
        return false;
    }
    let mut rest = trimmed;
    loop {
        if let Some(next) = rest
            .strip_prefix("pub ")
            .or_else(|| rest.strip_prefix("public "))
            .or_else(|| rest.strip_prefix("private "))
            .or_else(|| rest.strip_prefix("protected "))
            .or_else(|| rest.strip_prefix("static "))
            .or_else(|| rest.strip_prefix("readonly "))
            .or_else(|| rest.strip_prefix("export "))
            .or_else(|| rest.strip_prefix("default "))
            .or_else(|| rest.strip_prefix("declare "))
            .or_else(|| rest.strip_prefix("abstract "))
            .or_else(|| rest.strip_prefix("async "))
            .or_else(|| rest.strip_prefix("stream "))
        {
            rest = next.trim_start();
        } else {
            break;
        }
    }
    if indent == 0
        && (rest.starts_with("const ")
            || rest.starts_with("constant ")
            || rest.starts_with("let "))
    {
        return true;
    }
    if indent == 4 && rest.starts_with("on create") {
        return true;
    }
    rest.starts_with("fn ")
        || rest.starts_with("to ")
        || rest.starts_with("function ")
        || rest.starts_with("func ")
        || rest.starts_with("record ")
        || rest.starts_with("choice ")
        || rest.starts_with("class ")
        || rest.starts_with("interface ")
        || rest.starts_with("type ")
        || rest.starts_with("enum ")
        || rest.starts_with("impl ")
}

fn format_decl_header_label(trimmed: &str) -> String {
    let mut clean = trimmed
        .trim_end_matches(|c: char| matches!(c, '{' | '[' | '=' | ' '))
        .trim();
    // Strip long decorator chains (`marked with Entity(), Index(...)` / `handling Post(...)`)
    // from hunk headers so class and route names stay immediately scannable.
    if clean.chars().count() > 64 {
        if let Some(idx) = clean.find(" marked with ") {
            clean = clean[..idx].trim();
        } else if let Some(idx) = clean.find(" handling ") {
            clean = clean[..idx].trim();
        }
    }
    if clean.chars().count() > 84 {
        let prefix: String = clean.chars().take(81).collect();
        format!("{}...", prefix)
    } else {
        clean.to_string()
    }
}

/// Computes the stack of truly enclosing declarations active at 0-based `target_idx`
/// (from outermost to innermost), properly popping closed `{}` / `[]` / `()` blocks
/// and never letting single-line declarations (like `fn blank(...) => ...`) leak into
/// subsequent top-level declarations.
fn enclosing_decl_stack(lines: &[&str], target_idx: usize) -> Vec<String> {
    if lines.is_empty() || target_idx == 0 {
        return Vec::new();
    }
    let limit = target_idx.min(lines.len());
    let mut depth: isize = 0;
    let mut open_decls: Vec<(String, isize)> = Vec::new();
    // Tracks a multi-line chained `const foo = z\n    .enum(...)` that has no opening `{`/`[`
    let mut pending_chain_const: Option<(String, usize)> = None;

    for raw in &lines[..limit] {
        let trimmed = raw.trim();
        let indent = raw.len() - raw.trim_start().len();

        if trimmed.is_empty() {
            if depth <= 0 {
                pending_chain_const = None;
            }
            continue;
        }
        if trimmed.starts_with("//") {
            continue;
        }

        if let Some((_, c_indent)) = &pending_chain_const
            && depth <= 0
            && indent <= *c_indent
            && !trimmed.starts_with('.')
            && !trimmed.starts_with("?.")
        {
            pending_chain_const = None;
        }

        let depth_before = depth;
        let delta = scope_delim_delta(raw);
        let depth_after = depth_before + delta;

        if is_decl_header_line(trimmed, indent) {
            let label = format_decl_header_label(trimmed);
            if delta > 0 {
                open_decls.push((label, depth_before));
                pending_chain_const = None;
            } else if indent == 0
                && depth_before == 0
                && (trimmed.starts_with("public constant ")
                    || trimmed.starts_with("constant ")
                    || trimmed.starts_with("pub const ")
                    || trimmed.starts_with("const ")
                    || trimmed.starts_with("export const "))
            {
                pending_chain_const = Some((label, indent));
            }
        }

        depth = depth_after;
        while let Some(&(_, base_d)) = open_decls.last() {
            if depth <= base_d {
                open_decls.pop();
            } else {
                break;
            }
        }
    }

    let mut stack: Vec<String> = open_decls.into_iter().map(|(h, _)| h).collect();
    if let Some((h, _)) = pending_chain_const {
        stack.push(h);
    }
    stack
}

/// Finds the innermost truly enclosing declaration header for 0-based `target_idx`.
fn find_enclosing_decl_header(lines: &[&str], target_idx: usize) -> Option<String> {
    enclosing_decl_stack(lines, target_idx).pop()
}

/// Finds the best human-readable enclosing symbol name for `Changed Symbols` at `target_idx`.
/// Prefers `suite "..."` over individual `test "..."` labels when inside a test suite.
fn find_enclosing_symbol_name(lines: &[&str], target_idx: usize) -> Option<String> {
    let stack = enclosing_decl_stack(lines, target_idx);
    for header in stack.iter().rev() {
        if let Some(sym) = extract_short_symbol_name(header, 0) {
            return Some(sym);
        }
    }
    None
}

#[derive(Debug, Clone, Copy)]
enum DiffOp {
    Equal(usize, usize),
    Remove(usize),
    Add(usize),
}

/// Patience-anchored unified diff: matches unique lines via Longest Increasing Subsequence
/// first so `}` and blank lines never match across unrelated functions, then uses LCS on
/// the small slices between anchors.
fn patience_diff_ops(old_lines: &[&str], new_lines: &[&str]) -> Vec<DiffOp> {
    let mut ops = Vec::with_capacity(old_lines.len() + new_lines.len());
    patience_diff_range(old_lines, 0, old_lines.len(), new_lines, 0, new_lines.len(), &mut ops);
    ops
}

fn patience_diff_range(
    old_lines: &[&str],
    o_start: usize,
    o_end: usize,
    new_lines: &[&str],
    n_start: usize,
    n_end: usize,
    out: &mut Vec<DiffOp>,
) {
    // 1. Peel off matching prefix
    let mut os = o_start;
    let mut ns = n_start;
    while os < o_end && ns < n_end && old_lines[os] == new_lines[ns] {
        out.push(DiffOp::Equal(os, ns));
        os += 1;
        ns += 1;
    }

    // 2. Peel off matching suffix
    let mut oe = o_end;
    let mut ne = n_end;
    let mut suffix_pairs = Vec::new();
    while oe > os && ne > ns && old_lines[oe - 1] == new_lines[ne - 1] {
        oe -= 1;
        ne -= 1;
        suffix_pairs.push((oe, ne));
    }

    // 3. Base cases
    if os == oe {
        for j in ns..ne {
            out.push(DiffOp::Add(j));
        }
    } else if ns == ne {
        for i in os..oe {
            out.push(DiffOp::Remove(i));
        }
    } else {
        // 4. Find lines that occur exactly once in old_lines[os..oe] and new_lines[ns..ne]
        let mut old_counts: HashMap<&str, (usize, usize)> = HashMap::new();
        for i in os..oe {
            let entry = old_counts.entry(old_lines[i]).or_insert((0, i));
            entry.0 += 1;
        }
        let mut new_counts: HashMap<&str, (usize, usize)> = HashMap::new();
        for j in ns..ne {
            let entry = new_counts.entry(new_lines[j]).or_insert((0, j));
            entry.0 += 1;
        }

        // Collect unique anchors ordered by their position in `old`
        let mut anchors: Vec<(usize, usize)> = Vec::new();
        for i in os..oe {
            let line = old_lines[i];
            if line.trim().is_empty() {
                continue;
            }
            if let Some(&(1, _)) = old_counts.get(line)
                && let Some(&(1, nj)) = new_counts.get(line)
            {
                anchors.push((i, nj));
            }
        }

        let lis = longest_increasing_anchors(&anchors);
        if lis.is_empty() {
            lcs_diff_range(old_lines, os, oe, new_lines, ns, ne, out);
        } else {
            let mut cur_o = os;
            let mut cur_n = ns;
            for (ao, an) in lis {
                patience_diff_range(old_lines, cur_o, ao, new_lines, cur_n, an, out);
                out.push(DiffOp::Equal(ao, an));
                cur_o = ao + 1;
                cur_n = an + 1;
            }
            patience_diff_range(old_lines, cur_o, oe, new_lines, cur_n, ne, out);
        }
    }

    for (oi, ni) in suffix_pairs.into_iter().rev() {
        out.push(DiffOp::Equal(oi, ni));
    }
}

fn longest_increasing_anchors(anchors: &[(usize, usize)]) -> Vec<(usize, usize)> {
    if anchors.is_empty() {
        return Vec::new();
    }
    let mut tails: Vec<usize> = Vec::new(); // indices into `anchors`
    let mut prev: Vec<Option<usize>> = vec![None; anchors.len()];

    for (idx, &(_, nj)) in anchors.iter().enumerate() {
        let pos = tails.partition_point(|&ti| anchors[ti].1 < nj);
        if pos > 0 {
            prev[idx] = Some(tails[pos - 1]);
        }
        if pos == tails.len() {
            tails.push(idx);
        } else {
            tails[pos] = idx;
        }
    }

    let mut result = Vec::with_capacity(tails.len());
    let mut cur = tails.last().copied();
    while let Some(idx) = cur {
        result.push(anchors[idx]);
        cur = prev[idx];
    }
    result.reverse();
    result
}

fn lcs_diff_range(
    old_lines: &[&str],
    os: usize,
    oe: usize,
    new_lines: &[&str],
    ns: usize,
    ne: usize,
    ops: &mut Vec<DiffOp>,
) {
    let old_mid = &old_lines[os..oe];
    let new_mid = &new_lines[ns..ne];
    let m = old_mid.len();
    let n = new_mid.len();

    if m == 0 {
        for j in 0..n {
            ops.push(DiffOp::Add(ns + j));
        }
    } else if n == 0 {
        for i in 0..m {
            ops.push(DiffOp::Remove(os + i));
        }
    } else if m * n > 2_000_000 {
        for i in 0..m {
            ops.push(DiffOp::Remove(os + i));
        }
        for j in 0..n {
            ops.push(DiffOp::Add(ns + j));
        }
    } else {
        let mut dp = vec![vec![0u32; n + 1]; m + 1];
        for i in (0..m).rev() {
            for j in (0..n).rev() {
                if old_mid[i] == new_mid[j] {
                    dp[i][j] = dp[i + 1][j + 1] + 1;
                } else {
                    dp[i][j] = dp[i + 1][j].max(dp[i][j + 1]);
                }
            }
        }
        let mut i = 0;
        let mut j = 0;
        while i < m && j < n {
            if old_mid[i] == new_mid[j] {
                ops.push(DiffOp::Equal(os + i, ns + j));
                i += 1;
                j += 1;
            } else if dp[i + 1][j] >= dp[i][j + 1] {
                ops.push(DiffOp::Remove(os + i));
                i += 1;
            } else {
                ops.push(DiffOp::Add(ns + j));
                j += 1;
            }
        }
        while i < m {
            ops.push(DiffOp::Remove(os + i));
            i += 1;
        }
        while j < n {
            ops.push(DiffOp::Add(ns + j));
            j += 1;
        }
    }
}

// ============================================================================
// Semantic Diff Compaction: Move-Aware Folding, Deleted Summaries & Symbols
// ============================================================================

#[derive(Debug, Clone)]
struct CandidateBlock {
    hunk_idx: usize,
    line_start: usize,
    line_end: usize, // exclusive
    lines: Vec<String>,
    norm_lines: Vec<String>,
    label: String,
    /// Standalone leading `{` line consumed from the block (non-rotated object literal).
    leading_open_brace: Option<String>,
    /// Standalone trailing `},` / `}` line consumed from the block.
    trailing_close_brace: Option<String>,
    /// Standalone trailing `{` line (rotated array-element separator after `},`).
    trailing_next_open_brace: Option<String>,
}

/// Un-interleaves replace islands inside a hunk where two unrelated multi-line blocks
/// (`>= 4` lines each, e.g. moved array elements `tax` vs `discount`) accidentally
/// shared a single boilerplate `Context` line (like `defaultVisible: true,`) right in
/// the middle, splitting both blocks into tiny 2-line fragments.
fn uninterleave_replace_islands(hunks: &[DiffHunk]) -> Vec<DiffHunk> {
    let mut out = Vec::with_capacity(hunks.len());
    for h in hunks {
        if h.is_import_only || h.lines.len() < 7 {
            out.push(h.clone());
            continue;
        }
        let mut lines = h.lines.clone();
        let mut changed = true;
        while changed {
            changed = false;
            let len = lines.len();
            for c in 2..len.saturating_sub(2) {
                let DiffLine::Context(ctx) = &lines[c] else {
                    continue;
                };
                if !is_bridgeable_boilerplate_context(ctx) {
                    continue;
                }
                // Check for `Removed+ Added+` immediately before `c`
                let mut a1_start = c;
                while a1_start > 0 && matches!(lines[a1_start - 1], DiffLine::Added(_)) {
                    a1_start -= 1;
                }
                if a1_start == c {
                    continue;
                }
                let mut r1_start = a1_start;
                while r1_start > 0 && matches!(lines[r1_start - 1], DiffLine::Removed(_)) {
                    let prev_t = diff_line_text(&lines[r1_start - 1]).trim();
                    if matches!(prev_t, "{" | "}" | "},") {
                        break;
                    }
                    r1_start -= 1;
                }
                if r1_start == a1_start {
                    continue;
                }

                // Check for `Removed+ Added+` immediately after `c`
                let mut r2_end = c + 1;
                while r2_end < len && matches!(lines[r2_end], DiffLine::Removed(_)) {
                    let t = diff_line_text(&lines[r2_end]).trim();
                    if matches!(t, "{" | "}" | "},") {
                        break;
                    }
                    r2_end += 1;
                }
                if r2_end == c + 1 {
                    continue;
                }
                let mut a2_end = r2_end;
                while a2_end < len && matches!(lines[a2_end], DiffLine::Added(_)) {
                    let t = diff_line_text(&lines[a2_end]).trim();
                    if matches!(t, "{" | "}" | "},") {
                        break;
                    }
                    a2_end += 1;
                }
                if a2_end == r2_end {
                    continue;
                }

                let old_len = (a1_start - r1_start) + 1 + (r2_end - (c + 1));
                let new_len = (c - a1_start) + 1 + (a2_end - r2_end);
                if old_len >= 4 && new_len >= 4 {
                    let ctx_text = ctx.clone();
                    let mut rebuilt = Vec::with_capacity(a2_end - r1_start + 1);
                    rebuilt.extend(lines[r1_start..a1_start].iter().cloned());
                    rebuilt.push(DiffLine::Removed(ctx_text.clone()));
                    rebuilt.extend(lines[c + 1..r2_end].iter().cloned());
                    rebuilt.extend(lines[a1_start..c].iter().cloned());
                    rebuilt.push(DiffLine::Added(ctx_text));
                    rebuilt.extend(lines[r2_end..a2_end].iter().cloned());
                    lines.splice(r1_start..a2_end, rebuilt);
                    changed = true;
                    break;
                }
            }
        }
        let mut updated = h.clone();
        updated.lines = lines;
        out.push(updated);
    }
    out
}

fn is_bridgeable_boilerplate_context(line: &str) -> bool {
    let t = line.trim();
    if t.is_empty() || matches!(t, "{" | "}" | "}," | "[" | "]" | "],") {
        return false;
    }
    if t.starts_with("key:")
        || t.starts_with("id:")
        || t.starts_with("name:")
        || is_decl_header_line(t, 0)
    {
        return false;
    }
    true
}

/// Detects multi-line blocks (`>= 4` lines, such as reordered objects, functions, or tests)
/// that were moved 100% verbatim unchanged within the same file, and folds only those
/// unchanged relocated blocks into crisp `~ moved` notes. Any moved block that contains
/// edits is always kept visible in full so reviewers see every changed line in context.
fn fold_moved_blocks(hunks: &[DiffHunk]) -> (Vec<DiffHunk>, usize) {
    let working = uninterleave_replace_islands(hunks);
    let rem_blocks = extract_candidate_blocks(&working, false);
    let add_blocks = extract_candidate_blocks(&working, true);
    if rem_blocks.is_empty() || add_blocks.is_empty() {
        return (hunks.to_vec(), 0);
    }

    let mut matched_add = vec![false; add_blocks.len()];
    // Map `(hunk_idx, line_start)` -> replacement lines
    let mut rem_replacements: HashMap<(usize, usize), (usize, Vec<DiffLine>)> = HashMap::new();
    let mut add_replacements: HashMap<(usize, usize), (usize, Vec<DiffLine>)> = HashMap::new();
    let mut moved_line_count = 0usize;

    let frame_added_block = |ab: &CandidateBlock, inner: Vec<DiffLine>| -> Vec<DiffLine> {
        let mut framed = Vec::with_capacity(inner.len() + 3);
        if let Some(open) = &ab.leading_open_brace {
            framed.push(DiffLine::Context(open.clone()));
        }
        framed.extend(inner);
        if let Some(close) = &ab.trailing_close_brace {
            framed.push(DiffLine::Context(close.clone()));
        }
        if let Some(next_open) = &ab.trailing_next_open_brace {
            framed.push(DiffLine::Context(next_open.clone()));
        }
        framed
    };

    // Fold ONLY 100% verbatim unchanged relocated blocks.
    for rb in &rem_blocks {
        if let Some((ai, ab)) = add_blocks
            .iter()
            .enumerate()
            .find(|(ai, ab)| !matched_add[*ai] && ab.norm_lines == rb.norm_lines)
        {
            matched_add[ai] = true;
            moved_line_count += rb.lines.len();
            rem_replacements.insert(
                (rb.hunk_idx, rb.line_start),
                (
                    rb.line_end,
                    vec![DiffLine::Note(format!(
                        "moved elsewhere: {} ({} lines unchanged)",
                        rb.label,
                        rb.lines.len()
                    ))],
                ),
            );
            add_replacements.insert(
                (ab.hunk_idx, ab.line_start),
                (
                    ab.line_end,
                    frame_added_block(
                        ab,
                        vec![DiffLine::Note(format!(
                            "moved here: {} ({} lines unchanged)",
                            ab.label,
                            ab.lines.len()
                        ))],
                    ),
                ),
            );
        }
    }

    if moved_line_count == 0 {
        return (hunks.to_vec(), 0);
    }

    let mut out = Vec::with_capacity(working.len());
    for (hi, h) in working.iter().enumerate() {
        let mut new_lines = Vec::with_capacity(h.lines.len());
        let mut li = 0usize;
        while li < h.lines.len() {
            if let Some((end, repl)) = rem_replacements
                .get(&(hi, li))
                .or_else(|| add_replacements.get(&(hi, li)))
            {
                new_lines.extend(repl.iter().cloned());
                li = *end;
            } else {
                new_lines.push(h.lines[li].clone());
                li += 1;
            }
        }
        let mut updated = h.clone();
        updated.lines = new_lines;
        out.push(updated);
    }

    (out, moved_line_count)
}

fn extract_candidate_blocks(hunks: &[DiffHunk], is_added: bool) -> Vec<CandidateBlock> {
    let mut blocks = Vec::new();
    for (hi, h) in hunks.iter().enumerate() {
        if h.is_import_only {
            continue;
        }
        let mut i = 0usize;
        while i < h.lines.len() {
            let matches_side = |l: &DiffLine| {
                if is_added {
                    matches!(l, DiffLine::Added(_))
                } else {
                    matches!(l, DiffLine::Removed(_))
                }
            };
            if !matches_side(&h.lines[i]) {
                i += 1;
                continue;
            }
            let run_start = i;
            while i < h.lines.len() && matches_side(&h.lines[i]) {
                i += 1;
            }
            let run_end = i;
            if run_end - run_start < 4 {
                continue;
            }

            // Split contiguous run along balanced `{ ... }` blocks AND rotated `},\n{`
            // array-element boundaries so moved object literals at the start or end of
            // an array match cleanly even when the diff shifts `{` / `},` across context!
            let mut b_start = run_start;
            let mut depth: isize = 0;
            let mut opened = false;
            for pos in run_start..run_end {
                let text = match &h.lines[pos] {
                    DiffLine::Added(s) | DiffLine::Removed(s) => s.as_str(),
                    _ => "",
                };
                if !opened && text.trim().is_empty() {
                    b_start = pos + 1;
                    continue;
                }
                let delta = brace_delta(text);
                if delta > 0 {
                    opened = true;
                }
                depth += delta;
                if opened && depth <= 0 {
                    let b_end = pos + 1;
                    if b_end - b_start >= 4 {
                        push_candidate_block(&mut blocks, hi, b_start, b_end, &h.lines[b_start..b_end]);
                        b_start = b_end;
                    }
                    depth = 0;
                    opened = false;
                }
            }
            // Emit any trailing remainder block (e.g. a rotated object body after a `},\n{`
            // boundary, or a standalone shifted run with no balanced braces).
            if run_end.saturating_sub(b_start) >= 4 {
                push_candidate_block(
                    &mut blocks,
                    hi,
                    b_start,
                    run_end,
                    &h.lines[b_start..run_end],
                );
            }
        }
    }
    blocks
}

fn diff_line_text(l: &DiffLine) -> &str {
    match l {
        DiffLine::Added(s) | DiffLine::Removed(s) | DiffLine::Context(s) | DiffLine::Note(s) => s,
    }
}

fn push_candidate_block(
    out: &mut Vec<CandidateBlock>,
    hunk_idx: usize,
    line_start: usize,
    line_end: usize,
    slice: &[DiffLine],
) {
    let mut pairs: Vec<(String, String)> = slice
        .iter()
        .filter_map(|l| match l {
            DiffLine::Added(s) | DiffLine::Removed(s) => {
                let norm = normalize_block_line(s);
                if norm.is_empty() {
                    None
                } else {
                    Some((s.clone(), norm))
                }
            }
            _ => None,
        })
        .collect();
    // Record any consumed brace-only wrapper lines so added moved blocks can keep clean
    // `{ ... },` visual boundaries instead of running into the following unchanged object.
    let mut leading_open_brace = None;
    let mut trailing_close_brace = None;
    let mut trailing_next_open_brace = None;

    while pairs.first().is_some_and(|(_, n)| n == "{" || n == "}") {
        let (raw, norm) = pairs.remove(0);
        if norm == "{" {
            leading_open_brace = Some(raw);
        }
    }
    // Check for rotated trailing `},` followed by `{` (or standalone trailing `},`)
    if pairs.len() >= 2
        && pairs[pairs.len() - 1].1 == "{"
        && pairs[pairs.len() - 2].1 == "}"
    {
        trailing_next_open_brace = Some(pairs.pop().unwrap().0);
        trailing_close_brace = Some(pairs.pop().unwrap().0);
    }
    while pairs.last().is_some_and(|(_, n)| n == "{" || n == "}") {
        let (raw, norm) = pairs.pop().unwrap();
        if norm == "}" && trailing_close_brace.is_none() {
            trailing_close_brace = Some(raw);
        }
    }
    if pairs.len() < 4 {
        return;
    }
    let (lines, norm_lines): (Vec<String>, Vec<String>) = pairs.into_iter().unzip();
    let label = derive_block_label(&norm_lines);
    out.push(CandidateBlock {
        hunk_idx,
        line_start,
        line_end,
        lines,
        norm_lines,
        label,
        leading_open_brace,
        trailing_close_brace,
        trailing_next_open_brace,
    });
}

fn normalize_block_line(s: &str) -> String {
    s.trim().trim_end_matches(',').trim().to_string()
}

fn brace_delta(line: &str) -> isize {
    let bytes = line.as_bytes();
    let mut delta = 0isize;
    let mut in_str = false;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if b == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
        } else if b == b'"' {
            in_str = true;
        } else if b == b'/' && bytes.get(i + 1) == Some(&b'/') {
            break;
        } else if b == b'{' {
            delta += 1;
        } else if b == b'}' {
            delta -= 1;
        }
        i += 1;
    }
    delta
}

fn derive_block_label(norm_lines: &[String]) -> String {
    let first = norm_lines.first().map(String::as_str).unwrap_or("");
    if first == "{" && norm_lines.len() >= 2 {
        let second = &norm_lines[1];
        let short = truncate_label(second, 56);
        return format!("{{ {}, ... }}", short);
    }
    let clean = first.trim_end_matches('{').trim();
    truncate_label(clean, 64)
}

fn truncate_label(s: &str, max: usize) -> String {
    if s.chars().count() <= max {
        s.to_string()
    } else if s.starts_with('"') && s.ends_with('"') {
        let prefix: String = s.chars().take(max.saturating_sub(4)).collect();
        format!("{}...\"", prefix)
    } else {
        let prefix: String = s.chars().take(max.saturating_sub(3)).collect();
        format!("{}...", prefix)
    }
}

fn describe_removed_file_contents(old_lines: &[&str], removed_count: usize) -> String {
    let mut decls: Vec<String> = Vec::new();
    let mut suites = 0usize;
    let mut tests = 0usize;

    for raw in old_lines {
        let t = raw.trim();
        let indent = raw.len() - raw.trim_start().len();
        if t.starts_with("suite ") {
            suites += 1;
            continue;
        }
        if t.starts_with("test ") || t.starts_with("async test ") {
            tests += 1;
            continue;
        }
        if indent <= 4
            && let Some(sym) = extract_decl_signature_label(t)
            && !decls.contains(&sym)
        {
            decls.push(sym);
        }
    }

    let mut summary_parts = Vec::new();
    if !decls.is_empty() {
        let shown: Vec<&str> = decls.iter().take(6).map(String::as_str).collect();
        let more = if decls.len() > 6 {
            format!(" (+{} more)", decls.len() - 6)
        } else {
            String::new()
        };
        summary_parts.push(format!("{}{}", shown.join(", "), more));
    }
    if suites > 0 || tests > 0 {
        summary_parts.push(format!(
            "{} suite{}, {} test{}",
            suites,
            if suites == 1 { "" } else { "s" },
            tests,
            if tests == 1 { "" } else { "s" }
        ));
    }

    if summary_parts.is_empty() {
        format!("{} Clarity lines removed", removed_count)
    } else {
        format!(
            "{} lines removed: {}",
            removed_count,
            summary_parts.join(" · ")
        )
    }
}

fn strip_decl_modifiers(mut s: &str) -> &str {
    loop {
        if let Some(next) = s
            .strip_prefix("pub ")
            .or_else(|| s.strip_prefix("public "))
            .or_else(|| s.strip_prefix("private "))
            .or_else(|| s.strip_prefix("protected "))
            .or_else(|| s.strip_prefix("static "))
            .or_else(|| s.strip_prefix("readonly "))
            .or_else(|| s.strip_prefix("async "))
            .or_else(|| s.strip_prefix("stream "))
        {
            s = next.trim_start();
        } else {
            return s;
        }
    }
}

fn extract_decl_signature_label(trimmed: &str) -> Option<String> {
    let rest = strip_decl_modifiers(trimmed);
    for (kw, kind) in [
        ("function ", "function"),
        ("fn ", "function"),
        ("record ", "record"),
        ("choice ", "choice"),
        ("class ", "class"),
        ("type ", "type"),
        ("constant ", "constant"),
        ("const ", "constant"),
    ] {
        if let Some(after) = rest.strip_prefix(kw) {
            let name = after
                .split(['(', '<', '{', '=', ':', ' '])
                .next()
                .unwrap_or("")
                .trim();
            if !name.is_empty() {
                return Some(format!("{} {}", kind, name));
            }
        }
    }
    None
}

fn upsert_direct_symbol(entries: &mut Vec<(char, String)>, tag: char, name: String) {
    if let Some(existing) = entries.iter_mut().find(|(_, n)| *n == name) {
        // If a symbol appears in both removed (`-`) and added (`+`) lines, mark it modified (`~`).
        if (existing.0 == '-' && tag == '+') || (existing.0 == '+' && tag == '-') {
            existing.0 = '~';
        }
    } else if entries.len() < 6 {
        entries.push((tag, name));
    }
}

fn upsert_enclosing_symbol(entries: &mut Vec<(char, String)>, name: String) {
    if entries.iter().any(|(_, n)| *n == name) {
        return;
    }
    if entries.len() < 6 {
        entries.push(('~', name));
    }
}

fn extract_changed_symbols(
    hunks: &[DiffHunk],
    old_lines: &[&str],
    new_lines: &[&str],
    _kind: DiffKind,
) -> Vec<String> {
    let mut entries: Vec<(char, String)> = Vec::new();

    for h in hunks {
        if h.is_import_only {
            continue;
        }
        let mut old_idx = h.old_start.saturating_sub(1);
        let mut new_idx = h.new_start.saturating_sub(1);

        for l in &h.lines {
            match l {
                DiffLine::Context(_) => {
                    old_idx += 1;
                    new_idx += 1;
                }
                DiffLine::Added(raw) => {
                    let indent = raw.len() - raw.trim_start().len();
                    if let Some(name) = extract_short_symbol_name(raw.trim(), indent) {
                        upsert_direct_symbol(&mut entries, '+', name);
                    } else if !raw.trim().is_empty()
                        && let Some(enc) = find_enclosing_symbol_name(new_lines, new_idx)
                    {
                        upsert_enclosing_symbol(&mut entries, enc);
                    }
                    new_idx += 1;
                }
                DiffLine::Removed(raw) => {
                    let indent = raw.len() - raw.trim_start().len();
                    if let Some(name) = extract_short_symbol_name(raw.trim(), indent) {
                        upsert_direct_symbol(&mut entries, '-', name);
                    } else if !raw.trim().is_empty()
                        && let Some(enc) = find_enclosing_symbol_name(old_lines, old_idx)
                    {
                        upsert_enclosing_symbol(&mut entries, enc);
                    }
                    old_idx += 1;
                }
                DiffLine::Note(_) => {}
            }
        }
    }
    entries
        .into_iter()
        .map(|(tag, name)| format!("{}{}", tag, name))
        .collect()
}

fn extract_short_symbol_name(trimmed: &str, indent: usize) -> Option<String> {
    if let Some(rest) = trimmed
        .strip_prefix("suite ")
        .or_else(|| trimmed.strip_prefix("skipped suite "))
    {
        let q = rest.trim().trim_end_matches('{').trim();
        return Some(format!("suite {}", truncate_label(q, 28)));
    }
    if indent > 4 {
        return None;
    }
    if trimmed.starts_with("on create") {
        return Some("on create".to_string());
    }
    let rest = strip_decl_modifiers(trimmed);
    for kw in [
        "function ",
        "fn ",
        "field ",
        "record ",
        "choice ",
        "class ",
        "type ",
        "constant ",
        "const ",
    ] {
        if (kw == "const " || kw == "constant ") && indent > 0 {
            continue;
        }
        if let Some(after) = rest.strip_prefix(kw) {
            let name = after
                .split(['(', '<', '{', '=', ':', ' '])
                .next()
                .unwrap_or("")
                .trim();
            if !name.is_empty() {
                return Some(name.to_string());
            }
        }
    }
    None
}

// ============================================================================
// Junior-Friendly Deterministic Diff Explainer & Walkthrough Builder
// ============================================================================

#[allow(clippy::too_many_arguments)]
fn explain_file_changes(
    display_path: &str,
    kind: DiffKind,
    category: ReviewCategory,
    raw_hunks: &[DiffHunk],
    compact_hunks: &[DiffHunk],
    old_lines: &[&str],
    new_lines: &[&str],
    changed_symbols: &[String],
    deleted_summary: Option<&str>,
    moved_lines: usize,
    _full_added_lines: usize,
    full_removed_lines: usize,
) -> FileChangeExplanation {
    let mut exp = FileChangeExplanation::default();

    // 1. Deleted or emptied files
    if kind == DiffKind::Deleted {
        exp.impact_tags.push("Removed");
        if is_test_file_path(display_path) {
            exp.impact_tags.push("Tests");
        }
        exp.summary = match deleted_summary {
            Some(del) => format!("Deleted entire file ({}).", del),
            None => format!("Deleted file ({} lines removed).", full_removed_lines),
        };
        return exp;
    }
    if let Some(del) = deleted_summary
        && let Some(rest) = del.strip_prefix("emptied: ")
    {
        exp.impact_tags.push("Removed");
        exp.summary = format!("Removed almost all code from this file ({}).", rest);
        return exp;
    }

    // 2. Formatting-only or import-only files
    if raw_hunks.is_empty() {
        exp.summary = "Source changed without a change in translated lines.".to_string();
        return exp;
    }
    if raw_hunks.iter().all(|h| h.is_import_only) {
        exp.summary = "Updated imports or exports only.".to_string();
        return exp;
    }

    // 3. Extract structured facts deterministically from the diff hunks
    let (added_eps, added_ep_fns) = extract_http_endpoints(raw_hunks, true);
    let (removed_eps, removed_ep_fns) = extract_http_endpoints(raw_hunks, false);
    exp.added_endpoints = added_eps;
    exp.removed_endpoints = removed_eps;
    exp.choice_changes = extract_choice_changes(raw_hunks, old_lines, new_lines);
    let added_or_removed_owners: Vec<String> = changed_symbols
        .iter()
        .filter_map(|s| {
            let tag = s.chars().next()?;
            if matches!(tag, '+' | '-') {
                Some(s[tag.len_utf8()..].to_string())
            } else {
                None
            }
        })
        .collect();
    let (added_fields, added_field_names) =
        extract_field_changes(raw_hunks, new_lines, true, &added_or_removed_owners);
    let (removed_fields, removed_field_names) =
        extract_field_changes(raw_hunks, old_lines, false, &added_or_removed_owners);
    exp.added_fields = added_fields;
    exp.removed_fields = removed_fields;
    exp.moved_block_count = count_moved_blocks(compact_hunks);
    let (compact_add, compact_rem) = count_hunk_changes(compact_hunks);
    exp.repeated_value_flip =
        extract_repeated_value_flip(compact_hunks, exp.moved_block_count > 0 && compact_add <= 2 && compact_rem <= 2);

    // Impact tags
    let lower_path = display_path.to_ascii_lowercase();
    if !exp.added_endpoints.is_empty() || !exp.removed_endpoints.is_empty() {
        exp.impact_tags.push("API");
    }
    if lower_path.contains("/entities/") || lower_path.contains(".entity.") {
        exp.impact_tags.push("Entity");
    } else if category == ReviewCategory::Domain || !exp.choice_changes.is_empty() {
        exp.impact_tags.push("Types");
    }
    if exp.moved_block_count > 0 {
        exp.impact_tags.push("Moved");
    }
    if category == ReviewCategory::Tests {
        exp.impact_tags.push("Tests");
    }

    // 4. Newly added files
    if kind == DiffKind::Added {
        exp.summary = summarize_added_file(display_path, category, new_lines, &exp.added_endpoints);
        return exp;
    }

    // 5. Modified / renamed files: compose up to 3–4 crisp plain-English clauses
    let mut clauses: Vec<String> = Vec::new();
    let mut mentioned_names: Vec<String> = Vec::new();

    if !exp.added_endpoints.is_empty() {
        let count = exp.added_endpoints.len();
        clauses.push(format!(
            "Added {} HTTP endpoint{}: {}",
            count,
            if count == 1 { "" } else { "s" },
            join_preview(&exp.added_endpoints, 3)
        ));
        mentioned_names.extend(added_ep_fns);
    }
    if !exp.removed_endpoints.is_empty() {
        let count = exp.removed_endpoints.len();
        clauses.push(format!(
            "Removed {} HTTP endpoint{}: {}",
            count,
            if count == 1 { "" } else { "s" },
            join_preview(&exp.removed_endpoints, 3)
        ));
        mentioned_names.extend(removed_ep_fns);
    }

    for cc in &exp.choice_changes {
        let mut parts = Vec::new();
        if !cc.removed.is_empty() {
            parts.push(format!("removed {}", cc.removed.join(", ")));
        }
        if !cc.added.is_empty() {
            parts.push(format!("added {}", cc.added.join(", ")));
        }
        let now_str = if !cc.final_variants.is_empty() && cc.final_variants.len() <= 6 {
            format!(" (now: {})", cc.final_variants.join(" | "))
        } else {
            String::new()
        };
        clauses.push(format!(
            "Updated {} options: {}{}",
            cc.name,
            parts.join("; "),
            now_str
        ));
        mentioned_names.push(cc.name.clone());
    }

    // Moved blocks + repeated scalar value flip (e.g. column reorder + defaultVisible: false -> true)
    if exp.moved_block_count > 0 {
        let owner = changed_symbols
            .first()
            .map(|s| s.trim_start_matches(['+', '-', '~']))
            .filter(|s| !s.is_empty());
        let where_in = owner.map(|o| format!(" in {}", o)).unwrap_or_default();
        if let Some(o) = owner {
            mentioned_names.push(o.to_string());
        }
        if let Some((ref key, ref old_v, ref new_v, count)) = exp.repeated_value_flip {
            let places = if count == 1 {
                String::new()
            } else {
                format!(" in {} places", count)
            };
            clauses.push(format!(
                "Reordered {} {}{} (~{} lines moved) and changed {} from {} to {}{}",
                exp.moved_block_count,
                if exp.moved_block_count == 1 { "entry" } else { "entries" },
                where_in,
                moved_lines,
                key,
                old_v,
                new_v,
                places
            ));
        } else {
            clauses.push(format!(
                "Reordered {} block{}{} (~{} lines moved)",
                exp.moved_block_count,
                if exp.moved_block_count == 1 { "" } else { "s" },
                where_in,
                moved_lines
            ));
        }
    } else if let Some((ref key, ref old_v, ref new_v, count)) = exp.repeated_value_flip {
        clauses.push(format!(
            "Changed {} from {} to {} in {} places",
            key, old_v, new_v, count
        ));
    }

    for (owner, fields) in &exp.added_fields {
        if fields.len() == 1 {
            if let Some(priv_name) = fields[0].strip_prefix("private ") {
                clauses.push(format!("Added private field {} to {}", priv_name, owner));
            } else {
                clauses.push(format!("Added field {} to {}", fields[0], owner));
            }
        } else {
            clauses.push(format!(
                "Added {} fields to {} ({})",
                fields.len(),
                owner,
                join_preview(fields, 4)
            ));
        }
        mentioned_names.push(owner.clone());
    }
    mentioned_names.extend(added_field_names);

    for (owner, fields) in &exp.removed_fields {
        if fields.len() == 1 {
            if let Some(priv_name) = fields[0].strip_prefix("private ") {
                clauses.push(format!("Removed private field {} from {}", priv_name, owner));
            } else {
                clauses.push(format!("Removed field {} from {}", fields[0], owner));
            }
        } else {
            clauses.push(format!(
                "Removed {} fields from {} ({})",
                fields.len(),
                owner,
                join_preview(fields, 4)
            ));
        }
    }
    mentioned_names.extend(removed_field_names);

    // Classify remaining symbols not already covered by endpoints/choices/fields
    let mut rem_added = Vec::new();
    let mut rem_removed = Vec::new();
    let mut rem_modified = Vec::new();
    for sym in changed_symbols {
        let Some(tag) = sym.chars().next() else {
            continue;
        };
        let name = &sym[tag.len_utf8()..];
        if mentioned_names.iter().any(|m| m == name) {
            continue;
        }
        match tag {
            '+' => rem_added.push(name.to_string()),
            '-' => rem_removed.push(name.to_string()),
            _ => rem_modified.push(name.to_string()),
        }
    }

    // Pair clean 1-for-1 symbol replacements ONLY when removed & added in the SAME hunk
    // (e.g. `-INVOICE_STATUS_MAP` -> `+BILLING_STATE_BY_TRIDENS_STATUS` or `-sleep` -> `+sleepUnlessAborted`).
    if !rem_removed.is_empty() && !rem_added.is_empty() {
        let mut paired_rem = None;
        let mut paired_add = None;
        for (ri, r) in rem_removed.iter().enumerate() {
            if r.starts_with("suite ") {
                continue;
            }
            let r_const = is_upper_constant_name(r);
            let r_type = r.chars().next().is_some_and(|c| c.is_ascii_uppercase()) && !r_const;
            for (ai, a) in rem_added.iter().enumerate() {
                if a.starts_with("suite ") {
                    continue;
                }
                let a_const = is_upper_constant_name(a);
                let a_type = a.chars().next().is_some_and(|c| c.is_ascii_uppercase()) && !a_const;
                if r_const == a_const && r_type == a_type && symbols_share_hunk(raw_hunks, r, a) {
                    paired_rem = Some(ri);
                    paired_add = Some(ai);
                    break;
                }
            }
            if paired_rem.is_some() {
                break;
            }
        }
        if let (Some(ri), Some(ai)) = (paired_rem, paired_add) {
            let old_s = rem_removed.remove(ri);
            let new_s = rem_added.remove(ai);
            clauses.push(format!("Replaced {} with {}", old_s, new_s));
        }
    }

    if !rem_added.is_empty() {
        let labeled: Vec<String> = rem_added
            .iter()
            .map(|n| annotate_symbol_visibility(n, raw_hunks, true))
            .collect();
        clauses.push(format!("Added {}", join_preview(&labeled, 4)));
    }
    if !rem_removed.is_empty() {
        clauses.push(format!("Removed {}", join_preview(&rem_removed, 4)));
    }
    if !rem_modified.is_empty() {
        let cue = if rem_modified.len() == 1 && category == ReviewCategory::Implementation {
            detect_behavior_cue(raw_hunks)
        } else {
            None
        };
        if let Some(c) = cue {
            clauses.push(format!("Updated {} ({})", rem_modified[0], c));
        } else {
            clauses.push(format!("Updated {}", join_preview(&rem_modified, 4)));
        }
    }

    exp.summary = if clauses.is_empty() {
        if category == ReviewCategory::Tests {
            summarize_standalone_test_changes(raw_hunks)
        } else {
            "Updated helper logic.".to_string()
        }
    } else {
        let mut s = clauses.join("; ");
        if !s.ends_with('.') {
            s.push('.');
        }
        s
    };
    exp
}

fn symbols_share_hunk(hunks: &[DiffHunk], removed_sym: &str, added_sym: &str) -> bool {
    for h in hunks {
        let mut has_rem = false;
        let mut has_add = false;
        for l in &h.lines {
            match l {
                DiffLine::Removed(raw) => {
                    let indent = raw.len() - raw.trim_start().len();
                    if extract_short_symbol_name(raw.trim(), indent).as_deref() == Some(removed_sym) {
                        has_rem = true;
                    }
                }
                DiffLine::Added(raw) => {
                    let indent = raw.len() - raw.trim_start().len();
                    if extract_short_symbol_name(raw.trim(), indent).as_deref() == Some(added_sym) {
                        has_add = true;
                    }
                }
                _ => {}
            }
        }
        if has_rem && has_add {
            return true;
        }
    }
    false
}

fn summarize_standalone_test_changes(hunks: &[DiffHunk]) -> String {
    let mut added_tests = Vec::new();
    let mut removed_tests = Vec::new();
    for h in hunks {
        for l in &h.lines {
            let (is_add, s) = match l {
                DiffLine::Added(s) => (true, s.trim()),
                DiffLine::Removed(s) => (false, s.trim()),
                _ => continue,
            };
            let rest = s
                .strip_prefix("async test ")
                .or_else(|| s.strip_prefix("test "))
                .or_else(|| s.strip_prefix("skipped test "));
            if let Some(after) = rest {
                let title = after.trim_end_matches('{').trim();
                if !title.is_empty() {
                    let label = truncate_label(title, 36);
                    if is_add {
                        if !added_tests.contains(&label) {
                            added_tests.push(label);
                        }
                    } else if !removed_tests.contains(&label) {
                        removed_tests.push(label);
                    }
                }
            }
        }
    }
    if removed_tests.len() == 1 && added_tests.len() == 1 && removed_tests[0] != added_tests[0] {
        return format!("Updated test ({} -> {}).", removed_tests[0], added_tests[0]);
    }
    if !added_tests.is_empty() && removed_tests.is_empty() {
        return format!("Added test {}.", join_preview(&added_tests, 3));
    }
    if !removed_tests.is_empty() && added_tests.is_empty() {
        return format!("Removed test {}.", join_preview(&removed_tests, 3));
    }
    "Updated test cases.".to_string()
}

fn is_upper_constant_name(name: &str) -> bool {
    name.len() >= 2
        && name.chars().any(|c| c.is_ascii_uppercase())
        && name
            .chars()
            .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_')
}

fn annotate_symbol_visibility(name: &str, hunks: &[DiffHunk], is_added: bool) -> String {
    for h in hunks {
        for l in &h.lines {
            let text = match (is_added, l) {
                (true, DiffLine::Added(s)) | (false, DiffLine::Removed(s)) => s.trim(),
                _ => continue,
            };
            if let Some(after) = text
                .strip_prefix("private function ")
                .or_else(|| text.strip_prefix("private fn "))
                && after.starts_with(name)
            {
                return format!("private helper {}", name);
            }
            if let Some(after) = text
                .strip_prefix("private async function ")
                .or_else(|| text.strip_prefix("private async fn "))
                && after.starts_with(name)
            {
                return format!("private async helper {}", name);
            }
        }
    }
    name.to_string()
}

fn summarize_added_file(
    _display_path: &str,
    category: ReviewCategory,
    new_lines: &[&str],
    added_endpoints: &[String],
) -> String {
    if !added_endpoints.is_empty() {
        let count = added_endpoints.len();
        return format!(
            "New file adding {} HTTP endpoint{}: {}.",
            count,
            if count == 1 { "" } else { "s" },
            join_preview(added_endpoints, 3)
        );
    }

    let mut suites = 0usize;
    let mut tests = 0usize;
    let mut types = 0usize;
    let mut fns = 0usize;
    let mut consts = 0usize;
    let mut classes = 0usize;
    let mut names: Vec<String> = Vec::new();

    for raw in new_lines {
        let t = raw.trim();
        let indent = raw.len() - raw.trim_start().len();
        if t.starts_with("suite ") {
            suites += 1;
            continue;
        }
        if t.starts_with("test ") || t.starts_with("async test ") {
            tests += 1;
            continue;
        }
        if indent > 4 {
            continue;
        }
        let rest = strip_decl_modifiers(t);
        let kind_and_after = if let Some(a) = rest.strip_prefix("record ") {
            types += 1;
            Some(a)
        } else if let Some(a) = rest.strip_prefix("choice ") {
            types += 1;
            Some(a)
        } else if let Some(a) = rest.strip_prefix("type ") {
            types += 1;
            Some(a)
        } else if let Some(a) = rest.strip_prefix("class ") {
            classes += 1;
            Some(a)
        } else if indent == 0
            && let Some(a) = rest
                .strip_prefix("constant ")
                .or_else(|| rest.strip_prefix("const "))
        {
            consts += 1;
            Some(a)
        } else if let Some(a) = rest
            .strip_prefix("function ")
            .or_else(|| rest.strip_prefix("fn "))
        {
            fns += 1;
            Some(a)
        } else {
            None
        };
        if let Some(after) = kind_and_after {
            let name = after
                .split(['(', '<', '{', '=', ':', ' '])
                .next()
                .unwrap_or("")
                .trim();
            if !name.is_empty() && !names.iter().any(|n| n == name) {
                names.push(name.to_string());
            }
        }
    }

    if category == ReviewCategory::Tests && (suites > 0 || tests > 0) {
        return format!(
            "New test file with {} suite{} and {} test{}.",
            suites,
            if suites == 1 { "" } else { "s" },
            tests,
            if tests == 1 { "" } else { "s" }
        );
    }

    let mut counts = Vec::new();
    if classes > 0 {
        counts.push(format!("{} class{}", classes, if classes == 1 { "" } else { "es" }));
    }
    if types > 0 {
        counts.push(format!("{} type{}", types, if types == 1 { "" } else { "s" }));
    }
    if consts > 0 {
        counts.push(format!("{} constant{}", consts, if consts == 1 { "" } else { "s" }));
    }
    if fns > 0 {
        counts.push(format!("{} function{}", fns, if fns == 1 { "" } else { "s" }));
    }
    if counts.is_empty() {
        return format!("New file ({} lines).", new_lines.len());
    }
    if names.is_empty() {
        format!("New file defining {}.", counts.join(", "))
    } else {
        format!(
            "New file defining {} ({}).",
            counts.join(", "),
            join_preview(&names, 4)
        )
    }
}

fn extract_http_endpoints(hunks: &[DiffHunk], is_added: bool) -> (Vec<String>, Vec<String>) {
    let mut endpoints = Vec::new();
    let mut fn_names = Vec::new();
    for h in hunks {
        for (i, l) in h.lines.iter().enumerate() {
            let raw = match (is_added, l) {
                (true, DiffLine::Added(s)) | (false, DiffLine::Removed(s)) => s.trim(),
                _ => continue,
            };
            let (decs, fn_name) = if let Some(after) = raw.strip_prefix("handling ") {
                // Decorator placed cleanly above the method declaration: scan ahead for the method name.
                let mut found_fn = String::new();
                for next_line in &h.lines[i + 1..] {
                    let next_raw = match (is_added, next_line) {
                        (true, DiffLine::Added(s))
                        | (false, DiffLine::Removed(s))
                        | (_, DiffLine::Context(s)) => s.trim(),
                        _ => continue,
                    };
                    if next_raw.is_empty()
                        || next_raw.starts_with("handling ")
                        || next_raw.starts_with("marked with ")
                    {
                        continue;
                    }
                    if let Some(name) = extract_short_symbol_name(next_raw, 0) {
                        found_fn = name;
                    }
                    break;
                }
                (after, found_fn)
            } else if let Some(h_pos) = raw.find(" handling ") {
                let decs = &raw[h_pos + " handling ".len()..];
                let fn_name = extract_short_symbol_name(raw, 0).unwrap_or_default();
                (decs, fn_name)
            } else {
                continue;
            };
            for (dec, verb) in [
                ("Get(", "GET"),
                ("Post(", "POST"),
                ("Put(", "PUT"),
                ("Patch(", "PATCH"),
                ("Delete(", "DELETE"),
            ] {
                if let Some(d_pos) = decs.find(dec) {
                    let after = &decs[d_pos + dec.len()..];
                    let path = after
                        .split(')')
                        .next()
                        .unwrap_or("")
                        .trim()
                        .trim_matches(['\'', '"']);
                    let route = if path.is_empty() {
                        verb.to_string()
                    } else {
                        format!("{} {}", verb, path)
                    };
                    let label = if fn_name.is_empty() {
                        route
                    } else {
                        format!("{} ({})", route, fn_name)
                    };
                    if !endpoints.contains(&label) {
                        endpoints.push(label);
                    }
                    if !fn_name.is_empty() && !fn_names.contains(&fn_name) {
                        fn_names.push(fn_name.clone());
                    }
                }
            }
        }
    }
    (endpoints, fn_names)
}

fn extract_choice_changes(
    hunks: &[DiffHunk],
    old_lines: &[&str],
    new_lines: &[&str],
) -> Vec<ChoiceChangeFact> {
    let mut removed_choices: Vec<(String, Vec<String>)> = Vec::new();
    let mut added_choices: Vec<(String, Vec<String>)> = Vec::new();

    let parse_inline_choice = |line: &str| -> Option<(String, Vec<String>)> {
        let rest = strip_decl_modifiers(line.trim());
        let after = rest.strip_prefix("choice ")?;
        let (name_part, rhs) = after.split_once('=')?;
        let name = name_part.split(['<', ' ']).next()?.trim().to_string();
        if name.is_empty() {
            return None;
        }
        let vars: Vec<String> = rhs
            .split('|')
            .map(|v| v.trim().to_string())
            .filter(|v| !v.is_empty())
            .collect();
        if vars.len() >= 2 {
            Some((name, vars))
        } else {
            None
        }
    };

    // Track multi-line `choice Name { ... }` variant changes as well.
    let mut ml_order: Vec<String> = Vec::new();
    let mut ml_removed: HashMap<String, Vec<String>> = HashMap::new();
    let mut ml_added: HashMap<String, Vec<String>> = HashMap::new();

    let extract_choice_owner = |lines: &[&str], idx: usize| -> Option<String> {
        let stack = enclosing_decl_stack(lines, idx);
        let top = stack.last()?;
        let rest = strip_decl_modifiers(top);
        let after = rest.strip_prefix("choice ")?;
        let name = after
            .split(['(', '<', '{', '=', ':', ' '])
            .next()?
            .trim();
        if name.is_empty() {
            None
        } else {
            Some(name.to_string())
        }
    };

    let parse_variant_line = |raw: &str| -> Option<String> {
        let indent = raw.len() - raw.trim_start().len();
        if indent != 4 {
            return None;
        }
        let t = raw.trim();
        if t.is_empty() || t.starts_with("//") || matches!(t, "{" | "}") {
            return None;
        }
        let v = t.split(['(', ' ']).next()?.trim();
        if !v.is_empty() && v.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
            Some(v.to_string())
        } else {
            None
        }
    };

    for h in hunks {
        if h.is_import_only {
            continue;
        }
        let mut old_idx = h.old_start.saturating_sub(1);
        let mut new_idx = h.new_start.saturating_sub(1);
        for l in &h.lines {
            match l {
                DiffLine::Context(_) => {
                    old_idx += 1;
                    new_idx += 1;
                }
                DiffLine::Removed(s) => {
                    if let Some(pair) = parse_inline_choice(s) {
                        removed_choices.push(pair);
                    } else if let Some(var_name) = parse_variant_line(s)
                        && let Some(owner) = extract_choice_owner(old_lines, old_idx)
                    {
                        if !ml_order.contains(&owner) {
                            ml_order.push(owner.clone());
                        }
                        let entry = ml_removed.entry(owner).or_default();
                        if !entry.contains(&var_name) {
                            entry.push(var_name);
                        }
                    }
                    old_idx += 1;
                }
                DiffLine::Added(s) => {
                    if let Some(pair) = parse_inline_choice(s) {
                        added_choices.push(pair);
                    } else if let Some(var_name) = parse_variant_line(s)
                        && let Some(owner) = extract_choice_owner(new_lines, new_idx)
                    {
                        if !ml_order.contains(&owner) {
                            ml_order.push(owner.clone());
                        }
                        let entry = ml_added.entry(owner).or_default();
                        if !entry.contains(&var_name) {
                            entry.push(var_name);
                        }
                    }
                    new_idx += 1;
                }
                DiffLine::Note(_) => {}
            }
        }
    }

    let mut out = Vec::new();
    for (name, old_vars) in &removed_choices {
        if let Some((_, new_vars)) = added_choices.iter().find(|(n, _)| n == name) {
            let removed: Vec<String> = old_vars
                .iter()
                .filter(|v| !new_vars.contains(v))
                .cloned()
                .collect();
            let added: Vec<String> = new_vars
                .iter()
                .filter(|v| !old_vars.contains(v))
                .cloned()
                .collect();
            if !removed.is_empty() || !added.is_empty() {
                out.push(ChoiceChangeFact {
                    name: name.clone(),
                    removed,
                    added,
                    final_variants: new_vars.clone(),
                });
            }
        }
    }

    for name in ml_order {
        if out.iter().any(|c| c.name == name) {
            continue;
        }
        let old_vars = collect_multiline_choice_variants(old_lines, &name);
        let new_vars = collect_multiline_choice_variants(new_lines, &name);
        if old_vars.is_empty() || new_vars.is_empty() {
            continue;
        }
        let rem_raw = ml_removed.remove(&name).unwrap_or_default();
        let add_raw = ml_added.remove(&name).unwrap_or_default();
        let removed: Vec<String> = rem_raw
            .into_iter()
            .filter(|v| !new_vars.contains(v))
            .collect();
        let added: Vec<String> = add_raw
            .into_iter()
            .filter(|v| !old_vars.contains(v))
            .collect();
        if !removed.is_empty() || !added.is_empty() {
            out.push(ChoiceChangeFact {
                name,
                removed,
                added,
                final_variants: new_vars,
            });
        }
    }
    out
}

fn collect_multiline_choice_variants(lines: &[&str], choice_name: &str) -> Vec<String> {
    let mut vars = Vec::new();
    let mut i = 0usize;
    while i < lines.len() {
        let t = lines[i].trim();
        let rest = strip_decl_modifiers(t);
        if let Some(after) = rest.strip_prefix("choice ") {
            let found = after
                .split(['(', '<', '{', '=', ':', ' '])
                .next()
                .unwrap_or("")
                .trim();
            if found == choice_name && t.ends_with('{') {
                i += 1;
                while i < lines.len() {
                    let lt = lines[i].trim();
                    if lt == "}" {
                        return vars;
                    }
                    if !lt.is_empty() && !lt.starts_with("//") {
                        let v = lt.split(['(', ' ']).next().unwrap_or("").trim();
                        if !v.is_empty()
                            && v.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                        {
                            vars.push(v.to_string());
                        }
                    }
                    i += 1;
                }
                return vars;
            }
        }
        i += 1;
    }
    vars
}

fn extract_field_changes(
    hunks: &[DiffHunk],
    file_lines: &[&str],
    is_added: bool,
    skip_owners: &[String],
) -> (Vec<(String, Vec<String>)>, Vec<String>) {
    let mut grouped: Vec<(String, Vec<String>)> = Vec::new();
    let mut raw_field_names: Vec<String> = Vec::new();

    for h in hunks {
        if h.is_import_only {
            continue;
        }
        let mut old_idx = h.old_start.saturating_sub(1);
        let mut new_idx = h.new_start.saturating_sub(1);

        for l in &h.lines {
            match l {
                DiffLine::Context(_) => {
                    old_idx += 1;
                    new_idx += 1;
                }
                DiffLine::Added(raw) => {
                    if is_added {
                        record_field_line(
                            raw,
                            file_lines,
                            new_idx,
                            skip_owners,
                            &mut grouped,
                            &mut raw_field_names,
                        );
                    }
                    new_idx += 1;
                }
                DiffLine::Removed(raw) => {
                    if !is_added {
                        record_field_line(
                            raw,
                            file_lines,
                            old_idx,
                            skip_owners,
                            &mut grouped,
                            &mut raw_field_names,
                        );
                    }
                    old_idx += 1;
                }
                DiffLine::Note(_) => {}
            }
        }
    }
    (grouped, raw_field_names)
}

fn record_field_line(
    raw: &str,
    file_lines: &[&str],
    line_idx: usize,
    skip_owners: &[String],
    grouped: &mut Vec<(String, Vec<String>)>,
    raw_names: &mut Vec<String>,
) {
    let indent = raw.len() - raw.trim_start().len();
    if indent != 4 {
        return;
    }
    let trimmed = raw.trim();
    let is_private = trimmed.starts_with("private ");
    let rest = strip_decl_modifiers(trimmed);

    // Interface methods (`async function ...` / `function ...`) and decorators are not fields.
    if rest.starts_with("function ")
        || rest.starts_with("fn ")
        || rest.starts_with("handling ")
        || rest.starts_with("marked with ")
        || rest.starts_with("on create")
    {
        return;
    }

    let field_name = if let Some(after) = rest.strip_prefix("field ") {
        after
            .split([':', '=', ' '])
            .next()
            .unwrap_or("")
            .trim()
            .to_string()
    } else {
        // Also detect record fields inside an enclosing `record Name { ... }`
        let stack = enclosing_decl_stack(file_lines, line_idx);
        let inside_record = stack.last().is_some_and(|h| {
            let r = strip_decl_modifiers(h);
            r.starts_with("record ")
        });
        if inside_record
            && let Some((lhs, _)) = rest.split_once(':')
            && !lhs.contains(' ')
            && !lhs.contains('(')
            && !lhs.starts_with('"')
        {
            lhs.trim().to_string()
        } else {
            return;
        }
    };

    if field_name.is_empty() {
        return;
    }
    let owner = find_enclosing_symbol_name(file_lines, line_idx).unwrap_or_else(|| "class".to_string());
    if skip_owners.iter().any(|o| o == &owner) {
        return;
    }
    let display = if is_private {
        format!("private {}", field_name)
    } else {
        field_name.clone()
    };
    raw_names.push(field_name);
    if let Some((_, list)) = grouped.iter_mut().find(|(o, _)| o == &owner) {
        if !list.contains(&display) {
            list.push(display);
        }
    } else {
        grouped.push((owner, vec![display]));
    }
}

fn extract_repeated_value_flip(
    hunks: &[DiffHunk],
    allow_single: bool,
) -> Option<(String, String, String, usize)> {
    let parse_kv = |line: &str| -> Option<(String, String)> {
        let t = line.trim().trim_end_matches(',');
        let (k, v) = t.split_once(':')?;
        let k = k.trim();
        let v = v.trim();
        if k.is_empty()
            || v.is_empty()
            || k.contains(' ')
            || v.contains('{')
            || v.contains('(')
            || v.len() > 32
        {
            return None;
        }
        Some((k.to_string(), v.to_string()))
    };

    let mut counts: HashMap<(String, String, String), usize> = HashMap::new();
    for h in hunks {
        let lines = &h.lines;
        let mut i = 0usize;
        while i + 1 < lines.len() {
            if let (DiffLine::Removed(r), DiffLine::Added(a)) = (&lines[i], &lines[i + 1])
                && let (Some((rk, rv)), Some((ak, av))) = (parse_kv(r), parse_kv(a))
                && rk == ak
                && rv != av
            {
                *counts.entry((rk, rv, av)).or_insert(0) += 1;
                i += 2;
                continue;
            }
            i += 1;
        }
    }
    let min_count = if allow_single { 1 } else { 2 };
    counts
        .into_iter()
        .filter(|(_, c)| *c >= min_count)
        .max_by_key(|(_, c)| *c)
        .map(|((k, old_v, new_v), c)| (k, old_v, new_v, c))
}

fn count_moved_blocks(hunks: &[DiffHunk]) -> usize {
    let mut n = 0usize;
    for h in hunks {
        for l in &h.lines {
            if let DiffLine::Note(s) = l
                && (s.starts_with("moved here:") || (s.starts_with("moved ") && !s.starts_with("moved elsewhere:")))
            {
                n += 1;
            }
        }
    }
    n
}

fn detect_behavior_cue(hunks: &[DiffHunk]) -> Option<&'static str> {
    let mut has_guard = false;
    let mut has_try = false;
    let mut has_throw = false;
    let mut has_match = false;
    for h in hunks {
        for (idx, l) in h.lines.iter().enumerate() {
            if let DiffLine::Added(s) = l {
                let t = s.trim();
                if t.starts_with("if ") && t.contains("=> return") {
                    has_guard = true;
                } else if t.starts_with("if ")
                    && t.ends_with('{')
                    && let Some(DiffLine::Added(next_s)) = h.lines.get(idx + 1)
                    && (next_s.trim().starts_with("return")
                        || next_s.trim().starts_with("throw ")
                        || next_s.trim().starts_with("fail "))
                {
                    has_guard = true;
                } else if t.starts_with("try ") || t.starts_with("try{") {
                    has_try = true;
                } else if t.starts_with("throw ") || t.starts_with("fail ") {
                    has_throw = true;
                } else if t.starts_with("match ") {
                    has_match = true;
                }
            }
        }
    }
    if has_guard {
        Some("added early-return guard")
    } else if has_try {
        Some("added error handling")
    } else if has_throw {
        Some("added error check")
    } else if has_match {
        Some("added branch matching")
    } else {
        None
    }
}

fn join_preview(items: &[String], max: usize) -> String {
    if items.len() <= max {
        items.join(", ")
    } else {
        format!("{} (+{} more)", items[..max].join(", "), items.len() - max)
    }
}

fn short_file_name(path: &str) -> &str {
    path.rsplit('/').next().unwrap_or(path)
}

fn compact_service_path(path: &str) -> String {
    let parts: Vec<&str> = path.split('/').collect();
    if parts.len() >= 4 && matches!(parts[0], "services" | "apps" | "packages") {
        format!("{}/…/{}", parts[1], parts[parts.len() - 1])
    } else {
        path.to_string()
    }
}

/// Detects files whose active Clarity diff hunks are identical to an earlier file in the PR
/// (e.g. the same service patch mirrored across `billing-service` and `tridens-integration`).
fn detect_mirrored_files(visible: &[&FileDiffReview], opts: &ReviewOptions) -> HashMap<usize, usize> {
    let mut seen: HashMap<String, usize> = HashMap::new();
    let mut mirrors: HashMap<usize, usize> = HashMap::new();
    for (idx, d) in visible.iter().enumerate() {
        let hunks = active_hunks(d, opts);
        if hunks.is_empty() || d.deleted_summary.is_some() {
            continue;
        }
        let mut fp = String::new();
        for h in hunks {
            for l in &h.lines {
                match l {
                    DiffLine::Context(s) => {
                        fp.push('C');
                        fp.push_str(s);
                    }
                    DiffLine::Added(s) => {
                        fp.push('A');
                        fp.push_str(s);
                    }
                    DiffLine::Removed(s) => {
                        fp.push('R');
                        fp.push_str(s);
                    }
                    DiffLine::Note(s) => {
                        fp.push('N');
                        fp.push_str(s);
                    }
                }
                fp.push('\n');
            }
        }
        if fp.is_empty() {
            continue;
        }
        if let Some(&first_idx) = seen.get(&fp) {
            mirrors.insert(idx, first_idx);
        } else {
            seen.insert(fp, idx);
        }
    }
    mirrors
}

fn effective_file_summary(
    idx: usize,
    visible: &[&FileDiffReview],
    mirrors: &HashMap<usize, usize>,
) -> String {
    if let Some(&orig_idx) = mirrors.get(&idx) {
        format!("Identical change to `{}`.", visible[orig_idx].display_path)
    } else {
        visible[idx].explanation.summary.clone()
    }
}

fn effective_file_summary_plain(
    idx: usize,
    visible: &[&FileDiffReview],
    mirrors: &HashMap<usize, usize>,
) -> String {
    if let Some(&orig_idx) = mirrors.get(&idx) {
        format!("Identical change to {}.", visible[orig_idx].display_path)
    } else {
        visible[idx].explanation.summary.clone()
    }
}

/// Builds concise PR-level highlights (`(label, detail)`) for the top of Markdown & HTML reviews.
fn build_pr_highlights(
    visible: &[&FileDiffReview],
    mirrors: &HashMap<usize, usize>,
    opts: &ReviewOptions,
) -> Vec<(String, String)> {
    let mut highlights = Vec::new();

    // 1. Added / removed HTTP endpoints (grouped by file so filenames aren't repeated)
    let mut added_eps = Vec::new();
    let mut removed_eps = Vec::new();
    let mut added_ep_total = 0usize;
    let mut removed_ep_total = 0usize;
    for (idx, d) in visible.iter().enumerate() {
        if mirrors.contains_key(&idx) {
            continue;
        }
        let fname = short_file_name(&d.display_path);
        if !d.explanation.added_endpoints.is_empty() {
            added_ep_total += d.explanation.added_endpoints.len();
            added_eps.push(format!(
                "{}: {}",
                fname,
                join_preview(&d.explanation.added_endpoints, 4)
            ));
        }
        if !d.explanation.removed_endpoints.is_empty() {
            removed_ep_total += d.explanation.removed_endpoints.len();
            removed_eps.push(format!(
                "{}: {}",
                fname,
                join_preview(&d.explanation.removed_endpoints, 3)
            ));
        }
    }
    if !added_eps.is_empty() {
        highlights.push((
            format!(
                "New API endpoint{}",
                if added_ep_total == 1 { "" } else { "s" }
            ),
            added_eps.join("; "),
        ));
    }
    if !removed_eps.is_empty() {
        highlights.push((
            format!(
                "Removed API endpoint{}",
                if removed_ep_total == 1 { "" } else { "s" }
            ),
            removed_eps.join("; "),
        ));
    }

    // 2. Choice / enum option changes
    let mut choice_notes = Vec::new();
    for (idx, d) in visible.iter().enumerate() {
        if mirrors.contains_key(&idx) {
            continue;
        }
        let fname = short_file_name(&d.display_path);
        for cc in &d.explanation.choice_changes {
            let mut delta = Vec::new();
            for r in &cc.removed {
                delta.push(format!("-{}", r));
            }
            for a in &cc.added {
                delta.push(format!("+{}", a));
            }
            choice_notes.push(format!("{} in {} ({})", cc.name, fname, delta.join(", ")));
        }
    }
    if !choice_notes.is_empty() {
        highlights.push(("Type option changes".to_string(), join_preview(&choice_notes, 3)));
    }

    // 3. Entity / model field additions on EXISTING modified models
    let mut model_notes = Vec::new();
    for (idx, d) in visible.iter().enumerate() {
        if mirrors.contains_key(&idx) || d.kind != DiffKind::Modified {
            continue;
        }
        if d.explanation.impact_tags.contains(&"Entity")
            || d.category == ReviewCategory::Domain
        {
            for (owner, fields) in &d.explanation.added_fields {
                let note = format!("{} (+{})", owner, join_preview(fields, 4));
                if !model_notes.contains(&note) {
                    model_notes.push(note);
                }
            }
        }
    }
    if !model_notes.is_empty() {
        highlights.push(("Model fields added".to_string(), join_preview(&model_notes, 3)));
    }

    // 4. Moved / reordered code folded
    let mut move_notes = Vec::new();
    if !opts.full {
        for (idx, d) in visible.iter().enumerate() {
            if mirrors.contains_key(&idx) || d.moved_lines == 0 {
                continue;
            }
            let fname = short_file_name(&d.display_path);
            if let Some((ref k, ref ov, ref nv, c)) = d.explanation.repeated_value_flip {
                move_notes.push(format!(
                    "{}: ~{} moved lines folded; {} {} -> {} ({}x)",
                    fname, d.moved_lines, k, ov, nv, c
                ));
            } else {
                move_notes.push(format!("{}: ~{} moved lines folded", fname, d.moved_lines));
            }
        }
    }
    if !move_notes.is_empty() {
        highlights.push(("Reordered code".to_string(), join_preview(&move_notes, 3)));
    }

    // 5. Mirrored identical diffs across services/files
    if !mirrors.is_empty() {
        let mut pairs: Vec<String> = Vec::new();
        let mut sorted_keys: Vec<usize> = mirrors.keys().copied().collect();
        sorted_keys.sort_unstable();
        for idx in sorted_keys {
            let orig_idx = mirrors[&idx];
            pairs.push(format!(
                "{} matches {}",
                compact_service_path(&visible[idx].display_path),
                compact_service_path(&visible[orig_idx].display_path)
            ));
        }
        highlights.push(("Mirrored changes".to_string(), join_preview(&pairs, 2)));
    }

    // 6. Deleted / emptied files summarized
    if !opts.full {
        let mut del_count = 0usize;
        let mut emp_count = 0usize;
        let mut del_lines = 0usize;
        for d in visible {
            if let Some(s) = &d.deleted_summary {
                if s.starts_with("emptied:") {
                    emp_count += 1;
                } else {
                    del_count += 1;
                }
                del_lines += d.full_removed_lines;
            }
        }
        if del_count > 0 || emp_count > 0 {
            let mut parts = Vec::new();
            if del_count > 0 {
                parts.push(format!(
                    "{} deleted file{}",
                    del_count,
                    if del_count == 1 { "" } else { "s" }
                ));
            }
            if emp_count > 0 {
                parts.push(format!(
                    "{} emptied file{}",
                    emp_count,
                    if emp_count == 1 { "" } else { "s" }
                ));
            }
            highlights.push((
                "Removed code".to_string(),
                format!("{} summarized (-{} lines)", parts.join(" and "), del_lines),
            ));
        }
    }

    highlights
}

fn format_html_hunk_label(h: &DiffHunk) -> String {
    if h.is_import_only {
        return "Imports".to_string();
    }
    if let Some(ctx) = h.context_header.as_deref() {
        if ctx == "deleted file summary" {
            return "Deleted file summary".to_string();
        }
        if ctx == "emptied file summary" {
            return "Emptied file summary".to_string();
        }
        let line_span = if h.new_count > 0 {
            format!(
                "lines {}–{}",
                h.new_start,
                h.new_start + h.new_count.saturating_sub(1)
            )
        } else {
            format!(
                "removed lines {}–{}",
                h.old_start,
                h.old_start + h.old_count.saturating_sub(1)
            )
        };
        return format!("In {} ({})", ctx, line_span);
    }
    if h.new_count > 0 {
        format!(
            "Lines {}–{}",
            h.new_start,
            h.new_start + h.new_count.saturating_sub(1)
        )
    } else {
        format!(
            "Removed lines {}–{}",
            h.old_start,
            h.old_start + h.old_count.saturating_sub(1)
        )
    }
}

// ============================================================================
// Renderers: Text, Markdown, Self-Contained HTML
// ============================================================================

pub fn render_reviews(reviews: &[FileReview], opts: &ReviewOptions) -> String {
    match opts.format {
        ReviewFormat::Text => render_reviews_text(reviews, opts),
        ReviewFormat::Markdown => render_reviews_markdown(reviews, opts),
        ReviewFormat::Html => render_reviews_html(reviews, opts),
    }
}

pub fn render_diff_reviews(diffs: &[FileDiffReview], opts: &ReviewOptions) -> String {
    match opts.format {
        ReviewFormat::Text => render_diffs_text(diffs, opts),
        ReviewFormat::Markdown => render_diffs_markdown(diffs, opts),
        ReviewFormat::Html => render_diffs_html(diffs, opts),
    }
}

fn active_hunks<'a>(d: &'a FileDiffReview, opts: &ReviewOptions) -> Vec<&'a DiffHunk> {
    let base = if opts.full { &d.full_hunks } else { &d.hunks };
    base.iter()
        .filter(|h| !(opts.hide_imports && h.is_import_only))
        .collect()
}

fn active_counts(d: &FileDiffReview, opts: &ReviewOptions) -> (usize, usize) {
    let mut add = 0usize;
    let mut rem = 0usize;
    for h in active_hunks(d, opts) {
        for l in &h.lines {
            match l {
                DiffLine::Added(_) => add += 1,
                DiffLine::Removed(_) => rem += 1,
                DiffLine::Context(_) | DiffLine::Note(_) => {}
            }
        }
    }
    (add, rem)
}

fn reduction_percent(clarity_lines: usize, orig_lines: usize) -> Option<isize> {
    if orig_lines == 0 {
        return None;
    }
    let diff = orig_lines as isize - clarity_lines as isize;
    Some((diff * 100) / (orig_lines as isize))
}

fn render_reviews_text(reviews: &[FileReview], opts: &ReviewOptions) -> String {
    let mut out = String::new();
    let (bold, cyan, dim, reset) = if opts.color {
        ("\x1b[1m", "\x1b[36m", "\x1b[2m", "\x1b[0m")
    } else {
        ("", "", "", "")
    };

    for (idx, r) in reviews.iter().enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        out.push_str(&format!(
            "{}=== {} ({} -> Clarity) ==={}\n",
            bold,
            r.display_path,
            r.language.as_str(),
            reset
        ));
        if opts.side_by_side {
            let orig_lines: Vec<&str> = r.original.lines().collect();
            let clar_lines: Vec<&str> = r.clarity.lines().collect();
            let col_w = 54usize;
            out.push_str(&format!(
                "{}{:<width$} | {}{}\n",
                cyan,
                format!("Original ({})", r.language.as_str()),
                "Clarity View",
                reset,
                width = col_w
            ));
            out.push_str(&format!(
                "{}{}-+-{}{}\n",
                dim,
                "-".repeat(col_w),
                "-".repeat(col_w),
                reset
            ));
            let rows = orig_lines.len().max(clar_lines.len());
            for row in 0..rows {
                let left = truncate_col(orig_lines.get(row).copied().unwrap_or(""), col_w);
                let right = clar_lines.get(row).copied().unwrap_or("");
                out.push_str(&format!("{:<width$} | {}\n", left, right, width = col_w));
            }
        } else {
            out.push_str(&r.clarity);
            if !r.clarity.ends_with('\n') {
                out.push('\n');
            }
        }

        if !r.warnings.is_empty() {
            out.push_str(&format!(
                "{}-- {} review note(s) for {} --{}\n",
                dim,
                r.warnings.len(),
                r.display_path,
                reset
            ));
            for (line, msg) in &r.warnings {
                out.push_str(&format!("  line {}: {}\n", line, msg));
            }
        }
    }
    out
}

fn render_reviews_markdown(reviews: &[FileReview], opts: &ReviewOptions) -> String {
    let mut out = String::from("# Clarity Code Review\n\n");
    for r in reviews {
        out.push_str(&format!(
            "## `{}` ({} -> Clarity)\n\n",
            r.display_path,
            r.language.as_str()
        ));
        if opts.side_by_side {
            out.push_str("### Clarity View\n\n```clarity\n");
            out.push_str(&r.clarity);
            if !r.clarity.ends_with('\n') {
                out.push('\n');
            }
            out.push_str("```\n\n");
            out.push_str(&format!(
                "<details>\n<summary>Original {}</summary>\n\n```{}\n",
                r.language.as_str(),
                r.language.as_str()
            ));
            out.push_str(&r.original);
            if !r.original.ends_with('\n') {
                out.push('\n');
            }
            out.push_str("```\n</details>\n\n");
        } else {
            out.push_str("```clarity\n");
            out.push_str(&r.clarity);
            if !r.clarity.ends_with('\n') {
                out.push('\n');
            }
            out.push_str("```\n\n");
        }
        if !r.warnings.is_empty() {
            out.push_str("**Notes:**\n");
            for (line, msg) in &r.warnings {
                out.push_str(&format!("- Line {}: {}\n", line, msg));
            }
            out.push('\n');
        }
    }
    out
}

fn render_reviews_html(reviews: &[FileReview], opts: &ReviewOptions) -> String {
    let orig_label = single_language_label(reviews.iter().map(|r| r.language.into()));
    let default_view = if opts.side_by_side { "split" } else { "clarity" };
    let lang_set = collect_unique_languages(reviews.iter().map(|r| r.language.into()));

    let mut body = String::new();
    body.push_str(&render_html_topbar(
        "Clarity Code Review",
        &format!(
            "<span class=\"pill\"><strong>{}</strong> file{}</span>\
             <span class=\"pill pill-accent\">{} &harr; Clarity</span>\
             <span class=\"pill pill-progress\" id=\"review-progress\">0 / {} reviewed</span>",
            reviews.len(),
            if reviews.len() == 1 { "" } else { "s" },
            escape_html(&orig_label),
            reviews.len()
        ),
    ));
    body.push_str(&render_html_toolbar(&orig_label, default_view, reviews.len(), &lang_set, false, false, false));

    let has_sidebar = reviews.len() > 1;
    body.push_str(&format!(
        "<div class=\"workspace{}\">\n",
        if has_sidebar { " has-sidebar" } else { "" }
    ));
    if has_sidebar {
        body.push_str("<aside class=\"sidebar\" aria-label=\"Files\">\n<div class=\"sidebar-title\">Files</div>\n<nav class=\"file-nav\">\n");
        for (idx, r) in reviews.iter().enumerate() {
            let lang_slug = r.language.as_str();
            body.push_str(&format!(
                "<button type=\"button\" class=\"nav-item\" data-nav-file=\"file-{}\" data-lang=\"{}\">\
                 <span class=\"lang-dot lang-{}\"></span>\
                 <span class=\"nav-path\" title=\"{}\">{}</span>\
                 </button>\n",
                idx,
                lang_slug,
                lang_slug,
                escape_html(&r.display_path),
                escape_html(&r.display_path)
            ));
        }
        body.push_str("</nav>\n</aside>\n");
    }

    body.push_str("<main class=\"files\">\n");
    for (idx, r) in reviews.iter().enumerate() {
        let lang_name = capitalize_lang(r.language.into());
        let lang_slug = r.language.as_str();
        body.push_str(&format!(
            "<section class=\"file\" id=\"file-{}\" data-path=\"{}\" data-lang=\"{}\">\n",
            idx,
            escape_html(&r.display_path.to_ascii_lowercase()),
            lang_slug
        ));
        body.push_str(&format!(
            "<div class=\"file-header\">\
             <div class=\"file-title\">\
             <button type=\"button\" class=\"collapse-btn\" aria-label=\"Toggle file\" title=\"Collapse / expand\">&#9662;</button>\
             <span class=\"lang-pill lang-{}\">{}</span>\
             <code class=\"file-path\" title=\"Click to copy path\">{}</code>\
             </div>\
             <div class=\"file-actions\">\
             <button type=\"button\" class=\"file-toggle\" data-lang=\"{}\">Show {}</button>\
             <label class=\"viewed-label\"><input type=\"checkbox\" class=\"viewed-cb\" /> Viewed</label>\
             </div>\
             </div>\n",
            lang_slug,
            escape_html(&lang_name),
            escape_html(&r.display_path),
            escape_html(&lang_name),
            escape_html(&lang_name)
        ));
        body.push_str("<div class=\"file-body\">\n<div class=\"panes\">\n");
        body.push_str("<div class=\"pane pane-clarity\"><div class=\"pane-label\"><span>Clarity</span></div>");
        render_html_code_table(&mut body, &r.clarity, "clarity");
        body.push_str("</div>\n");
        body.push_str(&format!(
            "<div class=\"pane pane-original\"><div class=\"pane-label\"><span>{}</span></div>",
            escape_html(&lang_name)
        ));
        render_html_code_table(&mut body, &r.original, lang_slug);
        body.push_str("</div>\n</div>\n");
        render_html_warnings(&mut body, &r.warnings);
        body.push_str("</div>\n</section>\n");
    }
    body.push_str("</main>\n</div>\n");
    wrap_html_doc("Clarity Code Review", &body, default_view)
}

mod behavior;
use behavior::{Evidence, evidence};

fn render_diffs_text(diffs: &[FileDiffReview], opts: &ReviewOptions) -> String {
    let visible: Vec<&FileDiffReview> = diffs
        .iter()
        .filter(|d| !(opts.prod_only && is_test_file_path(&d.display_path)))
        .collect();
    if visible.is_empty() {
        return "No changed Clarity, TypeScript, Go, or Rust files found in diff.\n".to_string();
    }
    let (bold, green, red, cyan, dim, magenta, reset) = if opts.color {
        (
            "\x1b[1m", "\x1b[32m", "\x1b[31m", "\x1b[36m", "\x1b[2m", "\x1b[35m", "\x1b[0m",
        )
    } else {
        ("", "", "", "", "", "", "")
    };

    let mut out = String::new();
    let mut total_add = 0usize;
    let mut total_rem = 0usize;
    let mut orig_add = 0usize;
    let mut orig_rem = 0usize;
    let mut total_moved = 0usize;

    let mirrors = detect_mirrored_files(&visible, opts);
    let highlights = build_pr_highlights(&visible, &mirrors, opts);
    if !highlights.is_empty() {
        out.push_str(&format!("{}What Changed:{}\n", bold, reset));
        for (label, text) in &highlights {
            out.push_str(&format!("  - {}: {}\n", label, text));
        }
        out.push('\n');
    }

    for (idx, d) in visible.iter().enumerate() {
        let hunks = active_hunks(d, opts);
        let (add, rem) = active_counts(d, opts);
        total_add += add;
        total_rem += rem;
        orig_add += d.original_added_lines;
        orig_rem += d.original_removed_lines;
        if !opts.full {
            total_moved += d.moved_lines;
        }
        let header_stats = if !opts.full && d.deleted_summary.is_some() {
            if d.full_added_lines > 0 {
                format!("+{} -{}, summarized", d.full_added_lines, d.full_removed_lines)
            } else {
                format!("-{}, summarized", d.full_removed_lines)
            }
        } else if !opts.full && d.moved_lines > 0 {
            format!("+{} -{}, ~{} moved", add, rem, d.moved_lines)
        } else {
            format!("+{} -{}", add, rem)
        };
        out.push_str(&format!(
            "{}=== {} ({}, {}, {}) ==={}\n",
            bold,
            d.display_path,
            d.kind.label(),
            d.language.label(),
            header_stats,
            reset
        ));
        let summary_line = effective_file_summary_plain(idx, &visible, &mirrors);
        if !summary_line.is_empty() {
            out.push_str(&format!("{}  What changed: {}{}\n", dim, summary_line, reset));
        }
        if !d.semantic_proofs.is_empty() {
            out.push_str(&format!(
                "{}  Formal Semantic Diff ({}):{}\n",
                bold,
                opts.solver.as_str(),
                reset
            ));
            for sp in &d.semantic_proofs {
                let color = match &sp.verdict {
                    crate::formal::diff::SemanticDiffVerdict::ProvedEquivalent => green,
                    crate::formal::diff::SemanticDiffVerdict::BehaviorChanged { .. } => red,
                    crate::formal::diff::SemanticDiffVerdict::Unknown(_) => dim,
                };
                out.push_str(&format!("    {}{}{}\n", color, sp.format_summary(), reset));
            }
        }
        let proof = evidence(d);
        if let Evidence::Comparison(example) = &proof
            && !opts.full
        {
            out.push_str(&format!("{example}\n\n"));
            continue;
        }
        if (opts.full && d.language != DiffLanguage::Clarity)
            || matches!(proof, Evidence::Source(_))
        {
            if let Evidence::Source(reason) = proof {
                out.push_str(&format!("  {reason} Check the original change.\n"));
            }
            out.push_str("  Original source\n");
            for h in &d.original_hunks {
                for line in &h.lines {
                    match line {
                        DiffLine::Added(s) => out.push_str(&format!("+ {s}\n")),
                        DiffLine::Removed(s) => out.push_str(&format!("- {s}\n")),
                        _ => {}
                    }
                }
            }
        }
        if hunks.is_empty() {
            out.push('\n');
            continue;
        }
        for h in hunks {
            let ctx = h
                .context_header
                .as_deref()
                .map(|c| format!(" {}", c))
                .unwrap_or_default();
            out.push_str(&format!(
                "{}@@ -{},{} +{},{} @@{}{}\n",
                cyan, h.old_start, h.old_count, h.new_start, h.new_count, ctx, reset
            ));
            for line in &h.lines {
                match line {
                    DiffLine::Context(s) => out.push_str(&format!("  {}\n", s)),
                    DiffLine::Added(s) => out.push_str(&format!("{}+ {}{}\n", green, s, reset)),
                    DiffLine::Removed(s) => out.push_str(&format!("{}- {}{}\n", red, s, reset)),
                    DiffLine::Note(s) => out.push_str(&format!("{}~ {}{}\n", magenta, s, reset)),
                }
            }
        }
        out.push('\n');
    }

    let pct_str = match reduction_percent(total_add + total_rem, orig_add + orig_rem) {
        Some(p) if p > 0 => format!(", -{}% vs original +{} -{}", p, orig_add, orig_rem),
        _ => String::new(),
    };
    let moved_str = if total_moved > 0 {
        format!(", {} moved lines folded", total_moved)
    } else {
        String::new()
    };
    out.push_str(&format!(
        "{}Summary: {} file(s) reviewed in Clarity syntax (+{} -{} lines{}{}{}){}\n",
        bold,
        visible.len(),
        total_add,
        total_rem,
        pct_str,
        moved_str,
        if opts.prod_only { ", prod only" } else { "" },
        reset
    ));
    out
}

fn render_diffs_markdown(diffs: &[FileDiffReview], opts: &ReviewOptions) -> String {
    let visible: Vec<&FileDiffReview> = diffs
        .iter()
        .filter(|d| !(opts.prod_only && is_test_file_path(&d.display_path)))
        .collect();
    let mut out = String::from("# Clarity Diff Review\n\n");
    if visible.is_empty() {
        out.push_str("_No changed Clarity, TypeScript, Go, or Rust files found._\n");
        return out;
    }

    let mut total_add = 0usize;
    let mut total_rem = 0usize;
    let mut orig_add = 0usize;
    let mut orig_rem = 0usize;
    for d in &visible {
        let (a, r) = active_counts(d, opts);
        total_add += a;
        total_rem += r;
        orig_add += d.original_added_lines;
        orig_rem += d.original_removed_lines;
    }
    let reduction_badge = match reduction_percent(total_add + total_rem, orig_add + orig_rem) {
        Some(p) if p > 0 => format!(" &middot; **{}% smaller**", p),
        _ => String::new(),
    };
    out.push_str(&format!(
        "**{} file(s)** reviewed in Clarity syntax (`+{}` / `-{}` Clarity &middot; `+{}` / `-{}` original{})\n\n",
        visible.len(),
        total_add,
        total_rem,
        orig_add,
        orig_rem,
        reduction_badge
    ));

    let mirrors = detect_mirrored_files(&visible, opts);
    let highlights = build_pr_highlights(&visible, &mirrors, opts);
    if !highlights.is_empty() {
        out.push_str("### Summary for Reviewers\n\n");
        for (label, detail) in &highlights {
            out.push_str(&format!("- **{}:** {}\n", label, detail));
        }
        out.push('\n');
    }

    if visible.len() > 1 {
        out.push_str("_Reading order: Domain & Types &rarr; Implementation &rarr; Tests &rarr; Deleted. Plain-English Clarity: `optional T` nullable &middot; `List of T` list &middot; `returns T` return type &middot; `set x to y` mutation &middot; `~ moved` verbatim relocated code._\n\n");
        out.push_str("| Group | File | Status | What Changed | Clarity | Original |\n");
        out.push_str("| --- | --- | --- | --- | --- | --- |\n");
        for (idx, d) in visible.iter().enumerate() {
            let (a, r) = active_counts(d, opts);
            let what_changed = effective_file_summary(idx, &visible, &mirrors).replace('|', "\\|");
            let clarity_col = if !opts.full && d.moved_lines > 0 {
                format!("`+{}` / `-{}` (~{} moved)", a, r, d.moved_lines)
            } else if !opts.full && d.deleted_summary.is_some() {
                if d.full_added_lines > 0 {
                    format!("_summary_ (`+{}` / `-{}`)", d.full_added_lines, d.full_removed_lines)
                } else {
                    format!("_summary_ (-{})", d.full_removed_lines)
                }
            } else {
                format!("`+{}` / `-{}`", a, r)
            };
            out.push_str(&format!(
                "| {} | `{}` | {} | {} | {} | `+{}` / `-{}` |\n",
                d.category.label(),
                d.display_path,
                d.kind.label(),
                what_changed,
                clarity_col,
                d.original_added_lines,
                d.original_removed_lines
            ));
        }
        out.push('\n');
    } else {
        out.push_str("_Plain-English Clarity: `optional T` nullable &middot; `List of T` list &middot; `returns T` return type &middot; `set x to y` mutation &middot; `~ moved` verbatim relocated code._\n\n");
    }

    for (idx, d) in visible.iter().enumerate() {
        let lang_name = capitalize_lang(d.language);
        let hunks = active_hunks(d, opts);
        let (a, r) = active_counts(d, opts);
        let stats_label = if !opts.full && d.deleted_summary.is_some() {
            if d.full_added_lines > 0 {
                format!(
                    "`+{}` / `-{}` summarized",
                    d.full_added_lines, d.full_removed_lines
                )
            } else {
                format!("`-{}` summarized", d.full_removed_lines)
            }
        } else if !opts.full && d.moved_lines > 0 {
            format!("`+{}` / `-{}`, ~{} moved", a, r, d.moved_lines)
        } else {
            format!("`+{}` / `-{}`", a, r)
        };
        out.push_str(&format!(
            "## `{}` ({}, {}, {})\n\n",
            d.display_path,
            d.kind.label(),
            d.language.label(),
            stats_label
        ));
        let summary_md = effective_file_summary(idx, &visible, &mirrors);
        if !summary_md.is_empty() && (opts.full || d.deleted_summary.is_none()) {
            out.push_str(&format!("> **What changed:** {}\n\n", summary_md));
        }
        if !d.semantic_proofs.is_empty() {
            out.push_str(&format!(
                "### Formal Semantic Diff (`{}`)\n\n",
                opts.solver.as_str()
            ));
            for sp in &d.semantic_proofs {
                out.push_str(&format!("- {}\n", sp.format_summary()));
            }
            out.push('\n');
        }
        let proof = evidence(d);
        if let Evidence::Comparison(ref example) = proof
            && !opts.full
        {
            out.push_str(&format!("```diff\n{example}\n```\n\n"));
        } else if !hunks.is_empty() {
            out.push_str("```diff\n");
            for h in hunks {
                let ctx = h
                    .context_header
                    .as_deref()
                    .map(|c| format!(" {}", c))
                    .unwrap_or_default();
                out.push_str(&format!(
                    "@@ -{},{} +{},{} @@{}\n",
                    h.old_start, h.old_count, h.new_start, h.new_count, ctx
                ));
                for line in &h.lines {
                    match line {
                        DiffLine::Context(s) => out.push_str(&format!(" {}\n", s)),
                        DiffLine::Added(s) => out.push_str(&format!("+{}\n", s)),
                        DiffLine::Removed(s) => out.push_str(&format!("-{}\n", s)),
                        DiffLine::Note(s) => out.push_str(&format!(" ~ {}\n", s)),
                    }
                }
            }
            out.push_str("```\n\n");
        }

        if !d.original_hunks.is_empty()
            && (d.language != DiffLanguage::Clarity || matches!(proof, Evidence::Comparison(_)))
        {
            if let Evidence::Source(reason) = proof {
                out.push_str(&format!("{reason} Check the original change.\n\n"));
            }
            out.push_str(&format!(
                "<details{}>\n<summary>Original {} diff (<code>+{}</code> / <code>-{}</code>)</summary>\n\n```diff\n",
                if matches!(proof,Evidence::Source(_)) {" open"} else {""}, lang_name, d.original_added_lines, d.original_removed_lines
            ));
            for h in &d.original_hunks {
                let ctx = h
                    .context_header
                    .as_deref()
                    .map(|c| format!(" {}", c))
                    .unwrap_or_default();
                out.push_str(&format!(
                    "@@ -{},{} +{},{} @@{}\n",
                    h.old_start, h.old_count, h.new_start, h.new_count, ctx
                ));
                for line in &h.lines {
                    match line {
                        DiffLine::Context(s) => out.push_str(&format!(" {}\n", s)),
                        DiffLine::Added(s) => out.push_str(&format!("+{}\n", s)),
                        DiffLine::Removed(s) => out.push_str(&format!("-{}\n", s)),
                        DiffLine::Note(s) => out.push_str(&format!(" ~ {}\n", s)),
                    }
                }
            }
            out.push_str("```\n</details>\n\n");
        }
    }
    out
}

fn render_diffs_html(diffs: &[FileDiffReview], opts: &ReviewOptions) -> String {
    let visible: Vec<&FileDiffReview> = diffs
        .iter()
        .filter(|d| !(opts.prod_only && is_test_file_path(&d.display_path)))
        .collect();
    let orig_label = single_language_label(visible.iter().map(|d| d.language));
    let lang_set = collect_unique_languages(visible.iter().map(|d| d.language));
    let mut total_add = 0usize;
    let mut total_rem = 0usize;
    let mut orig_add = 0usize;
    let mut orig_rem = 0usize;
    let has_tests = visible.iter().any(|d| is_test_file_path(&d.display_path));
    let has_deleted = visible.iter().any(|d| d.category == ReviewCategory::Deleted);
    let has_imports = visible
        .iter()
        .any(|d| active_hunks(d, opts).iter().any(|h| h.is_import_only));

    for d in &visible {
        let (a, r) = active_counts(d, opts);
        total_add += a;
        total_rem += r;
        orig_add += d.original_added_lines;
        orig_rem += d.original_removed_lines;
    }

    let pct_pill = match reduction_percent(total_add + total_rem, orig_add + orig_rem) {
        Some(p) if p > 0 => format!(
            "<span class=\"pill pill-accent\">-{}% smaller diff</span>",
            p
        ),
        _ => String::new(),
    };

    let mut body = String::new();
    body.push_str(&render_html_topbar(
        "Clarity Diff Review",
        &format!(
            "<span class=\"pill\"><strong>{}</strong> file{}</span>\
             <span class=\"pill pill-stat\">Clarity <span class=\"add-stat\">+{}</span> <span class=\"rem-stat\">-{}</span> {}</span>\
             <span class=\"pill pill-stat\">{} <span class=\"add-stat\">+{}</span> <span class=\"rem-stat\">-{}</span></span>\
             {}\
             <span class=\"pill pill-progress\" id=\"review-progress\">0 / {} reviewed</span>",
            visible.len(),
            if visible.len() == 1 { "" } else { "s" },
            total_add,
            total_rem,
            render_diffstat_blocks(total_add, total_rem),
            escape_html(&orig_label),
            orig_add,
            orig_rem,
            pct_pill,
            visible.len()
        ),
    ));
    body.push_str(&render_html_toolbar(
        &orig_label,
        "clarity",
        visible.len(),
        &lang_set,
        has_tests,
        has_imports,
        has_deleted,
    ));
    body.push_str(
        "<div class=\"clarity-guide hidden\" id=\"clarity-guide\" role=\"region\" aria-label=\"Clarity syntax guide\">\
         <div class=\"guide-title\"><strong>How to read Clarity diffs</strong></div>\
         <div class=\"guide-items\">\
         <span><code>+</code> added line</span>\
         <span><code>-</code> removed line</span>\
         <span><code>~ moved</code> relocated verbatim unchanged code</span>\
         <span><code>optional T</code> may be empty/none</span>\
         <span><code>List of T</code> / <code>Map of K to V</code> collections</span>\
         <span><code>returns T</code> return type</span>\
         <span><code>let x = y</code> fixed value &middot; <code>mutable</code> / <code>set x to y</code> changeable</span>\
         <span><code>get prop (or none) from ...</code> safe typed lookup</span>\
         <span><code>with (x) returns ...</code> inline callback</span>\
         <span><code>or default</code> fallback when empty</span>\
         <span><code>public</code> / <code>private</code> visibility</span>\
         </div>\
         </div>\n",
    );

    if visible.is_empty() {
        body.push_str("<div class=\"empty-state\">No changed Clarity, TypeScript, Go, or Rust files found in this diff.</div>\n");
        return wrap_html_doc("Clarity Diff Review", &body, "clarity");
    }

    let mirrors = detect_mirrored_files(&visible, opts);
    let highlights = build_pr_highlights(&visible, &mirrors, opts);
    let has_sidebar = visible.len() > 1;
    body.push_str(&format!(
        "<div class=\"workspace{}\">\n",
        if has_sidebar { " has-sidebar" } else { "" }
    ));
    if has_sidebar {
        body.push_str("<aside class=\"sidebar\" aria-label=\"Changed files\">\n<div class=\"sidebar-title\">Changed files</div>\n<nav class=\"file-nav\">\n");
        let mut last_cat: Option<ReviewCategory> = None;
        for (idx, d) in visible.iter().enumerate() {
            if last_cat != Some(d.category) {
                last_cat = Some(d.category);
                body.push_str(&format!(
                    "<div class=\"nav-group\" data-nav-cat=\"{}\">{}</div>\n",
                    d.category.slug(),
                    escape_html(d.category.label())
                ));
            }
            let lang_slug = d.language.as_str();
            let (a, r) = active_counts(d, opts);
            let is_summarized = !opts.full && d.deleted_summary.is_some();
            let (disp_a, disp_r) = if is_summarized {
                (d.full_added_lines, d.full_removed_lines)
            } else {
                (a, r)
            };
            body.push_str(&format!(
                "<button type=\"button\" class=\"nav-item\" data-nav-file=\"file-{}\" data-lang=\"{}\" data-cat=\"{}\" data-test=\"{}\">\
                 <span class=\"lang-dot lang-{}\"></span>\
                 <span class=\"nav-path\" title=\"{}\">{}</span>\
                 <span class=\"nav-stats\"><span class=\"add-stat\">+{}</span> <span class=\"rem-stat\">-{}</span></span>\
                 </button>\n",
                idx,
                lang_slug,
                d.category.slug(),
                is_test_file_path(&d.display_path),
                lang_slug,
                escape_html(&d.display_path),
                escape_html(&d.display_path),
                disp_a,
                disp_r
            ));
        }
        body.push_str("</nav>\n</aside>\n");
    }

    body.push_str("<main class=\"files\">\n");

    // Summary for Reviewers + At-a-Glance Walkthrough card
    if visible.len() > 1 || !highlights.is_empty() {
        body.push_str("<section class=\"digest-card\" aria-label=\"Summary for reviewers\">\n");
        body.push_str("<div class=\"digest-head\"><strong>Summary for Reviewers</strong><span class=\"digest-sub\">Suggested reading order: Domain &amp; Types &rarr; Implementation &rarr; Tests &rarr; Deleted</span></div>\n");
        if !highlights.is_empty() {
            body.push_str("<ul class=\"highlight-list\">\n");
            for (label, detail) in &highlights {
                body.push_str(&format!(
                    "<li><strong>{}:</strong> {}</li>\n",
                    escape_html(label),
                    escape_html(detail)
                ));
            }
            body.push_str("</ul>\n");
        }
        if visible.len() > 1 {
            body.push_str("<div class=\"digest-rows\">\n");
            for (idx, d) in visible.iter().enumerate() {
                let (a, r) = active_counts(d, opts);
                let is_summarized = !opts.full && d.deleted_summary.is_some();
                let (disp_a, disp_r) = if is_summarized {
                    (d.full_added_lines, d.full_removed_lines)
                } else {
                    (a, r)
                };
                let summary_text = effective_file_summary_plain(idx, &visible, &mirrors);
                let mut tags_html = String::new();
                if mirrors.contains_key(&idx) {
                    tags_html.push_str("<span class=\"impact-tag impact-mirrored\">Mirrored</span>");
                } else {
                    for tag in &d.explanation.impact_tags {
                        tags_html.push_str(&format!(
                            "<span class=\"impact-tag impact-{}\">{}</span>",
                            tag.to_ascii_lowercase(),
                            escape_html(tag)
                        ));
                    }
                }
                body.push_str(&format!(
                    "<button type=\"button\" class=\"digest-row\" data-nav-file=\"file-{}\" data-cat=\"{}\" data-test=\"{}\">\
                     <span class=\"cat-badge cat-{}\">{}</span>\
                     <code class=\"digest-path\" title=\"{}\">{}</code>\
                     <span class=\"digest-desc\">{}{}</span>\
                     <span class=\"digest-stat\"><span class=\"add-stat\">+{}</span> <span class=\"rem-stat\">-{}</span></span>\
                     </button>\n",
                    idx,
                    d.category.slug(),
                    is_test_file_path(&d.display_path),
                    d.category.slug(),
                    escape_html(d.category.label()),
                    escape_html(&d.display_path),
                    escape_html(&d.display_path),
                    tags_html,
                    escape_html(&summary_text),
                    disp_a,
                    disp_r
                ));
            }
            body.push_str("</div>\n");
        }
        body.push_str("</section>\n");
    }

    for (idx, d) in visible.iter().enumerate() {
        let lang_name = capitalize_lang(d.language);
        let lang_slug = d.language.as_str();
        let kind_label = d.kind.label();
        let hunks = active_hunks(d, opts);
        let (a, r) = active_counts(d, opts);
        let is_summarized = !opts.full && d.deleted_summary.is_some();
        let (disp_a, disp_r) = if is_summarized {
            (d.full_added_lines, d.full_removed_lines)
        } else {
            (a, r)
        };
        let start_collapsed = is_summarized;
        let moved_badge = if !opts.full && d.moved_lines > 0 {
            format!("<span class=\"moved-pill\">~{} moved</span>", d.moved_lines)
        } else if is_summarized {
            "<span class=\"moved-pill\">summarized</span>".to_string()
        } else {
            String::new()
        };
        let mut impact_html = String::new();
        if mirrors.contains_key(&idx) {
            impact_html.push_str("<span class=\"impact-tag impact-mirrored\">Mirrored</span>");
        } else {
            for tag in &d.explanation.impact_tags {
                impact_html.push_str(&format!(
                    "<span class=\"impact-tag impact-{}\">{}</span>",
                    tag.to_ascii_lowercase(),
                    escape_html(tag)
                ));
            }
        }
        body.push_str(&format!(
            "<section class=\"file{}\" id=\"file-{}\" data-path=\"{}\" data-lang=\"{}\" data-cat=\"{}\" data-test=\"{}\">\n",
            if start_collapsed { " is-collapsed" } else { "" },
            idx,
            escape_html(&d.display_path.to_ascii_lowercase()),
            lang_slug,
            d.category.slug(),
            is_test_file_path(&d.display_path)
        ));
        body.push_str(&format!(
            "<div class=\"file-header\">\
             <div class=\"file-title\">\
             <button type=\"button\" class=\"collapse-btn\" aria-label=\"Toggle file\" title=\"Collapse / expand\">&#9662;</button>\
             <span class=\"kind-pill kind-{}\">{}</span>\
             <span class=\"lang-pill lang-{}\">{}</span>\
             <code class=\"file-path\" title=\"Click to copy path\">{}</code>\
             <span class=\"stat-clarity\"><span class=\"add-stat\">+{}</span> <span class=\"rem-stat\">-{}</span> {}</span>\
             <span class=\"stat-original\"><span class=\"add-stat\">+{}</span> <span class=\"rem-stat\">-{}</span> {}</span>\
             {}{}\
             </div>\
             <div class=\"file-actions\">\
             <button type=\"button\" class=\"file-toggle\" data-lang=\"{}\">Show {}</button>\
             <label class=\"viewed-label\"><input type=\"checkbox\" class=\"viewed-cb\" /> Viewed</label>\
             </div>\
             </div>\n",
            kind_label,
            escape_html(kind_label),
            lang_slug,
            escape_html(&lang_name),
            escape_html(&d.display_path),
            disp_a,
            disp_r,
            render_diffstat_blocks(disp_a, disp_r),
            d.original_added_lines,
            d.original_removed_lines,
            render_diffstat_blocks(d.original_added_lines, d.original_removed_lines),
            moved_badge,
            impact_html,
            escape_html(&lang_name),
            escape_html(&lang_name)
        ));
        let file_summary_text = effective_file_summary_plain(idx, &visible, &mirrors);
        if !file_summary_text.is_empty() {
            let mirror_jump = if let Some(&orig_idx) = mirrors.get(&idx) {
                format!(
                    " <button type=\"button\" class=\"mirror-jump\" data-nav-file=\"file-{}\">Jump to original &rarr;</button>",
                    orig_idx
                )
            } else {
                String::new()
            };
            body.push_str(&format!(
                "<div class=\"file-summary\"><strong>What changed:</strong> {}{}</div>\n",
                escape_html(&file_summary_text),
                mirror_jump
            ));
        }
        if !d.semantic_proofs.is_empty() {
            body.push_str(&format!(
                "<div class=\"file-summary\"><strong>Formal Semantic Diff ({}):</strong><ul>",
                escape_html(opts.solver.as_str())
            ));
            for sp in &d.semantic_proofs {
                body.push_str(&format!(
                    "<li><code>{}</code></li>",
                    escape_html(&sp.format_summary())
                ));
            }
            body.push_str("</ul></div>\n");
        }

        body.push_str("<div class=\"file-body\">\n<div class=\"panes\">\n");
        // Clarity diff pane
        body.push_str(&format!(
            "<div class=\"pane pane-clarity\"><div class=\"pane-label\"><span>Clarity</span><span class=\"pane-stat\"><span class=\"add-stat\">+{}</span> <span class=\"rem-stat\">-{}</span></span></div>",
            disp_a, disp_r
        ));
        let owned_hunks: Vec<DiffHunk> = hunks.into_iter().cloned().collect();
        let proof = evidence(d);
        if let Evidence::Comparison(ref example) = proof
            && !opts.full
        {
            body.push_str(&format!("<pre style=\"white-space:pre-wrap;padding:1em\">{}</pre><details><summary>Translated lines</summary>",escape_html(example)));
        }
        render_html_hunks(
            &mut body,
            &owned_hunks,
            "No difference in translated lines.",
            "clarity",
        );
        if matches!(proof, Evidence::Comparison(_)) && !opts.full {
            body.push_str("</details>");
        }
        if let Evidence::Source(reason) = proof {
            body.push_str(&format!(
                "<div class=\"file-summary\">{reason} Check the original change.</div>"
            ));
            render_html_hunks(&mut body, &d.original_hunks, "", lang_slug);
        }
        body.push_str("</div>\n");

        // Original language diff pane
        body.push_str(&format!(
            "<div class=\"pane pane-original\"><div class=\"pane-label\"><span>{}</span><span class=\"pane-stat\"><span class=\"add-stat\">+{}</span> <span class=\"rem-stat\">-{}</span></span></div>",
            escape_html(&lang_name),
            d.original_added_lines,
            d.original_removed_lines
        ));
        render_html_hunks(&mut body, &d.original_hunks, "No diff in source file.", lang_slug);
        body.push_str("</div>\n");

        body.push_str("</div>\n");
        render_html_warnings(&mut body, &d.warnings);
        body.push_str("</div>\n</section>\n");
    }
    body.push_str("</main>\n</div>\n");
    wrap_html_doc("Clarity Diff Review", &body, "clarity")
}

fn render_diffstat_blocks(added: usize, removed: usize) -> String {
    let total = added + removed;
    if total == 0 {
        return String::new();
    }
    let blocks = 5usize;
    let add_b = if added == 0 {
        0
    } else {
        ((added * blocks + total / 2) / total).clamp(1, if removed > 0 { blocks - 1 } else { blocks })
    };
    let rem_b = if removed == 0 {
        0
    } else {
        (blocks - add_b).min(removed.max(1))
    };
    let neu_b = blocks.saturating_sub(add_b + rem_b);
    let mut s = String::from("<span class=\"diffstat\" aria-hidden=\"true\">");
    for _ in 0..add_b {
        s.push_str("<i class=\"ds-a\"></i>");
    }
    for _ in 0..rem_b {
        s.push_str("<i class=\"ds-r\"></i>");
    }
    for _ in 0..neu_b {
        s.push_str("<i class=\"ds-n\"></i>");
    }
    s.push_str("</span>");
    s
}

fn render_html_code_table(body: &mut String, code: &str, lang: &str) {
    body.push_str(&format!(
        "<div class=\"diff-scroll\"><table class=\"diff-table\" data-code-lang=\"{}\"><tbody>",
        lang
    ));
    for (idx, line) in code.lines().enumerate() {
        body.push_str(&format!(
            "<tr class=\"ctx\"><td class=\"ln ln-new\">{}</td><td class=\"code-cell\">{}</td></tr>",
            idx + 1,
            escape_html(line)
        ));
    }
    body.push_str("</tbody></table></div>");
}

fn render_html_hunks(body: &mut String, hunks: &[DiffHunk], empty_msg: &str, lang: &str) {
    if hunks.is_empty() {
        body.push_str(&format!("<p class=\"muted\">{}</p>", escape_html(empty_msg)));
        return;
    }
    body.push_str(&format!(
        "<div class=\"diff-scroll\"><table class=\"diff-table\" data-code-lang=\"{}\"><tbody>",
        lang
    ));
    for h in hunks {
        let hunk_kind = if h.is_import_only { "imports" } else { "code" };
        let human_label = format_html_hunk_label(h);
        let raw_range = format!(
            "@@ -{},{} +{},{} @@",
            h.old_start, h.old_count, h.new_start, h.new_count
        );
        body.push_str(&format!(
            "<tr class=\"hunk-row\" data-hunk-kind=\"{}\"><td class=\"ln ln-hunk\" colspan=\"2\">&#8942;</td><td class=\"hunk-code\" colspan=\"2\" title=\"{}\"><span class=\"hunk-ctx\">{}</span></td></tr>",
            hunk_kind,
            escape_html(&raw_range),
            escape_html(&human_label)
        ));
        let mut old_ln = h.old_start;
        let mut new_ln = h.new_start;
        for line in &h.lines {
            match line {
                DiffLine::Context(s) => {
                    body.push_str(&format!(
                        "<tr class=\"ctx\" data-hunk-kind=\"{}\"><td class=\"ln ln-old\">{}</td><td class=\"ln ln-new\">{}</td><td class=\"sign\"> </td><td class=\"code-cell\">{}</td></tr>",
                        hunk_kind,
                        old_ln,
                        new_ln,
                        escape_html(s)
                    ));
                    old_ln += 1;
                    new_ln += 1;
                }
                DiffLine::Added(s) => {
                    body.push_str(&format!(
                        "<tr class=\"add\" data-hunk-kind=\"{}\"><td class=\"ln ln-old\"></td><td class=\"ln ln-new\">{}</td><td class=\"sign\">+</td><td class=\"code-cell\">{}</td></tr>",
                        hunk_kind,
                        new_ln,
                        escape_html(s)
                    ));
                    new_ln += 1;
                }
                DiffLine::Removed(s) => {
                    body.push_str(&format!(
                        "<tr class=\"rem\" data-hunk-kind=\"{}\"><td class=\"ln ln-old\">{}</td><td class=\"ln ln-new\"></td><td class=\"sign\">-</td><td class=\"code-cell\">{}</td></tr>",
                        hunk_kind,
                        old_ln,
                        escape_html(s)
                    ));
                    old_ln += 1;
                }
                DiffLine::Note(s) => {
                    body.push_str(&format!(
                        "<tr class=\"note-row\" data-hunk-kind=\"{}\"><td class=\"ln ln-old\"></td><td class=\"ln ln-new\"></td><td class=\"sign\">~</td><td class=\"note-cell\">{}</td></tr>",
                        hunk_kind,
                        escape_html(s)
                    ));
                }
            }
        }
    }
    body.push_str("</tbody></table></div>");
}

fn render_html_warnings(body: &mut String, warnings: &[(usize, String)]) {
    if warnings.is_empty() {
        return;
    }
    body.push_str(&format!(
        "<details class=\"notes\"><summary>{} translation note{}</summary><ul>",
        warnings.len(),
        if warnings.len() == 1 { "" } else { "s" }
    ));
    for (line, msg) in warnings {
        body.push_str(&format!(
            "<li><strong>Line {}:</strong> {}</li>",
            line,
            escape_html(msg)
        ));
    }
    body.push_str("</ul></details>\n");
}

fn render_html_topbar(title: &str, pills_html: &str) -> String {
    format!(
        "<header class=\"topbar\">\
         <div class=\"brand\">\
         <span class=\"logo\" aria-hidden=\"true\"><svg width=\"22\" height=\"22\" viewBox=\"0 0 24 24\" fill=\"none\"><rect x=\"2\" y=\"2\" width=\"20\" height=\"20\" rx=\"6\" fill=\"url(#cg)\"/><path d=\"M8 12.5L10.8 15.3L16.5 9.2\" stroke=\"white\" stroke-width=\"2.4\" stroke-linecap=\"round\" stroke-linejoin=\"round\"/><defs><linearGradient id=\"cg\" x1=\"2\" y1=\"2\" x2=\"22\" y2=\"22\"><stop stop-color=\"#38bdf8\"/><stop offset=\"1\" stop-color=\"#6366f1\"/></linearGradient></defs></svg></span>\
         <h1>{}</h1>\
         </div>\
         <div class=\"summary-pills\">{}</div>\
         </header>\n",
        escape_html(title),
        pills_html
    )
}

fn render_html_toolbar(
    orig_label: &str,
    active: &str,
    file_count: usize,
    langs: &[DiffLanguage],
    has_tests: bool,
    has_imports: bool,
    has_deleted: bool,
) -> String {
    let cls = |v: &str| if v == active { " active" } else { "" };
    let mut lang_filters = String::new();
    if langs.len() > 1 {
        lang_filters.push_str("<div class=\"lang-filters\" role=\"group\" aria-label=\"Filter by language\">");
        lang_filters.push_str("<button type=\"button\" class=\"chip active\" data-filter-lang=\"all\">All</button>");
        for l in langs {
            lang_filters.push_str(&format!(
                "<button type=\"button\" class=\"chip\" data-filter-lang=\"{}\">{}</button>",
                l.as_str(),
                escape_html(&capitalize_lang(*l))
            ));
        }
        lang_filters.push_str("</div>");
    }
    let mut focus_chips = String::new();
    if has_tests || has_imports || has_deleted {
        focus_chips.push_str("<div class=\"focus-filters\" role=\"group\" aria-label=\"Review focus filters\">");
        if has_tests {
            focus_chips.push_str("<button type=\"button\" class=\"chip\" id=\"toggle-prod-only\" title=\"Hide test and spec files\">Prod only</button>");
        }
        if has_imports {
            focus_chips.push_str("<button type=\"button\" class=\"chip\" id=\"toggle-hide-imports\" title=\"Hide import-only hunks\">Hide imports</button>");
        }
        if has_deleted {
            focus_chips.push_str("<button type=\"button\" class=\"chip\" id=\"toggle-hide-deleted\" title=\"Hide deleted files\">Hide deleted</button>");
        }
        focus_chips.push_str("</div>");
    }
    let filter_box = if file_count > 1 {
        "<div class=\"search-wrap\"><input type=\"search\" id=\"file-filter\" placeholder=\"Filter files (/)...\" aria-label=\"Filter files\" /></div>"
    } else {
        ""
    };
    let fold_btn = if file_count > 1 {
        "<button type=\"button\" class=\"tool-btn\" id=\"toggle-fold\" title=\"Collapse or expand all files\">Collapse all</button>"
    } else {
        ""
    };

    format!(
        "<div class=\"toolbar\" role=\"toolbar\" aria-label=\"Review controls\">\
         <div class=\"toolbar-left\">\
         <div class=\"seg\" role=\"group\" aria-label=\"Syntax view toggle\">\
         <button type=\"button\" data-set-view=\"clarity\" class=\"seg-btn{}\">Clarity</button>\
         <button type=\"button\" data-set-view=\"original\" class=\"seg-btn{}\">{}</button>\
         <button type=\"button\" data-set-view=\"split\" class=\"seg-btn{}\">Side by side</button>\
         </div>\
         {}\
         {}\
         {}\
         </div>\
         <div class=\"toolbar-right\">\
         <button type=\"button\" class=\"tool-btn\" id=\"toggle-guide\" title=\"Toggle Clarity syntax &amp; diff guide (?)\">? Guide</button>\
         {}\
         <button type=\"button\" class=\"tool-btn\" id=\"toggle-wrap\" title=\"Toggle line wrapping (w)\">Wrap</button>\
         <button type=\"button\" class=\"tool-btn\" id=\"toggle-theme\" title=\"Toggle light / dark theme (t)\">Theme</button>\
         <span class=\"kbd-hint\"><kbd>c</kbd> Clarity &middot; <kbd>o</kbd> {} &middot; <kbd>s</kbd> Split &middot; <kbd>?</kbd> Guide</span>\
         </div>\
         </div>\n",
        cls("clarity"),
        cls("original"),
        escape_html(orig_label),
        cls("split"),
        filter_box,
        lang_filters,
        focus_chips,
        fold_btn,
        escape_html(orig_label)
    )
}

fn collect_unique_languages<I: Iterator<Item = DiffLanguage>>(langs: I) -> Vec<DiffLanguage> {
    let mut out = Vec::new();
    for l in langs {
        if !out.contains(&l) {
            out.push(l);
        }
    }
    out
}

fn capitalize_lang(lang: DiffLanguage) -> String {
    let DiffLanguage::Translated(lang) = lang else {
        return "Clarity".into();
    };
    match lang {
        SourceLanguage::TypeScript => "TypeScript".to_string(),
        SourceLanguage::Go => "Go".to_string(),
        SourceLanguage::Rust => "Rust".to_string(),
    }
}

fn single_language_label<I: Iterator<Item = DiffLanguage>>(mut langs: I) -> String {
    let Some(first) = langs.next() else {
        return "Original".to_string();
    };
    if langs.all(|l| l == first) {
        capitalize_lang(first)
    } else {
        "Original".to_string()
    }
}

fn wrap_html_doc(title: &str, body: &str, default_view: &str) -> String {
    format!(
        r#"<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width, initial-scale=1" />
<title>{title}</title>
<style>
  :root {{
    color-scheme: light dark;
    --bg: #f8fafc;
    --surface: #ffffff;
    --surface-2: #f1f5f9;
    --border: #e2e8f0;
    --border-strong: #cbd5e1;
    --text: #0f172a;
    --text-muted: #64748b;
    --accent: #0284c7;
    --accent-soft: rgba(2, 132, 199, 0.12);
    --add-bg: rgba(34, 197, 94, 0.13);
    --add-gutter: rgba(34, 197, 94, 0.22);
    --add-mark: rgba(34, 197, 94, 0.34);
    --add-text: #15803d;
    --rem-bg: rgba(239, 68, 68, 0.12);
    --rem-gutter: rgba(239, 68, 68, 0.20);
    --rem-mark: rgba(239, 68, 68, 0.32);
    --rem-text: #b91c1c;
    --hunk-bg: rgba(2, 132, 199, 0.09);
    --hunk-text: #0369a1;
    --tok-kw: #7c3aed;
    --tok-ty: #0369a1;
    --tok-str: #0f766e;
    --tok-num: #c2410c;
    --tok-com: #64748b;
    --shadow: 0 1px 2px rgba(15, 23, 42, 0.06), 0 4px 12px rgba(15, 23, 42, 0.04);
  }}
  @media (prefers-color-scheme: dark) {{
    :root:not([data-theme="light"]) {{
      --bg: #0b111a;
      --surface: #111824;
      --surface-2: #182232;
      --border: #243044;
      --border-strong: #334155;
      --text: #e2e8f0;
      --text-muted: #94a3b8;
      --accent: #38bdf8;
      --accent-soft: rgba(56, 189, 248, 0.14);
      --add-bg: rgba(34, 197, 94, 0.14);
      --add-gutter: rgba(34, 197, 94, 0.24);
      --add-mark: rgba(34, 197, 94, 0.38);
      --add-text: #4ade80;
      --rem-bg: rgba(248, 113, 113, 0.14);
      --rem-gutter: rgba(248, 113, 113, 0.22);
      --rem-mark: rgba(248, 113, 113, 0.38);
      --rem-text: #f87171;
      --hunk-bg: rgba(56, 189, 248, 0.11);
      --hunk-text: #7dd3fc;
      --tok-kw: #c084fc;
      --tok-ty: #38bdf8;
      --tok-str: #34d399;
      --tok-num: #fb923c;
      --tok-com: #64748b;
      --shadow: 0 1px 3px rgba(0, 0, 0, 0.35), 0 8px 24px rgba(0, 0, 0, 0.25);
    }}
  }}
  :root[data-theme="dark"] {{
    --bg: #0b111a;
    --surface: #111824;
    --surface-2: #182232;
    --border: #243044;
    --border-strong: #334155;
    --text: #e2e8f0;
    --text-muted: #94a3b8;
    --accent: #38bdf8;
    --accent-soft: rgba(56, 189, 248, 0.14);
    --add-bg: rgba(34, 197, 94, 0.14);
    --add-gutter: rgba(34, 197, 94, 0.24);
    --add-mark: rgba(34, 197, 94, 0.38);
    --add-text: #4ade80;
    --rem-bg: rgba(248, 113, 113, 0.14);
    --rem-gutter: rgba(248, 113, 113, 0.22);
    --rem-mark: rgba(248, 113, 113, 0.38);
    --rem-text: #f87171;
    --hunk-bg: rgba(56, 189, 248, 0.11);
    --hunk-text: #7dd3fc;
    --tok-kw: #c084fc;
    --tok-ty: #38bdf8;
    --tok-str: #34d399;
    --tok-num: #fb923c;
    --tok-com: #64748b;
    --shadow: 0 1px 3px rgba(0, 0, 0, 0.35), 0 8px 24px rgba(0, 0, 0, 0.25);
  }}
  * {{ box-sizing: border-box; }}
  body {{
    margin: 0;
    background: var(--bg);
    color: var(--text);
    font-family: Inter, ui-sans-serif, system-ui, -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif;
    line-height: 1.5;
    -webkit-font-smoothing: antialiased;
  }}
  .page {{ max-width: 1480px; margin: 0 auto; padding: 20px 22px 64px; }}
  .topbar {{
    display: flex; align-items: center; justify-content: space-between;
    gap: 14px; flex-wrap: wrap; margin-bottom: 14px;
  }}
  .brand {{ display: flex; align-items: center; gap: 10px; }}
  .logo {{ display: inline-flex; }}
  h1 {{ font-size: 1.25rem; font-weight: 700; letter-spacing: -0.02em; margin: 0; }}
  .summary-pills {{ display: flex; gap: 8px; flex-wrap: wrap; align-items: center; }}
  .pill {{
    display: inline-flex; align-items: center; gap: 6px;
    padding: 4px 10px; border-radius: 999px; font-size: 0.82rem;
    background: var(--surface); border: 1px solid var(--border);
    color: var(--text-muted);
  }}
  .pill strong {{ color: var(--text); }}
  .pill-accent {{ color: var(--accent); border-color: var(--accent-soft); background: var(--accent-soft); font-weight: 600; }}
  .pill-progress {{ font-variant-numeric: tabular-nums; }}
  .toolbar {{
    display: flex; align-items: center; justify-content: space-between; gap: 12px; flex-wrap: wrap;
    position: sticky; top: 0; z-index: 30;
    padding: 10px 14px; margin: 0 0 18px;
    background: color-mix(in srgb, var(--surface) 88%, transparent);
    backdrop-filter: blur(12px); -webkit-backdrop-filter: blur(12px);
    border: 1px solid var(--border); border-radius: 12px; box-shadow: var(--shadow);
  }}
  .toolbar-left, .toolbar-right {{ display: flex; align-items: center; gap: 10px; flex-wrap: wrap; }}
  .seg {{
    display: inline-flex; background: var(--surface-2); padding: 3px;
    border-radius: 9px; border: 1px solid var(--border);
  }}
  .seg-btn {{
    appearance: none; border: 0; background: transparent; color: var(--text-muted);
    padding: 5px 13px; border-radius: 6px; font-size: 0.85rem; font-weight: 600; cursor: pointer;
    transition: background 0.15s, color 0.15s;
  }}
  .seg-btn:hover {{ color: var(--text); }}
  .seg-btn.active {{ background: var(--accent); color: #ffffff; box-shadow: 0 1px 3px rgba(0,0,0,0.2); }}
  .search-wrap input {{
    background: var(--surface-2); color: var(--text); border: 1px solid var(--border);
    border-radius: 8px; padding: 6px 11px; font-size: 0.84rem; width: 200px; outline: none;
  }}
  .search-wrap input:focus {{ border-color: var(--accent); box-shadow: 0 0 0 3px var(--accent-soft); }}
  .lang-filters, .focus-filters {{ display: inline-flex; gap: 4px; flex-wrap: wrap; }}
  .nav-group {{
    font-size: 0.68rem; font-weight: 700; text-transform: uppercase; letter-spacing: 0.06em;
    color: var(--text-muted); padding: 10px 8px 4px; margin-top: 2px;
  }}
  .nav-group.hidden {{ display: none; }}
  .digest-card {{
    background: var(--surface); border: 1px solid var(--border); border-radius: 12px;
    overflow: hidden; box-shadow: var(--shadow);
  }}
  .digest-head {{
    display: flex; align-items: center; justify-content: space-between; gap: 10px; flex-wrap: wrap;
    padding: 10px 14px; background: var(--surface-2); border-bottom: 1px solid var(--border);
    font-size: 0.85rem;
  }}
  .digest-sub {{ font-size: 0.76rem; color: var(--text-muted); }}
  .digest-rows {{ display: flex; flex-direction: column; }}
  .digest-row {{
    appearance: none; border: 0; border-bottom: 1px solid var(--border); background: transparent;
    width: 100%; text-align: left; font: inherit; color: var(--text); cursor: pointer;
    display: grid; grid-template-columns: 118px minmax(180px, 1.2fr) minmax(0, 1.5fr) auto;
    gap: 10px; align-items: center; padding: 7px 14px; font-size: 0.8rem;
  }}
  .digest-row:last-child {{ border-bottom: 0; }}
  .digest-row:hover {{ background: var(--surface-2); }}
  .digest-row.hidden {{ display: none; }}
  .digest-path {{
    font-family: "JetBrains Mono", ui-monospace, SFMono-Regular, Menlo, monospace;
    font-size: 0.78rem; overflow: hidden; text-overflow: ellipsis; white-space: nowrap;
  }}
  .digest-syms {{ display: flex; gap: 4px; flex-wrap: wrap; min-width: 0; }}
  .digest-desc {{ display: flex; align-items: center; gap: 6px; flex-wrap: wrap; min-width: 0; color: var(--text); font-size: 0.81rem; line-height: 1.4; }}
  .highlight-list {{
    margin: 0; padding: 10px 16px 10px 30px; border-bottom: 1px solid var(--border);
    background: color-mix(in srgb, var(--accent-soft) 35%, var(--surface));
    font-size: 0.83rem; display: flex; flex-direction: column; gap: 4px;
  }}
  .highlight-list li {{ color: var(--text); }}
  .file-summary {{
    padding: 8px 14px; font-size: 0.83rem; color: var(--text);
    background: color-mix(in srgb, var(--surface-2) 70%, var(--surface));
    border-bottom: 1px solid var(--border); display: flex; align-items: center; gap: 8px; flex-wrap: wrap;
  }}
  .file-summary strong {{ color: var(--text-muted); font-weight: 600; }}
  .mirror-jump {{
    appearance: none; border: 1px solid var(--border); background: var(--surface); color: var(--accent);
    border-radius: 6px; padding: 2px 8px; font-size: 0.76rem; font-weight: 600; cursor: pointer;
  }}
  .mirror-jump:hover {{ border-color: var(--accent); }}
  .impact-tag {{
    font-size: 0.67rem; font-weight: 700; text-transform: uppercase; letter-spacing: 0.04em;
    padding: 2px 6px; border-radius: 5px; white-space: nowrap;
  }}
  .impact-api {{ background: rgba(245, 158, 11, 0.16); color: #b45309; }}
  .impact-entity {{ background: rgba(236, 72, 153, 0.14); color: #be185d; }}
  .impact-types {{ background: rgba(168, 85, 247, 0.14); color: #7e22ce; }}
  .impact-moved {{ background: rgba(139, 92, 246, 0.14); color: #6d28d9; }}
  .impact-removed {{ background: rgba(239, 68, 68, 0.14); color: var(--rem-text); }}
  .impact-tests {{ background: rgba(20, 184, 166, 0.14); color: #0f766e; }}
  .impact-mirrored {{ background: rgba(59, 130, 246, 0.14); color: #1d4ed8; }}
  :root[data-theme="dark"] .impact-api {{ color: #fbbf24; }}
  :root[data-theme="dark"] .impact-entity {{ color: #f472b6; }}
  :root[data-theme="dark"] .impact-types, :root[data-theme="dark"] .impact-moved {{ color: #c4b5fd; }}
  :root[data-theme="dark"] .impact-tests {{ color: #2dd4bf; }}
  :root[data-theme="dark"] .impact-mirrored {{ color: #93c5fd; }}
  .clarity-guide {{
    margin: 0 0 14px; padding: 10px 14px; border-radius: 10px;
    background: var(--surface); border: 1px solid var(--border-strong); box-shadow: var(--shadow);
    font-size: 0.81rem;
  }}
  .clarity-guide.hidden {{ display: none; }}
  .guide-title {{ margin-bottom: 6px; font-size: 0.82rem; color: var(--text); }}
  .guide-items {{ display: flex; flex-wrap: wrap; gap: 8px 16px; color: var(--text-muted); }}
  .guide-items code {{
    font-family: "JetBrains Mono", ui-monospace, SFMono-Regular, Menlo, monospace;
    background: var(--surface-2); border: 1px solid var(--border); border-radius: 4px;
    padding: 1px 5px; color: var(--text); font-size: 0.78rem;
  }}
  .sym-chip {{
    font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 0.72rem;
    padding: 1px 6px; border-radius: 5px; background: var(--surface-2); border: 1px solid var(--border);
    color: var(--text);
  }}
  .sym-note {{ font-size: 0.75rem; color: var(--text-muted); font-style: italic; }}
  .digest-stat {{ white-space: nowrap; font-variant-numeric: tabular-nums; }}
  .cat-badge {{
    font-size: 0.67rem; font-weight: 700; text-transform: uppercase; letter-spacing: 0.04em;
    padding: 2px 7px; border-radius: 999px; text-align: center; white-space: nowrap;
  }}
  .cat-domain {{ background: rgba(168, 85, 247, 0.14); color: #9333ea; }}
  .cat-impl {{ background: var(--accent-soft); color: var(--accent); }}
  .cat-tests {{ background: rgba(20, 184, 166, 0.14); color: #0d9488; }}
  .cat-deleted {{ background: rgba(239, 68, 68, 0.14); color: var(--rem-text); }}
  .moved-pill {{
    font-size: 0.72rem; font-weight: 600; padding: 2px 7px; border-radius: 999px;
    background: rgba(139, 92, 246, 0.14); color: #7c3aed;
  }}
  tr.note-row td {{
    background: rgba(139, 92, 246, 0.08); color: #7c3aed; font-style: italic;
  }}
  :root[data-theme="dark"] tr.note-row td, :root[data-theme="dark"] .moved-pill {{ color: #c4b5fd; }}
  :root[data-theme="dark"] .cat-domain {{ color: #c084fc; }}
  :root[data-theme="dark"] .cat-tests {{ color: #2dd4bf; }}
  @media (prefers-color-scheme: dark) {{
    :root:not([data-theme="light"]) tr.note-row td, :root:not([data-theme="light"]) .moved-pill {{ color: #c4b5fd; }}
    :root:not([data-theme="light"]) .cat-domain {{ color: #c084fc; }}
    :root:not([data-theme="light"]) .cat-tests {{ color: #2dd4bf; }}
  }}
  tr.note-row .note-cell {{ white-space: pre-wrap; padding: 2px 12px 2px 4px; }}
  body.hide-imports tr[data-hunk-kind="imports"] {{ display: none; }}
  .chip, .tool-btn {{
    appearance: none; background: var(--surface-2); color: var(--text-muted);
    border: 1px solid var(--border); border-radius: 7px; padding: 5px 10px;
    font-size: 0.8rem; font-weight: 500; cursor: pointer; transition: all 0.14s;
  }}
  .chip:hover, .tool-btn:hover {{ color: var(--text); border-color: var(--border-strong); }}
  .chip.active, .tool-btn.active {{ background: var(--accent-soft); color: var(--accent); border-color: var(--accent); }}
  .kbd-hint {{ font-size: 0.78rem; color: var(--text-muted); }}
  kbd {{
    border: 1px solid var(--border-strong); background: var(--surface-2); color: var(--text);
    border-radius: 4px; padding: 1px 5px; font-size: 0.74rem; font-family: ui-monospace, SFMono-Regular, Menlo, monospace;
  }}
  .workspace.has-sidebar {{ display: grid; grid-template-columns: 260px minmax(0, 1fr); gap: 18px; align-items: start; }}
  .sidebar {{
    position: sticky; top: 72px; max-height: calc(100vh - 92px); overflow-y: auto;
    background: var(--surface); border: 1px solid var(--border); border-radius: 12px;
    padding: 10px; box-shadow: var(--shadow);
  }}
  .sidebar-title {{
    font-size: 0.72rem; font-weight: 700; text-transform: uppercase; letter-spacing: 0.06em;
    color: var(--text-muted); padding: 4px 8px 8px;
  }}
  .file-nav {{ display: flex; flex-direction: column; gap: 2px; }}
  .nav-item {{
    appearance: none; border: 0; background: transparent; width: 100%; text-align: left;
    font: inherit; cursor: pointer;
    display: flex; align-items: center; gap: 8px; padding: 6px 8px; border-radius: 7px;
    text-decoration: none; color: var(--text); font-size: 0.81rem;
  }}
  .nav-item:hover {{ background: var(--surface-2); }}
  .nav-item.active {{ background: var(--accent-soft); color: var(--accent); }}
  .nav-item.is-viewed {{ opacity: 0.52; text-decoration: line-through; }}
  .nav-item.hidden {{ display: none; }}
  .nav-path {{ overflow: hidden; text-overflow: ellipsis; white-space: nowrap; flex: 1; font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 0.78rem; }}
  .nav-stats {{ font-size: 0.74rem; white-space: nowrap; font-variant-numeric: tabular-nums; }}
  .lang-dot {{ width: 8px; height: 8px; border-radius: 50%; flex-shrink: 0; }}
  .lang-dot.lang-rust {{ background: #f97316; }}
  .lang-dot.lang-typescript {{ background: #3b82f6; }}
  .lang-dot.lang-go {{ background: #06b6d4; }}
  .files {{ min-width: 0; display: flex; flex-direction: column; gap: 16px; }}
  .file {{
    background: var(--surface); border: 1px solid var(--border); border-radius: 12px;
    overflow: hidden; box-shadow: var(--shadow); scroll-margin-top: 76px;
    transition: border-color 0.2s ease, box-shadow 0.2s ease;
  }}
  .file.is-focused {{ border-color: var(--accent); box-shadow: 0 0 0 2px var(--accent-soft), var(--shadow); }}
  .file.hidden {{ display: none; }}
  .file.is-collapsed .file-body {{ display: none; }}
  .file.is-collapsed .collapse-btn {{ transform: rotate(-90deg); }}
  .file.is-viewed .file-header {{ opacity: 0.72; }}
  .file-header {{
    display: flex; align-items: center; justify-content: space-between; gap: 10px; flex-wrap: wrap;
    padding: 10px 14px; background: var(--surface-2); border-bottom: 1px solid var(--border);
  }}
  .file.is-collapsed .file-header {{ border-bottom: 0; }}
  .file-title {{ display: flex; align-items: center; gap: 8px; flex-wrap: wrap; min-width: 0; }}
  .collapse-btn {{
    appearance: none; border: 0; background: transparent; color: var(--text-muted);
    cursor: pointer; font-size: 0.9rem; width: 22px; height: 22px; border-radius: 5px;
    display: inline-flex; align-items: center; justify-content: center; transition: transform 0.15s;
  }}
  .collapse-btn:hover {{ background: var(--border); color: var(--text); }}
  .file-path {{
    font-family: "JetBrains Mono", ui-monospace, SFMono-Regular, Menlo, monospace;
    font-size: 0.88rem; font-weight: 600; color: var(--text); cursor: pointer;
    padding: 2px 5px; border-radius: 5px; word-break: break-all;
  }}
  .file-path:hover {{ background: var(--border); }}
  .kind-pill, .lang-pill {{
    font-size: 0.7rem; font-weight: 700; text-transform: uppercase; letter-spacing: 0.04em;
    padding: 2px 7px; border-radius: 999px;
  }}
  .kind-added {{ background: rgba(34,197,94,0.16); color: var(--add-text); }}
  .kind-modified {{ background: var(--accent-soft); color: var(--accent); }}
  .kind-deleted {{ background: rgba(239,68,68,0.16); color: var(--rem-text); }}
  .kind-renamed {{ background: rgba(168,85,247,0.16); color: #a855f7; }}
  .lang-pill.lang-rust {{ background: rgba(249,115,22,0.15); color: #ea580c; }}
  .lang-pill.lang-typescript {{ background: rgba(59,130,246,0.15); color: #2563eb; }}
  .lang-pill.lang-go {{ background: rgba(6,182,212,0.15); color: #0891b2; }}
  :root[data-theme="dark"] .lang-pill.lang-rust {{ color: #fb923c; }}
  :root[data-theme="dark"] .lang-pill.lang-typescript {{ color: #60a5fa; }}
  :root[data-theme="dark"] .lang-pill.lang-go {{ color: #22d3ee; }}
  @media (prefers-color-scheme: dark) {{
    :root:not([data-theme="light"]) .lang-pill.lang-rust {{ color: #fb923c; }}
    :root:not([data-theme="light"]) .lang-pill.lang-typescript {{ color: #60a5fa; }}
    :root:not([data-theme="light"]) .lang-pill.lang-go {{ color: #22d3ee; }}
  }}
  .file-actions {{ display: flex; align-items: center; gap: 10px; }}
  .file-toggle {{
    appearance: none; border: 1px solid var(--border-strong); background: var(--surface);
    color: var(--text); border-radius: 7px; padding: 4px 10px; font-size: 0.8rem; font-weight: 600; cursor: pointer;
  }}
  .file-toggle:hover {{ border-color: var(--accent); color: var(--accent); }}
  .viewed-label {{
    display: inline-flex; align-items: center; gap: 5px; font-size: 0.8rem;
    color: var(--text-muted); cursor: pointer; user-select: none;
  }}
  .diffstat {{ display: inline-flex; gap: 2px; vertical-align: middle; margin-left: 4px; }}
  .diffstat i {{ display: inline-block; width: 7px; height: 7px; border-radius: 2px; }}
  .ds-a {{ background: #22c55e; }}
  .ds-r {{ background: #ef4444; }}
  .ds-n {{ background: var(--border-strong); }}
  .add-stat {{ color: var(--add-text); font-weight: 700; font-size: 0.82rem; font-variant-numeric: tabular-nums; }}
  .rem-stat {{ color: var(--rem-text); font-weight: 700; font-size: 0.82rem; font-variant-numeric: tabular-nums; }}
  .panes {{ display: grid; grid-template-columns: 1fr; }}
  .pane {{ min-width: 0; }}
  .pane-label {{
    display: flex; align-items: center; justify-content: space-between;
    padding: 6px 14px; font-size: 0.72rem; font-weight: 700; text-transform: uppercase;
    letter-spacing: 0.06em; color: var(--text-muted); background: color-mix(in srgb, var(--surface-2) 55%, var(--surface));
    border-bottom: 1px solid var(--border);
  }}
  body[data-view="clarity"] .pane-original {{ display: none; }}
  body[data-view="clarity"] .stat-original {{ display: none; }}
  body[data-view="original"] .pane-clarity {{ display: none; }}
  body[data-view="original"] .stat-clarity {{ display: none; }}
  body[data-view="split"] .panes {{ grid-template-columns: 1fr 1fr; }}
  body[data-view="split"] .pane-clarity {{ border-right: 1px solid var(--border); }}
  body[data-view="split"] .file-toggle {{ display: none; }}
  .file[data-file-view="clarity"] .pane-clarity {{ display: block; }}
  .file[data-file-view="clarity"] .pane-original {{ display: none; }}
  .file[data-file-view="clarity"] .stat-clarity {{ display: inline; }}
  .file[data-file-view="clarity"] .stat-original {{ display: none; }}
  .file[data-file-view="original"] .pane-original {{ display: block; }}
  .file[data-file-view="original"] .pane-clarity {{ display: none; }}
  .file[data-file-view="original"] .stat-original {{ display: inline; }}
  .file[data-file-view="original"] .stat-clarity {{ display: none; }}
  .diff-scroll {{ overflow-x: auto; }}
  .diff-table {{
    width: 100%; border-collapse: collapse;
    font-family: "JetBrains Mono", ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
    font-size: 0.83rem; line-height: 1.55; tab-size: 4;
  }}
  .diff-table td {{ padding: 0 8px; vertical-align: top; }}
  .ln {{
    width: 1%; min-width: 44px; text-align: right; color: var(--text-muted); opacity: 0.72;
    user-select: none; -webkit-user-select: none; font-variant-numeric: tabular-nums;
    border-right: 1px solid var(--border); padding: 0 8px;
  }}
  .sign {{
    width: 1%; min-width: 22px; text-align: center; font-weight: 700;
    user-select: none; -webkit-user-select: none; padding: 0 4px;
  }}
  .code-cell {{ white-space: pre; padding: 0 12px 0 4px; }}
  body.wrap-lines .code-cell {{ white-space: pre-wrap; word-break: break-word; }}
  tr.hunk-row td {{ background: var(--hunk-bg); color: var(--hunk-text); padding: 4px 10px; font-size: 0.78rem; font-weight: 600; }}
  tr.hunk-row .ln-hunk {{ text-align: center; opacity: 0.7; }}
  .hunk-ctx {{ margin-left: 8px; font-weight: 500; opacity: 0.85; }}
  tr.add td.code-cell, tr.add td.sign {{ background: var(--add-bg); }}
  tr.add td.ln {{ background: var(--add-gutter); color: var(--add-text); opacity: 1; }}
  tr.add td.sign {{ color: var(--add-text); }}
  tr.rem td.code-cell, tr.rem td.sign {{ background: var(--rem-bg); }}
  tr.rem td.ln {{ background: var(--rem-gutter); color: var(--rem-text); opacity: 1; }}
  tr.rem td.sign {{ color: var(--rem-text); }}
  mark.hl-add {{ background: var(--add-mark); color: inherit; border-radius: 3px; padding: 0 1px; }}
  mark.hl-rem {{ background: var(--rem-mark); color: inherit; border-radius: 3px; padding: 0 1px; }}
  .tok-kw {{ color: var(--tok-kw); font-weight: 600; }}
  .tok-ty {{ color: var(--tok-ty); }}
  .tok-str {{ color: var(--tok-str); }}
  .tok-num {{ color: var(--tok-num); }}
  .tok-com {{ color: var(--tok-com); font-style: italic; }}
  .muted {{ padding: 14px 16px; color: var(--text-muted); font-style: italic; margin: 0; font-size: 0.86rem; }}
  .notes {{ border-top: 1px solid var(--border); padding: 8px 14px; font-size: 0.82rem; color: var(--text-muted); background: var(--surface-2); }}
  .notes summary {{ cursor: pointer; font-weight: 600; }}
  .notes ul {{ margin: 6px 0 2px 18px; padding: 0; }}
  .empty-state {{
    text-align: center; padding: 48px 24px; background: var(--surface);
    border: 1px dashed var(--border-strong); border-radius: 12px; color: var(--text-muted);
  }}
  @media (max-width: 1020px) {{
    .workspace.has-sidebar {{ grid-template-columns: 1fr; }}
    .sidebar {{ position: static; max-height: 220px; }}
  }}
  @media (max-width: 860px) {{
    body[data-view="split"] .panes {{ grid-template-columns: 1fr; }}
    body[data-view="split"] .pane-clarity {{ border-right: 0; border-bottom: 1px solid var(--border); }}
    .kbd-hint {{ display: none; }}
  }}
</style>
</head>
<body data-view="{default_view}">
<div class="page">
{body}
</div>
<script>
(() => {{
  const root = document.documentElement;
  const savedTheme = (() => {{ try {{ return localStorage.getItem('clarity-diff-theme'); }} catch {{ return null; }} }})();
  if (savedTheme === 'dark' || savedTheme === 'light') root.dataset.theme = savedTheme;

  const setGlobalView = (view) => {{
    document.body.dataset.view = view;
    document.querySelectorAll('.seg-btn').forEach((btn) => {{
      btn.classList.toggle('active', btn.dataset.setView === view);
    }});
    document.querySelectorAll('.file').forEach((sec) => {{
      delete sec.dataset.fileView;
      const btn = sec.querySelector('.file-toggle');
      if (btn) {{
        btn.textContent = view === 'original' ? 'Show Clarity' : 'Show ' + btn.dataset.lang;
      }}
    }});
  }};
  document.querySelectorAll('.seg-btn').forEach((btn) => {{
    btn.addEventListener('click', () => setGlobalView(btn.dataset.setView));
  }});

  document.querySelectorAll('.file-toggle').forEach((btn) => {{
    btn.addEventListener('click', () => {{
      const sec = btn.closest('.file');
      const current = sec.dataset.fileView || document.body.dataset.view;
      const next = current === 'original' ? 'clarity' : 'original';
      sec.dataset.fileView = next;
      btn.textContent = next === 'original' ? 'Show Clarity' : 'Show ' + btn.dataset.lang;
    }});
  }});

  document.querySelectorAll('.collapse-btn').forEach((btn) => {{
    btn.addEventListener('click', () => btn.closest('.file').classList.toggle('is-collapsed'));
  }});

  document.querySelectorAll('.file-path').forEach((el) => {{
    el.addEventListener('click', () => {{
      const text = el.textContent;
      if (navigator.clipboard) navigator.clipboard.writeText(text).catch(() => {{}});
      const prev = el.title;
      el.title = 'Copied!';
      setTimeout(() => {{ el.title = prev; }}, 1200);
    }});
  }});

  const updateProgress = () => {{
    const all = document.querySelectorAll('.viewed-cb');
    const done = document.querySelectorAll('.viewed-cb:checked').length;
    const badge = document.getElementById('review-progress');
    if (badge) badge.textContent = done + ' / ' + all.length + ' reviewed';
  }};
  document.querySelectorAll('.viewed-cb').forEach((cb) => {{
    cb.addEventListener('change', () => {{
      const sec = cb.closest('.file');
      sec.classList.toggle('is-viewed', cb.checked);
      if (cb.checked) sec.classList.add('is-collapsed');
      const nav = document.querySelector('[data-nav-file="' + sec.id + '"]');
      if (nav) nav.classList.toggle('is-viewed', cb.checked);
      updateProgress();
    }});
  }});

  let activeLang = 'all';
  let prodOnly = false;
  let hideDeleted = false;
  const applyFilters = () => {{
    const q = (document.getElementById('file-filter')?.value || '').trim().toLowerCase();
    const visibleCats = new Set();
    document.querySelectorAll('.file').forEach((sec) => {{
      const cat = sec.dataset.cat || '';
      const matchText = !q || (sec.dataset.path || '').includes(q);
      const matchLang = activeLang === 'all' || sec.dataset.lang === activeLang;
      const matchProd = !prodOnly || (cat !== 'tests' && sec.dataset.test !== 'true');
      const matchDel = !hideDeleted || cat !== 'deleted';
      const show = matchText && matchLang && matchProd && matchDel;
      sec.classList.toggle('hidden', !show);
      if (show && cat) visibleCats.add(cat);
      document.querySelectorAll('[data-nav-file="' + sec.id + '"]').forEach((el) => {{
        el.classList.toggle('hidden', !show);
      }});
    }});
    document.querySelectorAll('.nav-group[data-nav-cat]').forEach((g) => {{
      g.classList.toggle('hidden', !visibleCats.has(g.dataset.navCat));
    }});
  }};
  const filterInput = document.getElementById('file-filter');
  if (filterInput) filterInput.addEventListener('input', applyFilters);
  document.querySelectorAll('[data-filter-lang]').forEach((chip) => {{
    chip.addEventListener('click', () => {{
      activeLang = chip.dataset.filterLang;
      document.querySelectorAll('[data-filter-lang]').forEach((c) => c.classList.toggle('active', c === chip));
      applyFilters();
    }});
  }});
  const prodBtn = document.getElementById('toggle-prod-only');
  if (prodBtn) {{
    prodBtn.addEventListener('click', () => {{
      prodOnly = !prodOnly;
      prodBtn.classList.toggle('active', prodOnly);
      applyFilters();
    }});
  }}
  const hideImportsBtn = document.getElementById('toggle-hide-imports');
  if (hideImportsBtn) {{
    hideImportsBtn.addEventListener('click', () => {{
      const on = document.body.classList.toggle('hide-imports');
      hideImportsBtn.classList.toggle('active', on);
    }});
  }}
  const hideDeletedBtn = document.getElementById('toggle-hide-deleted');
  if (hideDeletedBtn) {{
    hideDeletedBtn.addEventListener('click', () => {{
      hideDeleted = !hideDeleted;
      hideDeletedBtn.classList.toggle('active', hideDeleted);
      applyFilters();
    }});
  }}

  const foldBtn = document.getElementById('toggle-fold');
  if (foldBtn) {{
    let collapsed = false;
    foldBtn.addEventListener('click', () => {{
      collapsed = !collapsed;
      document.querySelectorAll('.file').forEach((f) => f.classList.toggle('is-collapsed', collapsed));
      foldBtn.textContent = collapsed ? 'Expand all' : 'Collapse all';
    }});
  }}

  const guideBtn = document.getElementById('toggle-guide');
  const guidePanel = document.getElementById('clarity-guide');
  const toggleGuide = () => {{
    if (!guidePanel) return;
    const shown = !guidePanel.classList.toggle('hidden');
    if (guideBtn) guideBtn.classList.toggle('active', shown);
  }};
  if (guideBtn) guideBtn.addEventListener('click', toggleGuide);

  const wrapBtn = document.getElementById('toggle-wrap');
  const toggleWrap = () => {{
    const on = document.body.classList.toggle('wrap-lines');
    if (wrapBtn) wrapBtn.classList.toggle('active', on);
  }};
  if (wrapBtn) wrapBtn.addEventListener('click', toggleWrap);

  const themeBtn = document.getElementById('toggle-theme');
  const toggleTheme = () => {{
    const isDark = root.dataset.theme === 'dark' ||
      (!root.dataset.theme && window.matchMedia('(prefers-color-scheme: dark)').matches);
    const next = isDark ? 'light' : 'dark';
    root.dataset.theme = next;
    try {{ localStorage.setItem('clarity-diff-theme', next); }} catch {{}}
  }};
  if (themeBtn) themeBtn.addEventListener('click', toggleTheme);

  let focusIdx = -1;
  const focusSection = (sec) => {{
    if (!sec) return;
    if (sec.classList.contains('is-collapsed')) sec.classList.remove('is-collapsed');
    document.querySelectorAll('.nav-item.active').forEach((n) => n.classList.remove('active'));
    const nav = document.querySelector('[data-nav-file="' + sec.id + '"]');
    if (nav) nav.classList.add('active');
    document.querySelectorAll('.file.is-focused').forEach((f) => f.classList.remove('is-focused'));
    sec.classList.add('is-focused');
    setTimeout(() => sec.classList.remove('is-focused'), 1400);
    const visible = Array.from(document.querySelectorAll('.file:not(.hidden)'));
    const idx = visible.indexOf(sec);
    if (idx >= 0) focusIdx = idx;
    sec.scrollIntoView({{ behavior: 'smooth', block: 'start' }});
  }};
  document.querySelectorAll('.nav-item[data-nav-file], .digest-row[data-nav-file], .mirror-jump[data-nav-file]').forEach((btn) => {{
    btn.addEventListener('click', () => {{
      const sec = document.getElementById(btn.dataset.navFile);
      focusSection(sec);
    }});
  }});
  const jumpFile = (delta) => {{
    const visible = Array.from(document.querySelectorAll('.file:not(.hidden)'));
    if (!visible.length) return;
    focusIdx = Math.max(0, Math.min(visible.length - 1, focusIdx + delta));
    focusSection(visible[focusIdx]);
  }};

  document.addEventListener('keydown', (e) => {{
    if (e.metaKey || e.ctrlKey || e.altKey) return;
    if (document.activeElement && document.activeElement.tagName === 'INPUT') {{
      if (e.key === 'Escape') {{ document.activeElement.value = ''; applyFilters(); document.activeElement.blur(); }}
      return;
    }}
    if (e.key === 'c' || e.key === '1') setGlobalView('clarity');
    else if (e.key === 'o' || e.key === '2') setGlobalView('original');
    else if (e.key === 's' || e.key === '3') setGlobalView('split');
    else if (e.key === 't') toggleTheme();
    else if (e.key === 'w') toggleWrap();
    else if (e.key === '?') toggleGuide();
    else if (e.key === 'j') jumpFile(1);
    else if (e.key === 'k') jumpFile(-1);
    else if (e.key === '/' && filterInput) {{ e.preventDefault(); filterInput.focus(); }}
  }});

  // Lightweight intraline diff + syntax highlighting (zero external dependencies)
  const KW = {{
    clarity: new Set(['pub','public','private','protected','static','readonly','fn','function','record','choice','class','type','const','constant','let','get','async','stream','to','returns','returning','variable','require','always','between','select','order','take','distinct','sum','retry','timeout','together','emitting','fails','with','or','and','not','is','at','least','most','above','below','empty','contains','length','of','value','for','any','like','text','item','in','if','then','else','otherwise','match','check','when','where','anything','while','each','from','through','return','succeed','fail','throw','emit','await','wait','var','mutable','set','add','subtract','increase','decrease','append','remove','send','receive','default','none','some','ok','error','true','false','break','continue','use','as','marked','handling','needs','using','on','create','extending','implementing','satisfying','expand','assert','print','do','keys','values','entries','repeat','times','first','all','field','suite','test','before','after','try','catch','finally','expect','by','into']),
    rust: new Set(['pub','fn','struct','enum','impl','trait','match','let','mut','const','static','mod','use','if','else','for','in','while','loop','return','break','continue','async','await','where','type','as','ref','move','unsafe','extern','macro_rules','true','false','self','Self']),
    typescript: new Set(['export','import','from','default','interface','type','enum','class','abstract','extends','implements','function','async','await','yield','const','let','var','if','else','for','of','in','while','do','switch','case','break','continue','return','try','catch','finally','throw','new','typeof','instanceof','as','satisfies','readonly','public','private','protected','static','true','false','null','undefined']),
    go: new Set(['package','import','type','struct','interface','func','var','const','if','else','for','range','switch','case','default','select','return','break','continue','defer','go','chan','map','make','append','delete','len','true','false','nil','iota'])
  }};
  const TY = new Set(['Int','Integer','Float','Bool','Void','Whole','Decimal','Text','Boolean','Nothing','List','Map','Set','Stream','Channel','Any','optional','Result','Option','Vec','String','Promise','Error','i8','i16','i32','i64','isize','u8','u16','u32','u64','usize','f32','f64','bool','str','string','number','boolean','void','any','unknown','int','int64','float64','error']);

  const esc = (s) => s.replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;');
  const highlightSeg = (text, lang) => {{
    if (!text) return '';
    const kw = KW[lang] || KW.clarity;
    let out = '', i = 0;
    while (i < text.length) {{
      if (text[i] === '/' && text[i+1] === '/') {{
        out += '<span class="tok-com">' + esc(text.slice(i)) + '</span>';
        break;
      }}
      if (text[i] === '"' || text[i] === "'" || text[i] === '`') {{
        const q = text[i]; let j = i + 1;
        while (j < text.length && text[j] !== q) {{ if (text[j] === '\\' && q !== '`') j++; j++; }}
        j = Math.min(text.length, j + 1);
        out += '<span class="tok-str">' + esc(text.slice(i, j)) + '</span>';
        i = j; continue;
      }}
      if (/[0-9]/.test(text[i]) && (i === 0 || !/[A-Za-z0-9_]/.test(text[i-1]))) {{
        let j = i;
        while (j < text.length && /[0-9._]/.test(text[j])) j++;
        out += '<span class="tok-num">' + esc(text.slice(i, j)) + '</span>';
        i = j; continue;
      }}
      if (/[A-Za-z_]/.test(text[i])) {{
        let j = i;
        while (j < text.length && /[A-Za-z0-9_]/.test(text[j])) j++;
        const w = text.slice(i, j);
        if (kw.has(w)) out += '<span class="tok-kw">' + esc(w) + '</span>';
        else if (TY.has(w)) out += '<span class="tok-ty">' + esc(w) + '</span>';
        else out += esc(w);
        i = j; continue;
      }}
      out += esc(text[i]);
      i++;
    }}
    return out;
  }};

  const renderMarked = (text, start, end, cls, lang) => {{
    if (start >= end || (start === 0 && end === text.length)) return highlightSeg(text, lang);
    return highlightSeg(text.slice(0, start), lang) +
      '<mark class="' + cls + '">' + highlightSeg(text.slice(start, end), lang) + '</mark>' +
      highlightSeg(text.slice(end), lang);
  }};

  document.querySelectorAll('.diff-table').forEach((table) => {{
    const lang = table.dataset.codeLang || 'clarity';
    const rows = Array.from(table.querySelectorAll('tbody > tr'));
    let i = 0;
    while (i < rows.length) {{
      if (rows[i].classList.contains('rem')) {{
        const rems = [], adds = [];
        while (i < rows.length && rows[i].classList.contains('rem')) rems.push(rows[i++]);
        while (i < rows.length && rows[i].classList.contains('add')) adds.push(rows[i++]);
        const pairs = Math.min(rems.length, adds.length);
        for (let p = 0; p < pairs; p++) {{
          const rCell = rems[p].querySelector('.code-cell');
          const aCell = adds[p].querySelector('.code-cell');
          const a = rCell.textContent, b = aCell.textContent;
          let pre = 0;
          while (pre < a.length && pre < b.length && a[pre] === b[pre]) pre++;
          let suf = 0;
          while (suf + pre < a.length && suf + pre < b.length && a[a.length - 1 - suf] === b[b.length - 1 - suf]) suf++;
          rCell.innerHTML = renderMarked(a, pre, a.length - suf, 'hl-rem', lang);
          aCell.innerHTML = renderMarked(b, pre, b.length - suf, 'hl-add', lang);
        }}
        for (let r = pairs; r < rems.length; r++) {{
          const c = rems[r].querySelector('.code-cell');
          c.innerHTML = highlightSeg(c.textContent, lang);
        }}
        for (let k = pairs; k < adds.length; k++) {{
          const c = adds[k].querySelector('.code-cell');
          c.innerHTML = highlightSeg(c.textContent, lang);
        }}
      }} else {{
        const c = rows[i].querySelector('.code-cell');
        if (c) c.innerHTML = highlightSeg(c.textContent, lang);
        i++;
      }}
    }}
  }});
}})();
</script>
</body>
</html>
"#,
        title = escape_html(title),
        body = body,
        default_view = default_view
    )
}

fn escape_html(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
}

fn truncate_col(s: &str, max: usize) -> String {
    let expanded = s.replace('\t', "    ");
    if expanded.chars().count() <= max {
        expanded
    } else {
        let mut out: String = expanded.chars().take(max.saturating_sub(1)).collect();
        out.push('…');
        out
    }
}

fn language_from_path(path: &Path) -> Option<SourceLanguage> {
    let name = path.file_name()?.to_str()?;
    if name.ends_with(".d.ts") {
        return None;
    }
    let ext = path.extension()?.to_str()?.to_ascii_lowercase();
    match ext.as_str() {
        "ts" | "tsx" | "mts" | "cts" => Some(SourceLanguage::TypeScript),
        "go" => Some(SourceLanguage::Go),
        "rs" => Some(SourceLanguage::Rust),
        _ => None,
    }
}

fn should_skip_dir(name: &str) -> bool {
    matches!(
        name,
        "node_modules"
            | "target"
            | "dist"
            | "build"
            | ".git"
            | "vendor"
            | "generated"
            | ".next"
            | ".turbo"
            | "coverage"
    )
}

fn collect_reviewable_files(
    root: &Path,
    current: &Path,
    filter: Option<SourceLanguage>,
    out: &mut Vec<(PathBuf, SourceLanguage)>,
) {
    let Ok(entries) = fs::read_dir(current) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    paths.sort();

    for path in paths {
        let name = path
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("");
        if path.is_dir() {
            if !should_skip_dir(name) {
                collect_reviewable_files(root, &path, filter, out);
            }
            continue;
        }
        if name.ends_with(".test.ts") || name.ends_with(".spec.ts") || name.ends_with("_test.go") {
            continue;
        }
        if let Some(lang) = language_from_path(&path) {
            if filter.is_none() || filter == Some(lang) {
                let rel = path.strip_prefix(root).unwrap_or(&path).to_path_buf();
                out.push((rel, lang));
            }
        }
    }
}
