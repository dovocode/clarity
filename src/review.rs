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
}

impl Default for ReviewOptions {
    fn default() -> Self {
        Self {
            from: None,
            format: ReviewFormat::Text,
            side_by_side: false,
            color: false,
            context_lines: 3,
            full: false,
            prod_only: false,
            hide_imports: false,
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

#[derive(Debug, Clone)]
pub struct FileDiffReview {
    pub display_path: String,
    pub language: SourceLanguage,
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
    pub original_hunks: Vec<DiffHunk>,
    pub original_added_lines: usize,
    pub original_removed_lines: usize,
    pub warnings: Vec<(usize, String)>,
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
    language: SourceLanguage,
    before_src: &str,
    after_src: &str,
    kind: DiffKind,
    context_lines: usize,
) -> FileDiffReview {
    let before_clarity = if before_src.trim().is_empty() {
        String::new()
    } else {
        migrate_source(language, before_src).clarity_code
    };
    let (after_clarity, warnings) = if after_src.trim().is_empty() {
        (String::new(), Vec::new())
    } else {
        let m = migrate_source(language, after_src);
        (m.clarity_code, m.warnings)
    };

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

    let (hunks, moved_lines, deleted_summary) = if kind == DiffKind::Deleted && old_lines.len() > 12 {
        let (summary_hunk, summary_line) = summarize_deleted_clarity(&old_lines);
        (vec![summary_hunk], 0, Some(summary_line))
    } else if kind == DiffKind::Modified
        && full_added_lines <= 3
        && full_removed_lines >= 40
        && old_lines.len() >= 40
        && full_removed_lines * 100 >= old_lines.len() * 80
    {
        let (summary_hunk, summary_line) = summarize_deleted_clarity(&old_lines);
        (vec![summary_hunk], 0, Some(format!("emptied: {}", summary_line)))
    } else if kind == DiffKind::Modified {
        let (folded, moved) = fold_moved_blocks(&raw_hunks);
        (folded, moved, None)
    } else {
        (raw_hunks.clone(), 0, None)
    };
    let (added_lines, removed_lines) = count_hunk_changes(&hunks);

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
        original_hunks,
        original_added_lines,
        original_removed_lines,
        warnings,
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

fn classify_file_category(path: &str, kind: DiffKind) -> ReviewCategory {
    if kind == DiffKind::Deleted {
        return ReviewCategory::Deleted;
    }
    let lower = path.to_ascii_lowercase();
    if lower.ends_with(".test.ts")
        || lower.ends_with(".test.tsx")
        || lower.ends_with(".spec.ts")
        || lower.ends_with(".spec.tsx")
        || lower.ends_with("_test.go")
        || lower.ends_with("_tests.rs")
        || lower.contains("/tests/")
        || lower.contains("/__tests__/")
    {
        return ReviewCategory::Tests;
    }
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
        Some(l) => l,
        None => language_from_path(new_path)
            .or_else(|| language_from_path(old_path))
            .ok_or_else(|| {
                format!(
                    "Could not detect language for '{}' / '{}'. Pass --from ts|go|rust.",
                    old_path.display(),
                    new_path.display()
                )
            })?,
    };
    let before = fs::read_to_string(old_path).unwrap_or_default();
    let after = fs::read_to_string(new_path).unwrap_or_default();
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
/// and produces Clarity-syntax unified diffs for every changed TS/Go/Rust file.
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
        let Some(lang) = language_from_path(check_path) else {
            continue;
        };
        if let Some(filter) = from
            && filter != lang
        {
            continue;
        }

        let before_src = if kind == DiffKind::Added {
            String::new()
        } else {
            read_git_content(&git_root, &before_spec, old_path).unwrap_or_default()
        };
        let after_src = if kind == DiffKind::Deleted {
            String::new()
        } else {
            read_git_content(&git_root, &after_spec, new_path).unwrap_or_default()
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
            find_enclosing_decl_header(new_lines, final_new_start.saturating_sub(1))
                .or_else(|| find_enclosing_decl_header(old_lines, final_old_start.saturating_sub(1)))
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
        || (t.starts_with("pub use ") && t.contains(" from "))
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

/// Scans backward from `before_idx` to find the nearest enclosing Clarity or source
/// declaration header (action, record, choice, class, suite, test, fn/func/export)
/// so hunk headers show which declaration each change belongs to.
fn find_enclosing_decl_header(lines: &[&str], before_idx: usize) -> Option<String> {
    if lines.is_empty() || before_idx == 0 {
        return None;
    }
    let start = before_idx.min(lines.len());
    for i in (0..start).rev() {
        let raw = lines[i];
        let trimmed = raw.trim();
        if trimmed.is_empty() || trimmed.starts_with("//") {
            continue;
        }
        let indent = raw.len() - raw.trim_start().len();
        if indent > 4 {
            continue;
        }
        let is_decl = trimmed.starts_with("pub fn ")
            || trimmed.starts_with("pub async fn ")
            || trimmed.starts_with("pub stream fn ")
            || trimmed.starts_with("async fn ")
            || trimmed.starts_with("stream fn ")
            || trimmed.starts_with("pub record ")
            || trimmed.starts_with("pub choice ")
            || trimmed.starts_with("pub class ")
            || trimmed.starts_with("pub type ")
            || trimmed.starts_with("public to ")
            || trimmed.starts_with("public async to ")
            || trimmed.starts_with("public stream to ")
            || trimmed.starts_with("to ")
            || trimmed.starts_with("async to ")
            || trimmed.starts_with("stream to ")
            || trimmed.starts_with("public record ")
            || trimmed.starts_with("record ")
            || trimmed.starts_with("public choice ")
            || trimmed.starts_with("choice ")
            || trimmed.starts_with("public class ")
            || trimmed.starts_with("class ")
            || trimmed.starts_with("public type ")
            || trimmed.starts_with("suite ")
            || trimmed.starts_with("test ")
            || trimmed.starts_with("async test ")
            || trimmed.starts_with("export function ")
            || trimmed.starts_with("export async function ")
            || trimmed.starts_with("export class ")
            || trimmed.starts_with("export interface ")
            || trimmed.starts_with("function ")
            || trimmed.starts_with("async function ")
            || trimmed.starts_with("fn ")
            || trimmed.starts_with("impl ")
            || trimmed.starts_with("func ");
        if is_decl {
            let clean = trimmed.trim_end_matches('{').trim();
            let shortened = if clean.chars().count() > 84 {
                let prefix: String = clean.chars().take(81).collect();
                format!("{}...", prefix)
            } else {
                clean.to_string()
            };
            return Some(shortened);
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
    key_sig: Option<String>,
}

/// Detects multi-line blocks (`>= 4` lines, such as reordered objects, functions, or tests)
/// that were moved within the same file — either verbatim or with `<= 3` line edits — and
/// folds them into crisp `~ moved` notes + only the edited lines.
fn fold_moved_blocks(hunks: &[DiffHunk]) -> (Vec<DiffHunk>, usize) {
    let rem_blocks = extract_candidate_blocks(hunks, false);
    let add_blocks = extract_candidate_blocks(hunks, true);
    if rem_blocks.is_empty() || add_blocks.is_empty() {
        return (hunks.to_vec(), 0);
    }

    let mut matched_add = vec![false; add_blocks.len()];
    // Map `(hunk_idx, line_start)` -> replacement lines
    let mut rem_replacements: HashMap<(usize, usize), (usize, Vec<DiffLine>)> = HashMap::new();
    let mut add_replacements: HashMap<(usize, usize), (usize, Vec<DiffLine>)> = HashMap::new();
    let mut moved_line_count = 0usize;

    // Pass 1: Exact normalized matches
    let mut matched_rem = vec![false; rem_blocks.len()];
    for (ri, rb) in rem_blocks.iter().enumerate() {
        if let Some((ai, ab)) = add_blocks
            .iter()
            .enumerate()
            .find(|(ai, ab)| !matched_add[*ai] && ab.norm_lines == rb.norm_lines)
        {
            matched_rem[ri] = true;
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
                    vec![DiffLine::Note(format!(
                        "moved here: {} ({} lines unchanged)",
                        ab.label,
                        ab.lines.len()
                    ))],
                ),
            );
        }
    }

    // Pass 2: Moved blocks with small inline edits (e.g. reordered object with 1-2 field changes)
    for (ri, rb) in rem_blocks.iter().enumerate() {
        if matched_rem[ri] || rb.lines.len() < 5 {
            continue;
        }
        let best = add_blocks
            .iter()
            .enumerate()
            .filter(|(ai, ab)| {
                !matched_add[*ai]
                    && ab.lines.len() >= 5
                    && rb.key_sig.is_some()
                    && rb.key_sig == ab.key_sig
            })
            .filter_map(|(ai, ab)| {
                let (edits, delta) = compute_block_delta(&rb.lines, &rb.norm_lines, &ab.lines, &ab.norm_lines);
                let max_len = rb.lines.len().max(ab.lines.len());
                let shared = max_len.saturating_sub(edits);
                if edits > 0 && edits <= 3 && shared * 100 >= max_len * 65 {
                    Some((ai, ab, edits, delta))
                } else {
                    None
                }
            })
            .min_by_key(|(_, _, edits, _)| *edits);

        if let Some((ai, ab, edits, delta)) = best {
            matched_rem[ri] = true;
            matched_add[ai] = true;
            moved_line_count += rb.lines.len().saturating_sub(edits);
            rem_replacements.insert(
                (rb.hunk_idx, rb.line_start),
                (
                    rb.line_end,
                    vec![DiffLine::Note(format!(
                        "moved elsewhere: {} ({} edit{})",
                        rb.label,
                        edits,
                        if edits == 1 { "" } else { "s" }
                    ))],
                ),
            );
            let mut add_lines = vec![DiffLine::Note(format!(
                "moved {} ({} lines, {} changed):",
                ab.label,
                ab.lines.len(),
                edits
            ))];
            add_lines.extend(delta);
            add_replacements.insert((ab.hunk_idx, ab.line_start), (ab.line_end, add_lines));
        }
    }

    if moved_line_count == 0 {
        return (hunks.to_vec(), 0);
    }

    let mut out = Vec::with_capacity(hunks.len());
    for (hi, h) in hunks.iter().enumerate() {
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
            let mut extracted_any = false;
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
                        extracted_any = true;
                    }
                    b_start = b_end;
                    depth = 0;
                    opened = false;
                }
            }
            // Fallback for shifted array-object runs (e.g. `key: "sessionId", ... }, {` or `}, { key: "sessionId", ...`):
            // trim leading/trailing delimiter-only boundary lines (`},` / `{`) so both sides normalize identically!
            if !extracted_any && run_end - run_start >= 4 {
                let mut inner_start = run_start;
                let mut inner_end = run_end;
                while inner_start < inner_end {
                    let t = diff_line_text(&h.lines[inner_start]).trim();
                    if matches!(t, "}," | "}" | "{" | "") {
                        inner_start += 1;
                    } else {
                        break;
                    }
                }
                while inner_end > inner_start {
                    let t = diff_line_text(&h.lines[inner_end - 1]).trim();
                    if matches!(t, "}," | "}" | "{" | "") {
                        inner_end -= 1;
                    } else {
                        break;
                    }
                }
                if inner_end - inner_start >= 4 {
                    push_candidate_block(
                        &mut blocks,
                        hi,
                        run_start,
                        run_end,
                        &h.lines[inner_start..inner_end],
                    );
                }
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
    // Strip leading/trailing pure `{` / `}` wrapper lines in lockstep so shifted
    // array-element diffs (`{ key: ... },` vs `key: ..., }, {`) match 1-to-1!
    while pairs.first().is_some_and(|(_, n)| n == "{" || n == "}") {
        pairs.remove(0);
    }
    while pairs.last().is_some_and(|(_, n)| n == "{" || n == "}") {
        pairs.pop();
    }
    if pairs.len() < 4 {
        return;
    }
    let (lines, norm_lines): (Vec<String>, Vec<String>) = pairs.into_iter().unzip();
    let (label, key_sig) = derive_block_label(&norm_lines);
    out.push(CandidateBlock {
        hunk_idx,
        line_start,
        line_end,
        lines,
        norm_lines,
        label,
        key_sig,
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

fn derive_block_label(norm_lines: &[String]) -> (String, Option<String>) {
    let first = norm_lines.first().map(String::as_str).unwrap_or("");
    if first == "{" && norm_lines.len() >= 2 {
        let second = &norm_lines[1];
        let short = truncate_label(second, 56);
        let sig = if second.contains(':') {
            Some(second.clone())
        } else {
            None
        };
        return (format!("{{ {}, ... }}", short), sig);
    }
    let clean = first.trim_end_matches('{').trim();
    let sig = Some(clean.to_string());
    (truncate_label(clean, 64), sig)
}

fn truncate_label(s: &str, max: usize) -> String {
    if s.chars().count() <= max {
        s.to_string()
    } else {
        let prefix: String = s.chars().take(max.saturating_sub(3)).collect();
        format!("{}...", prefix)
    }
}

fn compute_block_delta(
    old_raw: &[String],
    old_norm: &[String],
    new_raw: &[String],
    new_norm: &[String],
) -> (usize, Vec<DiffLine>) {
    let old_refs: Vec<&str> = old_norm.iter().map(String::as_str).collect();
    let new_refs: Vec<&str> = new_norm.iter().map(String::as_str).collect();
    let ops = patience_diff_ops(&old_refs, &new_refs);
    let mut delta = Vec::new();
    let mut rem_count = 0usize;
    let mut add_count = 0usize;
    for op in ops {
        match op {
            DiffOp::Equal(_, _) => {}
            DiffOp::Remove(i) => {
                rem_count += 1;
                if let Some(raw) = old_raw.get(i) {
                    delta.push(DiffLine::Removed(raw.clone()));
                }
            }
            DiffOp::Add(j) => {
                add_count += 1;
                if let Some(raw) = new_raw.get(j) {
                    delta.push(DiffLine::Added(raw.clone()));
                }
            }
        }
    }
    (rem_count.max(add_count), delta)
}

fn summarize_deleted_clarity(old_lines: &[&str]) -> (DiffHunk, String) {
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

    let detail = if summary_parts.is_empty() {
        format!("{} Clarity lines removed", old_lines.len())
    } else {
        format!(
            "{} lines removed: {}",
            old_lines.len(),
            summary_parts.join(" · ")
        )
    };

    let mut lines = vec![DiffLine::Note(format!("Deleted file ({})", detail))];
    if decls.len() > 1 {
        for sym in decls.iter().take(8) {
            lines.push(DiffLine::Note(format!("  removed {}", sym)));
        }
    }

    let hunk = DiffHunk {
        old_start: 1,
        old_count: old_lines.len(),
        new_start: 0,
        new_count: 0,
        context_header: Some("deleted file summary".to_string()),
        is_import_only: false,
        lines,
    };
    (hunk, detail)
}

fn extract_decl_signature_label(trimmed: &str) -> Option<String> {
    let rest = trimmed
        .strip_prefix("pub ")
        .or_else(|| trimmed.strip_prefix("public "))
        .unwrap_or(trimmed);
    let rest = rest
        .strip_prefix("async ")
        .or_else(|| rest.strip_prefix("stream "))
        .unwrap_or(rest);
    for (kw, kind) in [
        ("fn ", "fn"),
        ("record ", "record"),
        ("choice ", "choice"),
        ("class ", "class"),
        ("type ", "type"),
        ("const ", "const"),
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

fn extract_changed_symbols(
    hunks: &[DiffHunk],
    _old_lines: &[&str],
    _new_lines: &[&str],
    kind: DiffKind,
) -> Vec<String> {
    let mut entries: Vec<(char, String)> = Vec::new();
    let mut upsert = |tag: char, name: String| {
        if let Some(existing) = entries.iter_mut().find(|(_, n)| *n == name) {
            // If a symbol appears in both removed and added lines, mark it modified (`~`) once.
            if existing.0 != tag {
                existing.0 = '~';
            }
        } else if entries.len() < 6 {
            entries.push((tag, name));
        }
    };

    for h in hunks {
        if h.is_import_only {
            continue;
        }
        let mut found_in_hunk = false;
        for l in &h.lines {
            match l {
                DiffLine::Added(s) => {
                    if let Some(name) = extract_short_symbol_name(s.trim()) {
                        upsert('+', name);
                        found_in_hunk = true;
                    }
                }
                DiffLine::Removed(s) => {
                    if let Some(name) = extract_short_symbol_name(s.trim()) {
                        let tag = if kind == DiffKind::Deleted { '-' } else { '~' };
                        upsert(tag, name);
                        found_in_hunk = true;
                    }
                }
                _ => {}
            }
        }
        if !found_in_hunk
            && let Some(ctx) = &h.context_header
            && let Some(name) = extract_short_symbol_name(ctx)
        {
            upsert('~', name);
        }
    }
    entries
        .into_iter()
        .map(|(tag, name)| format!("{}{}", tag, name))
        .collect()
}

fn extract_short_symbol_name(trimmed: &str) -> Option<String> {
    if let Some(rest) = trimmed.strip_prefix("suite ") {
        let q = rest.trim().trim_end_matches('{').trim();
        return Some(format!("suite {}", truncate_label(q, 28)));
    }
    let rest = trimmed
        .strip_prefix("pub ")
        .or_else(|| trimmed.strip_prefix("public "))
        .unwrap_or(trimmed);
    let rest = rest
        .strip_prefix("async ")
        .or_else(|| rest.strip_prefix("stream "))
        .unwrap_or(rest);
    for kw in ["fn ", "record ", "choice ", "class ", "type ", "const "] {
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
    let orig_label = single_language_label(reviews.iter().map(|r| r.language));
    let default_view = if opts.side_by_side { "split" } else { "clarity" };
    let lang_set = collect_unique_languages(reviews.iter().map(|r| r.language));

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
        let lang_name = capitalize_lang(r.language);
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

fn render_diffs_text(diffs: &[FileDiffReview], opts: &ReviewOptions) -> String {
    let visible: Vec<&FileDiffReview> = diffs
        .iter()
        .filter(|d| !(opts.prod_only && d.category == ReviewCategory::Tests))
        .collect();
    if visible.is_empty() {
        return "No changed TypeScript, Go, or Rust files found in diff.\n".to_string();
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

    for d in &visible {
        let hunks = active_hunks(d, opts);
        let (add, rem) = active_counts(d, opts);
        total_add += add;
        total_rem += rem;
        orig_add += d.original_added_lines;
        orig_rem += d.original_removed_lines;
        if !opts.full {
            total_moved += d.moved_lines;
        }
        let extra = if !opts.full && d.moved_lines > 0 {
            format!(", ~{} moved", d.moved_lines)
        } else if !opts.full && d.deleted_summary.is_some() {
            format!(", {} deleted lines summarized", d.full_removed_lines)
        } else {
            String::new()
        };
        out.push_str(&format!(
            "{}=== {} ({}, {} -> Clarity, +{} -{}{}) ==={}\n",
            bold,
            d.display_path,
            d.kind.label(),
            d.language.as_str(),
            add,
            rem,
            extra,
            reset
        ));
        if hunks.is_empty() {
            out.push_str(&format!(
                "{}  (no semantic Clarity diff){}\n\n",
                dim, reset
            ));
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
        .filter(|d| !(opts.prod_only && d.category == ReviewCategory::Tests))
        .collect();
    let mut out = String::from("# Clarity Diff Review\n\n");
    if visible.is_empty() {
        out.push_str("_No changed TypeScript, Go, or Rust files found._\n");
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

    if visible.len() > 1 {
        out.push_str("| Group | File | Status | Changed Symbols | Clarity | Original |\n");
        out.push_str("| --- | --- | --- | --- | --- | --- |\n");
        for d in &visible {
            let (a, r) = active_counts(d, opts);
            let syms = if let Some(del) = &d.deleted_summary {
                del.clone()
            } else if d.changed_symbols.is_empty() {
                "_helpers / imports_".to_string()
            } else {
                d.changed_symbols
                    .iter()
                    .map(|s| format!("`{}`", s))
                    .collect::<Vec<_>>()
                    .join(", ")
            };
            let clarity_col = if !opts.full && d.moved_lines > 0 {
                format!("`+{}` / `-{}` (~{} moved)", a, r, d.moved_lines)
            } else if !opts.full && d.deleted_summary.is_some() {
                format!("_summary_ (-{})", d.full_removed_lines)
            } else {
                format!("`+{}` / `-{}`", a, r)
            };
            out.push_str(&format!(
                "| {} | `{}` | {} | {} | {} | `+{}` / `-{}` |\n",
                d.category.label(),
                d.display_path,
                d.kind.label(),
                syms,
                clarity_col,
                d.original_added_lines,
                d.original_removed_lines
            ));
        }
        out.push('\n');
    }

    for d in &visible {
        let lang_name = capitalize_lang(d.language);
        let hunks = active_hunks(d, opts);
        let (a, r) = active_counts(d, opts);
        let extra = if !opts.full && d.moved_lines > 0 {
            format!(", ~{} moved", d.moved_lines)
        } else {
            String::new()
        };
        out.push_str(&format!(
            "## `{}` ({}, {} -> Clarity, `+{}` / `-{}`{})\n\n",
            d.display_path,
            d.kind.label(),
            d.language.as_str(),
            a,
            r,
            extra
        ));
        if hunks.is_empty() {
            out.push_str("_No semantic Clarity diff (formatting/comments only)._\n\n");
        } else {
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

        if !d.original_hunks.is_empty() && !(d.kind == DiffKind::Deleted && !opts.full && d.original_removed_lines > 40) {
            out.push_str(&format!(
                "<details>\n<summary>Original {} diff (<code>+{}</code> / <code>-{}</code>)</summary>\n\n```diff\n",
                lang_name, d.original_added_lines, d.original_removed_lines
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
        .filter(|d| !(opts.prod_only && d.category == ReviewCategory::Tests))
        .collect();
    let orig_label = single_language_label(visible.iter().map(|d| d.language));
    let lang_set = collect_unique_languages(visible.iter().map(|d| d.language));
    let mut total_add = 0usize;
    let mut total_rem = 0usize;
    let mut orig_add = 0usize;
    let mut orig_rem = 0usize;
    let has_tests = visible.iter().any(|d| d.category == ReviewCategory::Tests);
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

    if visible.is_empty() {
        body.push_str("<div class=\"empty-state\">No changed TypeScript, Go, or Rust files found in this diff.</div>\n");
        return wrap_html_doc("Clarity Diff Review", &body, "clarity");
    }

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
            body.push_str(&format!(
                "<button type=\"button\" class=\"nav-item\" data-nav-file=\"file-{}\" data-lang=\"{}\" data-cat=\"{}\">\
                 <span class=\"lang-dot lang-{}\"></span>\
                 <span class=\"nav-path\" title=\"{}\">{}</span>\
                 <span class=\"nav-stats\"><span class=\"add-stat\">+{}</span> <span class=\"rem-stat\">-{}</span></span>\
                 </button>\n",
                idx,
                lang_slug,
                d.category.slug(),
                lang_slug,
                escape_html(&d.display_path),
                escape_html(&d.display_path),
                a,
                r
            ));
        }
        body.push_str("</nav>\n</aside>\n");
    }

    body.push_str("<main class=\"files\">\n");

    // At-a-Glance Review Digest card for multi-file PRs
    if visible.len() > 1 {
        body.push_str("<section class=\"digest-card\" aria-label=\"At-a-glance change summary\">\n");
        body.push_str("<div class=\"digest-head\"><strong>At-a-Glance Summary</strong><span class=\"digest-sub\">Ordered for review: Domain &rarr; Implementation &rarr; Tests &rarr; Deleted</span></div>\n");
        body.push_str("<div class=\"digest-rows\">\n");
        for (idx, d) in visible.iter().enumerate() {
            let (a, r) = active_counts(d, opts);
            let sym_html = if let Some(del) = &d.deleted_summary {
                format!("<span class=\"sym-note\">{}</span>", escape_html(del))
            } else if d.changed_symbols.is_empty() {
                "<span class=\"sym-note\">imports / config</span>".to_string()
            } else {
                d.changed_symbols
                    .iter()
                    .map(|s| format!("<span class=\"sym-chip\">{}</span>", escape_html(s)))
                    .collect::<Vec<_>>()
                    .join(" ")
            };
            body.push_str(&format!(
                "<button type=\"button\" class=\"digest-row\" data-nav-file=\"file-{}\" data-cat=\"{}\">\
                 <span class=\"cat-badge cat-{}\">{}</span>\
                 <code class=\"digest-path\">{}</code>\
                 <span class=\"digest-syms\">{}</span>\
                 <span class=\"digest-stat\"><span class=\"add-stat\">+{}</span> <span class=\"rem-stat\">-{}</span></span>\
                 </button>\n",
                idx,
                d.category.slug(),
                d.category.slug(),
                escape_html(d.category.label()),
                escape_html(&d.display_path),
                sym_html,
                a,
                r
            ));
        }
        body.push_str("</div>\n</section>\n");
    }

    for (idx, d) in visible.iter().enumerate() {
        let lang_name = capitalize_lang(d.language);
        let lang_slug = d.language.as_str();
        let kind_label = d.kind.label();
        let hunks = active_hunks(d, opts);
        let (a, r) = active_counts(d, opts);
        let start_collapsed = !opts.full && d.deleted_summary.is_some();
        let moved_badge = if !opts.full && d.moved_lines > 0 {
            format!("<span class=\"moved-pill\">~{} moved</span>", d.moved_lines)
        } else {
            String::new()
        };
        body.push_str(&format!(
            "<section class=\"file{}\" id=\"file-{}\" data-path=\"{}\" data-lang=\"{}\" data-cat=\"{}\">\n",
            if start_collapsed { " is-collapsed" } else { "" },
            idx,
            escape_html(&d.display_path.to_ascii_lowercase()),
            lang_slug,
            d.category.slug()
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
             {}\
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
            a,
            r,
            render_diffstat_blocks(a, r),
            d.original_added_lines,
            d.original_removed_lines,
            render_diffstat_blocks(d.original_added_lines, d.original_removed_lines),
            moved_badge,
            escape_html(&lang_name),
            escape_html(&lang_name)
        ));

        body.push_str("<div class=\"file-body\">\n<div class=\"panes\">\n");
        // Clarity diff pane
        body.push_str(&format!(
            "<div class=\"pane pane-clarity\"><div class=\"pane-label\"><span>Clarity</span><span class=\"pane-stat\"><span class=\"add-stat\">+{}</span> <span class=\"rem-stat\">-{}</span></span></div>",
            a, r
        ));
        let owned_hunks: Vec<DiffHunk> = hunks.into_iter().cloned().collect();
        render_html_hunks(&mut body, &owned_hunks, "No semantic Clarity diff (comments/formatting only).", "clarity");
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
        let ctx_html = h
            .context_header
            .as_deref()
            .map(|c| format!(" <span class=\"hunk-ctx\">{}</span>", escape_html(c)))
            .unwrap_or_default();
        body.push_str(&format!(
            "<tr class=\"hunk-row\" data-hunk-kind=\"{}\"><td class=\"ln ln-hunk\" colspan=\"2\">&#8942;</td><td class=\"hunk-code\" colspan=\"2\">@@ -{},{} +{},{} @@{}</td></tr>",
            hunk_kind, h.old_start, h.old_count, h.new_start, h.new_count, ctx_html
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
    langs: &[SourceLanguage],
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
         {}\
         <button type=\"button\" class=\"tool-btn\" id=\"toggle-wrap\" title=\"Toggle line wrapping (w)\">Wrap</button>\
         <button type=\"button\" class=\"tool-btn\" id=\"toggle-theme\" title=\"Toggle light / dark theme (t)\">Theme</button>\
         <span class=\"kbd-hint\"><kbd>c</kbd> Clarity &middot; <kbd>o</kbd> {} &middot; <kbd>s</kbd> Split &middot; <kbd>t</kbd> Theme</span>\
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

fn collect_unique_languages<I: Iterator<Item = SourceLanguage>>(langs: I) -> Vec<SourceLanguage> {
    let mut out = Vec::new();
    for l in langs {
        if !out.contains(&l) {
            out.push(l);
        }
    }
    out
}

fn capitalize_lang(lang: SourceLanguage) -> String {
    match lang {
        SourceLanguage::TypeScript => "TypeScript".to_string(),
        SourceLanguage::Go => "Go".to_string(),
        SourceLanguage::Rust => "Rust".to_string(),
    }
}

fn single_language_label<I: Iterator<Item = SourceLanguage>>(mut langs: I) -> String {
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
      const matchProd = !prodOnly || cat !== 'tests';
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
  document.querySelectorAll('.nav-item[data-nav-file], .digest-row[data-nav-file]').forEach((btn) => {{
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
    else if (e.key === 'j') jumpFile(1);
    else if (e.key === 'k') jumpFile(-1);
    else if (e.key === '/' && filterInput) {{ e.preventDefault(); filterInput.focus(); }}
  }});

  // Lightweight intraline diff + syntax highlighting (zero external dependencies)
  const KW = {{
    clarity: new Set(['pub','public','fn','record','choice','class','type','const','constant','async','stream','to','returning','emitting','fails','with','or','and','not','is','at','least','most','above','below','empty','contains','length','of','value','for','any','like','text','item','in','if','else','match','check','when','where','anything','while','each','from','through','return','succeed','fail','throw','emit','await','wait','var','mutable','set','add','subtract','increase','decrease','append','remove','send','receive','default','none','some','ok','error','true','false','break','continue','use','as','marked','handling','needs','expand','assert','print','do','keys','values','entries','repeat','times','first','all','field','suite','test','before','after','try','catch','finally','expect']),
    rust: new Set(['pub','fn','struct','enum','impl','trait','match','let','mut','const','static','mod','use','if','else','for','in','while','loop','return','break','continue','async','await','where','type','as','ref','move','unsafe','extern','macro_rules','true','false','self','Self']),
    typescript: new Set(['export','import','from','default','interface','type','enum','class','abstract','extends','implements','function','async','await','yield','const','let','var','if','else','for','of','in','while','do','switch','case','break','continue','return','try','catch','finally','throw','new','typeof','instanceof','as','satisfies','readonly','public','private','protected','static','true','false','null','undefined']),
    go: new Set(['package','import','type','struct','interface','func','var','const','if','else','for','range','switch','case','default','select','return','break','continue','defer','go','chan','map','make','append','delete','len','true','false','nil','iota'])
  }};
  const TY = new Set(['Int','Float','Bool','Void','Whole','Decimal','Text','Boolean','Nothing','List','Map','Set','Stream','Channel','Any','optional','Result','Option','Vec','String','Promise','Error','i8','i16','i32','i64','isize','u8','u16','u32','u64','usize','f32','f64','bool','str','string','number','boolean','void','any','unknown','int','int64','float64','error']);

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
