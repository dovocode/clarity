//! Code review tool for TypeScript, Go, and Rust code rendered in Clarity's
//! plain-English syntax — supporting single files, directories, stdin, and
//! Git diffs (working tree, staged, or commit/PR ranges) in text, Markdown,
//! and self-contained HTML formats.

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
}

impl Default for ReviewOptions {
    fn default() -> Self {
        Self {
            from: None,
            format: ReviewFormat::Text,
            side_by_side: false,
            color: false,
            context_lines: 3,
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
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiffHunk {
    pub old_start: usize,
    pub old_count: usize,
    pub new_start: usize,
    pub new_count: usize,
    pub context_header: Option<String>,
    pub lines: Vec<DiffLine>,
}

#[derive(Debug, Clone)]
pub struct FileDiffReview {
    pub display_path: String,
    pub language: SourceLanguage,
    pub kind: DiffKind,
    pub hunks: Vec<DiffHunk>,
    pub added_lines: usize,
    pub removed_lines: usize,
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

    let hunks = compute_unified_hunks(&old_lines, &new_lines, context_lines);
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
        hunks,
        added_lines,
        removed_lines,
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
                DiffLine::Context(_) => {}
            }
        }
    }
    (added, removed)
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
    let ops = lcs_diff_ops(old_lines, new_lines);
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

        let resolved_old = old_start.unwrap_or(1);
        let resolved_new = new_start.unwrap_or(1);
        let context_header = find_enclosing_decl_header(new_lines, resolved_new.saturating_sub(1))
            .or_else(|| find_enclosing_decl_header(old_lines, resolved_old.saturating_sub(1)));

        hunks.push(DiffHunk {
            old_start: resolved_old,
            old_count,
            new_start: resolved_new,
            new_count,
            context_header,
            lines,
        });
    }

    hunks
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

fn lcs_diff_ops(old_lines: &[&str], new_lines: &[&str]) -> Vec<DiffOp> {
    // Trim common prefix and suffix first to keep DP table tiny on real files.
    let mut prefix = 0usize;
    while prefix < old_lines.len()
        && prefix < new_lines.len()
        && old_lines[prefix] == new_lines[prefix]
    {
        prefix += 1;
    }

    let mut suffix = 0usize;
    while suffix + prefix < old_lines.len()
        && suffix + prefix < new_lines.len()
        && old_lines[old_lines.len() - 1 - suffix] == new_lines[new_lines.len() - 1 - suffix]
    {
        suffix += 1;
    }

    let mut ops = Vec::with_capacity(old_lines.len() + new_lines.len());
    for idx in 0..prefix {
        ops.push(DiffOp::Equal(idx, idx));
    }

    let old_mid = &old_lines[prefix..old_lines.len() - suffix];
    let new_mid = &new_lines[prefix..new_lines.len() - suffix];
    let m = old_mid.len();
    let n = new_mid.len();

    if m == 0 {
        for j in 0..n {
            ops.push(DiffOp::Add(prefix + j));
        }
    } else if n == 0 {
        for i in 0..m {
            ops.push(DiffOp::Remove(prefix + i));
        }
    } else if m * n > 2_000_000 {
        // Fallback for very large files to avoid excessive memory usage
        for i in 0..m {
            ops.push(DiffOp::Remove(prefix + i));
        }
        for j in 0..n {
            ops.push(DiffOp::Add(prefix + j));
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
                ops.push(DiffOp::Equal(prefix + i, prefix + j));
                i += 1;
                j += 1;
            } else if dp[i + 1][j] >= dp[i][j + 1] {
                ops.push(DiffOp::Remove(prefix + i));
                i += 1;
            } else {
                ops.push(DiffOp::Add(prefix + j));
                j += 1;
            }
        }
        while i < m {
            ops.push(DiffOp::Remove(prefix + i));
            i += 1;
        }
        while j < n {
            ops.push(DiffOp::Add(prefix + j));
            j += 1;
        }
    }

    let old_suf_start = old_lines.len() - suffix;
    let new_suf_start = new_lines.len() - suffix;
    for k in 0..suffix {
        ops.push(DiffOp::Equal(old_suf_start + k, new_suf_start + k));
    }

    ops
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
        ReviewFormat::Markdown => render_diffs_markdown(diffs),
        ReviewFormat::Html => render_diffs_html(diffs),
    }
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
    body.push_str(&render_html_toolbar(&orig_label, default_view, reviews.len(), &lang_set));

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
    if diffs.is_empty() {
        return "No changed TypeScript, Go, or Rust files found in diff.\n".to_string();
    }
    let (bold, green, red, cyan, dim, reset) = if opts.color {
        (
            "\x1b[1m", "\x1b[32m", "\x1b[31m", "\x1b[36m", "\x1b[2m", "\x1b[0m",
        )
    } else {
        ("", "", "", "", "", "")
    };

    let mut out = String::new();
    let mut total_add = 0usize;
    let mut total_rem = 0usize;

    for d in diffs {
        total_add += d.added_lines;
        total_rem += d.removed_lines;
        out.push_str(&format!(
            "{}=== {} ({}, {} -> Clarity, +{} -{}) ==={}\n",
            bold,
            d.display_path,
            d.kind.label(),
            d.language.as_str(),
            d.added_lines,
            d.removed_lines,
            reset
        ));
        if d.hunks.is_empty() {
            out.push_str(&format!(
                "{}  (no semantic Clarity diff){}\n\n",
                dim, reset
            ));
            continue;
        }
        for h in &d.hunks {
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
                }
            }
        }
        out.push('\n');
    }

    out.push_str(&format!(
        "{}Summary: {} file(s) reviewed in Clarity syntax (+{} -{} lines){}\n",
        bold,
        diffs.len(),
        total_add,
        total_rem,
        reset
    ));
    out
}

fn render_diffs_markdown(diffs: &[FileDiffReview]) -> String {
    let mut out = String::from("# Clarity Diff Review\n\n");
    if diffs.is_empty() {
        out.push_str("_No changed TypeScript, Go, or Rust files found._\n");
        return out;
    }

    let total_add: usize = diffs.iter().map(|d| d.added_lines).sum();
    let total_rem: usize = diffs.iter().map(|d| d.removed_lines).sum();
    let orig_add: usize = diffs.iter().map(|d| d.original_added_lines).sum();
    let orig_rem: usize = diffs.iter().map(|d| d.original_removed_lines).sum();
    out.push_str(&format!(
        "**{} file(s)** reviewed in Clarity syntax (`+{}` / `-{}` Clarity &middot; `+{}` / `-{}` original)\n\n",
        diffs.len(),
        total_add,
        total_rem,
        orig_add,
        orig_rem
    ));

    if diffs.len() > 1 {
        out.push_str("| File | Language | Status | Clarity Diff | Original Diff |\n");
        out.push_str("| --- | --- | --- | --- | --- |\n");
        for d in diffs {
            out.push_str(&format!(
                "| `{}` | {} | {} | `+{}` / `-{}` | `+{}` / `-{}` |\n",
                d.display_path,
                capitalize_lang(d.language),
                d.kind.label(),
                d.added_lines,
                d.removed_lines,
                d.original_added_lines,
                d.original_removed_lines
            ));
        }
        out.push('\n');
    }

    for d in diffs {
        let lang_name = capitalize_lang(d.language);
        out.push_str(&format!(
            "## `{}` ({}, {} -> Clarity, `+{}` / `-{}`)\n\n",
            d.display_path,
            d.kind.label(),
            d.language.as_str(),
            d.added_lines,
            d.removed_lines
        ));
        if d.hunks.is_empty() {
            out.push_str("_No semantic Clarity diff (formatting/comments only)._\n\n");
        } else {
            out.push_str("```diff\n");
            for h in &d.hunks {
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
                    }
                }
            }
            out.push_str("```\n\n");
        }

        if !d.original_hunks.is_empty() {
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
                    }
                }
            }
            out.push_str("```\n</details>\n\n");
        }
    }
    out
}

fn render_diffs_html(diffs: &[FileDiffReview]) -> String {
    let orig_label = single_language_label(diffs.iter().map(|d| d.language));
    let lang_set = collect_unique_languages(diffs.iter().map(|d| d.language));
    let total_add: usize = diffs.iter().map(|d| d.added_lines).sum();
    let total_rem: usize = diffs.iter().map(|d| d.removed_lines).sum();
    let orig_add: usize = diffs.iter().map(|d| d.original_added_lines).sum();
    let orig_rem: usize = diffs.iter().map(|d| d.original_removed_lines).sum();

    let mut body = String::new();
    body.push_str(&render_html_topbar(
        "Clarity Diff Review",
        &format!(
            "<span class=\"pill\"><strong>{}</strong> file{}</span>\
             <span class=\"pill pill-stat\">Clarity <span class=\"add-stat\">+{}</span> <span class=\"rem-stat\">-{}</span> {}</span>\
             <span class=\"pill pill-stat\">{} <span class=\"add-stat\">+{}</span> <span class=\"rem-stat\">-{}</span></span>\
             <span class=\"pill pill-progress\" id=\"review-progress\">0 / {} reviewed</span>",
            diffs.len(),
            if diffs.len() == 1 { "" } else { "s" },
            total_add,
            total_rem,
            render_diffstat_blocks(total_add, total_rem),
            escape_html(&orig_label),
            orig_add,
            orig_rem,
            diffs.len()
        ),
    ));
    body.push_str(&render_html_toolbar(&orig_label, "clarity", diffs.len(), &lang_set));

    if diffs.is_empty() {
        body.push_str("<div class=\"empty-state\">No changed TypeScript, Go, or Rust files found in this diff.</div>\n");
        return wrap_html_doc("Clarity Diff Review", &body, "clarity");
    }

    let has_sidebar = diffs.len() > 1;
    body.push_str(&format!(
        "<div class=\"workspace{}\">\n",
        if has_sidebar { " has-sidebar" } else { "" }
    ));
    if has_sidebar {
        body.push_str("<aside class=\"sidebar\" aria-label=\"Changed files\">\n<div class=\"sidebar-title\">Changed files</div>\n<nav class=\"file-nav\">\n");
        for (idx, d) in diffs.iter().enumerate() {
            let lang_slug = d.language.as_str();
            body.push_str(&format!(
                "<button type=\"button\" class=\"nav-item\" data-nav-file=\"file-{}\" data-lang=\"{}\">\
                 <span class=\"lang-dot lang-{}\"></span>\
                 <span class=\"nav-path\" title=\"{}\">{}</span>\
                 <span class=\"nav-stats\"><span class=\"add-stat\">+{}</span> <span class=\"rem-stat\">-{}</span></span>\
                 </button>\n",
                idx,
                lang_slug,
                lang_slug,
                escape_html(&d.display_path),
                escape_html(&d.display_path),
                d.added_lines,
                d.removed_lines
            ));
        }
        body.push_str("</nav>\n</aside>\n");
    }

    body.push_str("<main class=\"files\">\n");
    for (idx, d) in diffs.iter().enumerate() {
        let lang_name = capitalize_lang(d.language);
        let lang_slug = d.language.as_str();
        let kind_label = d.kind.label();
        body.push_str(&format!(
            "<section class=\"file\" id=\"file-{}\" data-path=\"{}\" data-lang=\"{}\">\n",
            idx,
            escape_html(&d.display_path.to_ascii_lowercase()),
            lang_slug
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
            d.added_lines,
            d.removed_lines,
            render_diffstat_blocks(d.added_lines, d.removed_lines),
            d.original_added_lines,
            d.original_removed_lines,
            render_diffstat_blocks(d.original_added_lines, d.original_removed_lines),
            escape_html(&lang_name),
            escape_html(&lang_name)
        ));

        body.push_str("<div class=\"file-body\">\n<div class=\"panes\">\n");
        // Clarity diff pane
        body.push_str(&format!(
            "<div class=\"pane pane-clarity\"><div class=\"pane-label\"><span>Clarity</span><span class=\"pane-stat\"><span class=\"add-stat\">+{}</span> <span class=\"rem-stat\">-{}</span></span></div>",
            d.added_lines, d.removed_lines
        ));
        render_html_hunks(&mut body, &d.hunks, "No semantic Clarity diff (comments/formatting only).", "clarity");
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
        let ctx_html = h
            .context_header
            .as_deref()
            .map(|c| format!(" <span class=\"hunk-ctx\">{}</span>", escape_html(c)))
            .unwrap_or_default();
        body.push_str(&format!(
            "<tr class=\"hunk-row\"><td class=\"ln ln-hunk\" colspan=\"2\">&#8942;</td><td class=\"hunk-code\" colspan=\"2\">@@ -{},{} +{},{} @@{}</td></tr>",
            h.old_start, h.old_count, h.new_start, h.new_count, ctx_html
        ));
        let mut old_ln = h.old_start;
        let mut new_ln = h.new_start;
        for line in &h.lines {
            match line {
                DiffLine::Context(s) => {
                    body.push_str(&format!(
                        "<tr class=\"ctx\"><td class=\"ln ln-old\">{}</td><td class=\"ln ln-new\">{}</td><td class=\"sign\"> </td><td class=\"code-cell\">{}</td></tr>",
                        old_ln,
                        new_ln,
                        escape_html(s)
                    ));
                    old_ln += 1;
                    new_ln += 1;
                }
                DiffLine::Added(s) => {
                    body.push_str(&format!(
                        "<tr class=\"add\"><td class=\"ln ln-old\"></td><td class=\"ln ln-new\">{}</td><td class=\"sign\">+</td><td class=\"code-cell\">{}</td></tr>",
                        new_ln,
                        escape_html(s)
                    ));
                    new_ln += 1;
                }
                DiffLine::Removed(s) => {
                    body.push_str(&format!(
                        "<tr class=\"rem\"><td class=\"ln ln-old\">{}</td><td class=\"ln ln-new\"></td><td class=\"sign\">-</td><td class=\"code-cell\">{}</td></tr>",
                        old_ln,
                        escape_html(s)
                    ));
                    old_ln += 1;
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
  .lang-filters {{ display: inline-flex; gap: 4px; }}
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
  const applyFilters = () => {{
    const q = (document.getElementById('file-filter')?.value || '').trim().toLowerCase();
    document.querySelectorAll('.file').forEach((sec) => {{
      const matchText = !q || (sec.dataset.path || '').includes(q);
      const matchLang = activeLang === 'all' || sec.dataset.lang === activeLang;
      const show = matchText && matchLang;
      sec.classList.toggle('hidden', !show);
      const nav = document.querySelector('[data-nav-file="' + sec.id + '"]');
      if (nav) nav.classList.toggle('hidden', !show);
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
  document.querySelectorAll('.nav-item[data-nav-file]').forEach((btn) => {{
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
    clarity: new Set(['pub','public','fn','record','choice','class','type','const','constant','async','stream','to','returning','emitting','fails','with','or','and','not','is','at','least','most','above','below','empty','contains','length','of','value','for','any','like','text','item','in','if','else','match','check','when','where','anything','while','each','from','through','return','succeed','fail','throw','emit','await','wait','var','mutable','set','add','subtract','increase','decrease','append','remove','send','receive','default','none','some','ok','error','true','false','break','continue','use','as','marked','handling','needs','expand','assert','print','do','keys','values','entries','repeat','times','first','all','field','suite','test','before','after']),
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
