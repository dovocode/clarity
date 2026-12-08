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

        hunks.push(DiffHunk {
            old_start: old_start.unwrap_or(1),
            old_count,
            new_start: new_start.unwrap_or(1),
            new_count,
            lines,
        });
    }

    hunks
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
    let mut body = render_html_toolbar(&orig_label, default_view);

    for r in reviews {
        let lang_name = capitalize_lang(r.language);
        body.push_str("<section class=\"file\">\n");
        body.push_str(&format!(
            "<div class=\"file-header\"><h2>{} <span class=\"badge\">{} &harr; Clarity</span></h2>\
             <button type=\"button\" class=\"file-toggle\" data-lang=\"{}\">Show {}</button></div>\n",
            escape_html(&r.display_path),
            escape_html(&lang_name),
            escape_html(&lang_name),
            escape_html(&lang_name)
        ));
        body.push_str("<div class=\"panes\">\n");
        body.push_str(&format!(
            "<div class=\"pane pane-clarity\"><div class=\"pane-label\">Clarity</div><pre><code>{}</code></pre></div>\n",
            escape_html(&r.clarity)
        ));
        body.push_str(&format!(
            "<div class=\"pane pane-original\"><div class=\"pane-label\">{}</div><pre><code>{}</code></pre></div>\n",
            escape_html(&lang_name),
            escape_html(&r.original)
        ));
        body.push_str("</div>\n</section>\n");
    }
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
            out.push_str(&format!(
                "{}@@ -{},{} +{},{} @@{}\n",
                cyan, h.old_start, h.old_count, h.new_start, h.new_count, reset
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
    out.push_str(&format!(
        "**{} file(s)** reviewed in Clarity syntax (`+{}` / `-{}`)\n\n",
        diffs.len(),
        total_add,
        total_rem
    ));

    for d in diffs {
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
            continue;
        }
        out.push_str("```diff\n");
        for h in &d.hunks {
            out.push_str(&format!(
                "@@ -{},{} +{},{} @@\n",
                h.old_start, h.old_count, h.new_start, h.new_count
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
    out
}

fn render_diffs_html(diffs: &[FileDiffReview]) -> String {
    let orig_label = single_language_label(diffs.iter().map(|d| d.language));
    let mut body = render_html_toolbar(&orig_label, "clarity");
    let total_add: usize = diffs.iter().map(|d| d.added_lines).sum();
    let total_rem: usize = diffs.iter().map(|d| d.removed_lines).sum();
    let orig_add: usize = diffs.iter().map(|d| d.original_added_lines).sum();
    let orig_rem: usize = diffs.iter().map(|d| d.original_removed_lines).sum();

    body.push_str(&format!(
        "<p class=\"summary\"><strong>{} file(s)</strong> &middot; \
         Clarity (<span class=\"add-stat\">+{}</span> / <span class=\"rem-stat\">-{}</span>) &middot; \
         {} (<span class=\"add-stat\">+{}</span> / <span class=\"rem-stat\">-{}</span>)</p>\n",
        diffs.len(),
        total_add,
        total_rem,
        escape_html(&orig_label),
        orig_add,
        orig_rem
    ));

    for d in diffs {
        let lang_name = capitalize_lang(d.language);
        body.push_str("<section class=\"file\">\n");
        body.push_str(&format!(
            "<div class=\"file-header\"><h2>{} <span class=\"badge\">{} &middot; {} &harr; Clarity</span> \
             <span class=\"stat-clarity\"><span class=\"add-stat\">+{}</span> <span class=\"rem-stat\">-{}</span></span>\
             <span class=\"stat-original\"><span class=\"add-stat\">+{}</span> <span class=\"rem-stat\">-{}</span></span></h2>\
             <button type=\"button\" class=\"file-toggle\" data-lang=\"{}\">Show {}</button></div>\n",
            escape_html(&d.display_path),
            escape_html(d.kind.label()),
            escape_html(&lang_name),
            d.added_lines,
            d.removed_lines,
            d.original_added_lines,
            d.original_removed_lines,
            escape_html(&lang_name),
            escape_html(&lang_name)
        ));

        body.push_str("<div class=\"panes\">\n");
        // Clarity diff pane
        body.push_str("<div class=\"pane pane-clarity\"><div class=\"pane-label\">Clarity</div>");
        render_html_hunks(&mut body, &d.hunks, "No semantic Clarity diff.");
        body.push_str("</div>\n");

        // Original language diff pane
        body.push_str(&format!(
            "<div class=\"pane pane-original\"><div class=\"pane-label\">{}</div>",
            escape_html(&lang_name)
        ));
        render_html_hunks(&mut body, &d.original_hunks, "No diff in source file.");
        body.push_str("</div>\n");

        body.push_str("</div>\n</section>\n");
    }
    wrap_html_doc("Clarity Diff Review", &body, "clarity")
}

fn render_html_hunks(body: &mut String, hunks: &[DiffHunk], empty_msg: &str) {
    if hunks.is_empty() {
        body.push_str(&format!("<p class=\"muted\">{}</p>", escape_html(empty_msg)));
        return;
    }
    body.push_str("<pre class=\"diff\">");
    for h in hunks {
        body.push_str(&format!(
            "<div class=\"hunk\">@@ -{},{} +{},{} @@</div>",
            h.old_start, h.old_count, h.new_start, h.new_count
        ));
        for line in &h.lines {
            match line {
                DiffLine::Context(s) => {
                    body.push_str(&format!("<div class=\"ctx\">  {}</div>", escape_html(s)))
                }
                DiffLine::Added(s) => {
                    body.push_str(&format!("<div class=\"add\">+ {}</div>", escape_html(s)))
                }
                DiffLine::Removed(s) => {
                    body.push_str(&format!("<div class=\"rem\">- {}</div>", escape_html(s)))
                }
            }
        }
    }
    body.push_str("</pre>");
}

fn render_html_toolbar(orig_label: &str, active: &str) -> String {
    let cls = |v: &str| if v == active { " active" } else { "" };
    format!(
        "<div class=\"toolbar\" role=\"group\" aria-label=\"Syntax view toggle\">\
         <div class=\"seg\">\
         <button type=\"button\" data-set-view=\"clarity\" class=\"seg-btn{}\">Clarity</button>\
         <button type=\"button\" data-set-view=\"original\" class=\"seg-btn{}\">{}</button>\
         <button type=\"button\" data-set-view=\"split\" class=\"seg-btn{}\">Side by side</button>\
         </div>\
         <span class=\"kbd-hint\">Keys: <kbd>c</kbd> Clarity &middot; <kbd>o</kbd> {} &middot; <kbd>s</kbd> Split</span>\
         </div>\n",
        cls("clarity"),
        cls("original"),
        escape_html(orig_label),
        cls("split"),
        escape_html(orig_label)
    )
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
  :root {{ color-scheme: light dark; }}
  body {{ font-family: ui-sans-serif, system-ui, -apple-system, sans-serif; margin: 24px auto; max-width: 1320px; padding: 0 16px; line-height: 1.5; }}
  h1 {{ margin: 0 0 12px; }}
  h2 {{ font-size: 1.02rem; margin: 0; display: flex; gap: 8px; align-items: center; flex-wrap: wrap; }}
  .toolbar {{ display: flex; align-items: center; justify-content: space-between; gap: 12px; flex-wrap: wrap; margin-bottom: 14px; position: sticky; top: 0; padding: 10px 0; backdrop-filter: blur(8px); z-index: 10; }}
  .seg {{ display: inline-flex; border: 1px solid rgba(128,128,128,0.35); border-radius: 8px; overflow: hidden; }}
  .seg-btn {{ appearance: none; border: 0; background: transparent; color: inherit; padding: 6px 14px; font-size: 0.9rem; font-weight: 500; cursor: pointer; }}
  .seg-btn:hover {{ background: rgba(128,128,128,0.14); }}
  .seg-btn.active {{ background: #0284c7; color: #fff; }}
  .kbd-hint {{ font-size: 0.8rem; opacity: 0.72; }}
  kbd {{ border: 1px solid rgba(128,128,128,0.4); border-radius: 4px; padding: 1px 5px; font-size: 0.78rem; font-family: ui-monospace, monospace; }}
  .file {{ border: 1px solid rgba(128,128,128,0.3); border-radius: 8px; padding: 14px 16px; margin-bottom: 18px; }}
  .file-header {{ display: flex; align-items: center; justify-content: space-between; gap: 10px; flex-wrap: wrap; margin-bottom: 12px; }}
  .file-toggle {{ appearance: none; border: 1px solid rgba(128,128,128,0.35); background: transparent; color: inherit; border-radius: 6px; padding: 4px 10px; font-size: 0.82rem; font-weight: 500; cursor: pointer; }}
  .file-toggle:hover {{ background: rgba(128,128,128,0.14); }}
  .badge {{ font-size: 0.78rem; font-weight: 500; padding: 2px 8px; border-radius: 999px; background: rgba(100,116,139,0.18); }}
  .panes {{ display: grid; grid-template-columns: 1fr; gap: 14px; }}
  .pane-label {{ font-size: 0.78rem; font-weight: 600; text-transform: uppercase; letter-spacing: 0.04em; opacity: 0.7; margin-bottom: 6px; }}
  body[data-view="clarity"] .pane-original {{ display: none; }}
  body[data-view="clarity"] .stat-original {{ display: none; }}
  body[data-view="original"] .pane-clarity {{ display: none; }}
  body[data-view="original"] .stat-clarity {{ display: none; }}
  body[data-view="split"] .panes {{ grid-template-columns: 1fr 1fr; }}
  body[data-view="split"] .file-toggle {{ display: none; }}
  .file[data-file-view="clarity"] .pane-clarity {{ display: block; }}
  .file[data-file-view="clarity"] .pane-original {{ display: none; }}
  .file[data-file-view="clarity"] .stat-clarity {{ display: inline; }}
  .file[data-file-view="clarity"] .stat-original {{ display: none; }}
  .file[data-file-view="original"] .pane-original {{ display: block; }}
  .file[data-file-view="original"] .pane-clarity {{ display: none; }}
  .file[data-file-view="original"] .stat-original {{ display: inline; }}
  .file[data-file-view="original"] .stat-clarity {{ display: none; }}
  @media (max-width: 860px) {{ body[data-view="split"] .panes {{ grid-template-columns: 1fr; }} }}
  pre {{ margin: 0; padding: 12px; border-radius: 6px; background: rgba(128,128,128,0.1); overflow-x: auto; font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 0.88rem; }}
  .hunk {{ color: #0284c7; font-weight: 600; padding: 2px 4px; }}
  .add {{ background: rgba(34,197,94,0.18); padding: 1px 4px; }}
  .rem {{ background: rgba(239,68,68,0.18); padding: 1px 4px; }}
  .ctx {{ padding: 1px 4px; }}
  .add-stat {{ color: #16a34a; font-weight: 600; }}
  .rem-stat {{ color: #dc2626; font-weight: 600; }}
  .muted {{ opacity: 0.7; font-style: italic; margin: 4px 0; }}
</style>
</head>
<body data-view="{default_view}">
<h1>{title}</h1>
{body}
<script>
(() => {{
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
  document.addEventListener('keydown', (e) => {{
    if (e.metaKey || e.ctrlKey || e.altKey) return;
    if (e.key === 'c' || e.key === '1') setGlobalView('clarity');
    else if (e.key === 'o' || e.key === '2') setGlobalView('original');
    else if (e.key === 's' || e.key === '3') setGlobalView('split');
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
    if name.ends_with(".d.ts") || name.ends_with(".tsx") {
        return None;
    }
    let ext = path.extension()?.to_str()?.to_ascii_lowercase();
    match ext.as_str() {
        "ts" | "mts" | "cts" => Some(SourceLanguage::TypeScript),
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
