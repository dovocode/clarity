pub mod go;
pub mod rust;
pub mod typescript;

use std::collections::BTreeMap;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use crate::ast::Target;
use crate::diagnostics::Span;
use crate::types::CheckedProgram;

#[derive(Debug, Clone)]
pub struct GeneratedFile {
    pub relative_path: PathBuf,
    pub content: String,
    /// Optional 1-based generated line -> original Clarity source Span.
    pub line_spans: BTreeMap<usize, Span>,
}

impl GeneratedFile {
    pub fn plain(relative_path: PathBuf, content: String) -> Self {
        Self {
            relative_path,
            content,
            line_spans: BTreeMap::new(),
        }
    }

    pub fn lookup_span(&self, gen_line: usize) -> Option<Span> {
        self.line_spans
            .range(..=gen_line)
            .next_back()
            .map(|(_, s)| *s)
            .or_else(|| self.line_spans.values().next().copied())
    }
}

#[derive(Debug, Clone)]
pub struct GeneratedProject {
    pub target: Target,
    pub files: Vec<GeneratedFile>,
}

impl GeneratedProject {
    pub fn write_to_dir(&self, dir: &Path) -> io::Result<()> {
        fs::create_dir_all(dir)?;
        for file in &self.files {
            let full = dir.join(&file.relative_path);
            if let Some(parent) = full.parent() {
                fs::create_dir_all(parent)?;
            }
            fs::write(full, &file.content)?;
        }
        Ok(())
    }

    /// Writes only files whose contents differ from disk, returning the list of relative paths written.
    pub fn write_to_dir_incremental(&self, dir: &Path) -> io::Result<Vec<PathBuf>> {
        fs::create_dir_all(dir)?;
        let mut changed = Vec::new();
        for file in &self.files {
            let full = dir.join(&file.relative_path);
            let unchanged = fs::read_to_string(&full)
                .map(|existing| existing == file.content)
                .unwrap_or(false);
            if !unchanged {
                if let Some(parent) = full.parent() {
                    fs::create_dir_all(parent)?;
                }
                fs::write(full, &file.content)?;
                changed.push(file.relative_path.clone());
            }
        }
        Ok(changed)
    }

    pub fn find_file(&self, rel: &Path) -> Option<&GeneratedFile> {
        let norm = rel.to_string_lossy().replace('\\', "/");
        let norm_trimmed = norm.trim_start_matches("./");
        self.files.iter().find(|f| {
            let fp = f.relative_path.to_string_lossy().replace('\\', "/");
            fp == norm_trimmed || norm_trimmed.ends_with(&format!("/{}", fp))
        })
    }
}

pub fn generate_for_target(program: &CheckedProgram, target: Target) -> GeneratedProject {
    match target {
        Target::TypeScript => typescript::generate(program),
        Target::Go => go::generate(program),
        Target::Rust => rust::generate(program),
    }
}

pub fn to_pascal_case(input: &str) -> String {
    let mut out = String::new();
    for part in input.split('_') {
        if part.is_empty() {
            continue;
        }
        let mut chars = part.chars();
        if let Some(first) = chars.next() {
            out.push(first.to_ascii_uppercase());
            out.extend(chars);
        }
    }
    if out.is_empty() {
        "ClarityItem".to_string()
    } else {
        out
    }
}

pub fn escape_string_literal(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

pub fn format_float(v: f64) -> String {
    let s = format!("{}", v);
    if s.contains('.') || s.contains('e') || s.contains('E') {
        s
    } else {
        format!("{}.0", s)
    }
}
