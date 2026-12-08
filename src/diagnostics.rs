use std::fmt;
use std::path::PathBuf;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct FileId(pub usize);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Span {
    pub file: FileId,
    pub start: usize,
    pub end: usize,
}

impl Span {
    pub fn new(file: FileId, start: usize, end: usize) -> Self {
        Self { file, start, end }
    }

    pub fn merge(self, other: Span) -> Span {
        debug_assert_eq!(self.file, other.file);
        Span {
            file: self.file,
            start: self.start.min(other.start),
            end: self.end.max(other.end),
        }
    }

    pub fn dummy() -> Self {
        Self {
            file: FileId(0),
            start: 0,
            end: 0,
        }
    }
}

#[derive(Debug, Clone)]
pub struct SourceFile {
    pub path: PathBuf,
    pub source: String,
    line_starts: Vec<usize>,
}

impl SourceFile {
    pub fn new(path: PathBuf, source: String) -> Self {
        let mut line_starts = vec![0];
        for (idx, b) in source.bytes().enumerate() {
            if b == b'\n' {
                line_starts.push(idx + 1);
            }
        }
        Self {
            path,
            source,
            line_starts,
        }
    }

    /// Returns 1-based (line, column) for a byte offset.
    pub fn line_col(&self, offset: usize) -> (usize, usize) {
        let clamped = offset.min(self.source.len());
        let line_idx = match self.line_starts.binary_search(&clamped) {
            Ok(i) => i,
            Err(i) => i.saturating_sub(1),
        };
        let line_start = self.line_starts[line_idx];
        let col = self.source[line_start..clamped].chars().count() + 1;
        (line_idx + 1, col)
    }

    pub fn line_text(&self, line_one_based: usize) -> &str {
        let idx = line_one_based.saturating_sub(1);
        let start = *self.line_starts.get(idx).unwrap_or(&0);
        let end = self
            .line_starts
            .get(idx + 1)
            .copied()
            .unwrap_or(self.source.len());
        self.source[start..end].trim_end_matches(['\r', '\n'])
    }

    /// Returns 0-based LSP `(line, utf16_character)` for a byte offset.
    pub fn lsp_position(&self, offset: usize) -> (u32, u32) {
        let clamped = offset.min(self.source.len());
        let line_idx = match self.line_starts.binary_search(&clamped) {
            Ok(i) => i,
            Err(i) => i.saturating_sub(1),
        };
        let line_start = self.line_starts[line_idx];
        let mut safe_end = clamped;
        while safe_end > line_start && !self.source.is_char_boundary(safe_end) {
            safe_end -= 1;
        }
        let utf16_col: usize = self.source[line_start..safe_end]
            .chars()
            .map(char::len_utf16)
            .sum();
        (line_idx as u32, utf16_col as u32)
    }

    /// Converts a 0-based LSP `(line, utf16_character)` into a byte offset.
    pub fn byte_offset_at_lsp(&self, line: u32, character: u32) -> usize {
        let line_idx = line as usize;
        let Some(&line_start) = self.line_starts.get(line_idx) else {
            return self.source.len();
        };
        let line_end = self
            .line_starts
            .get(line_idx + 1)
            .copied()
            .unwrap_or(self.source.len());
        let mut utf16_seen = 0u32;
        let mut offset = line_start;
        for ch in self.source[line_start..line_end].chars() {
            if utf16_seen >= character || ch == '\n' || ch == '\r' {
                break;
            }
            utf16_seen += ch.len_utf16() as u32;
            offset += ch.len_utf8();
        }
        offset
    }
}

#[derive(Debug, Default, Clone)]
pub struct SourceMap {
    files: Vec<SourceFile>,
}

impl SourceMap {
    pub fn new() -> Self {
        Self { files: Vec::new() }
    }

    pub fn add_file(&mut self, path: impl Into<PathBuf>, source: impl Into<String>) -> FileId {
        let id = FileId(self.files.len());
        self.files.push(SourceFile::new(path.into(), source.into()));
        id
    }

    pub fn get(&self, id: FileId) -> Option<&SourceFile> {
        self.files.get(id.0)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diagnostic {
    pub code: &'static str,
    pub message: String,
    pub span: Option<Span>,
    pub hint: Option<String>,
}

impl Diagnostic {
    pub fn error(code: &'static str, message: impl Into<String>, span: Span) -> Self {
        Self {
            code,
            message: message.into(),
            span: Some(span),
            hint: None,
        }
    }

    pub fn global(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
            span: None,
            hint: None,
        }
    }

    pub fn with_hint(mut self, hint: impl Into<String>) -> Self {
        self.hint = Some(hint.into());
        self
    }

    pub fn render(&self, sources: &SourceMap) -> String {
        let mut out = format!("error[{}]: {}\n", self.code, self.message);
        if let Some(span) = self.span
            && let Some(file) = sources.get(span.file)
        {
            let (line, col) = file.line_col(span.start);
            let line_str = file.line_text(line);
            let gutter = line.to_string();
            let pad = " ".repeat(gutter.len());
            let highlight_len = if span.end > span.start {
                let end_clamped = span.end.min(file.source.len());
                let slice = &file.source[span.start..end_clamped];
                let first_line = slice.split('\n').next().unwrap_or("");
                first_line.chars().count().max(1)
            } else {
                1
            };
            let caret_pad = " ".repeat(col.saturating_sub(1));
            let carets = "^".repeat(highlight_len);
            out.push_str(&format!(
                " {}--> {}:{}:{}\n {} |\n {} | {}\n {} | {}{}\n",
                pad,
                file.path.display(),
                line,
                col,
                pad,
                gutter,
                line_str,
                pad,
                caret_pad,
                carets
            ));
        }
        if let Some(hint) = &self.hint {
            out.push_str(&format!("  = hint: {}\n", hint));
        }
        out
    }
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "error[{}]: {}", self.code, self.message)
    }
}

pub fn render_diagnostics(diags: &[Diagnostic], sources: &SourceMap) -> String {
    diags
        .iter()
        .map(|d| d.render(sources))
        .collect::<Vec<_>>()
        .join("\n")
}
