//! Shared scanning, splitting, and expression-rewriting helpers used by the
//! TypeScript, Go, and Rust migrators.

use std::collections::{HashMap, HashSet};

use crate::migrate::naming::{escape_braces_in_quoted_body, to_clarity_value_name};

/// Returns 1-based line number for a byte offset in `src`.
pub fn line_number_at(src: &str, offset: usize) -> usize {
    let clamped = offset.min(src.len());
    src[..clamped].bytes().filter(|&b| b == b'\n').count() + 1
}

/// Strips `//` line comments and `/* ... */` block comments while preserving
/// string literals and newline counts (so line numbers stay accurate).
pub fn strip_c_style_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        // Double-quoted or backtick string
        if b == b'"' || b == b'`' {
            let quote = b;
            let start = i;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && quote != b'`' && i + 1 < bytes.len() {
                    i += 2;
                    continue;
                }
                if bytes[i] == quote {
                    i += 1;
                    break;
                }
                i += 1;
            }
            out.push_str(&src[start..i]);
            continue;
        }
        // Single-quoted string/char (note: Rust lifetimes like `'a` don't have a closing quote immediately)
        if b == b'\'' {
            if let Some(end) = scan_single_quote(bytes, i) {
                out.push_str(&src[i..end]);
                i = end;
                continue;
            }
        }
        // Line comment
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Block comment
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                if bytes[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            if i + 1 < bytes.len() {
                i += 2;
            }
            out.push(' ');
            continue;
        }
        let ch = src[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

/// Scans a single-quoted literal (`'...'`) if it looks like a string/char literal
/// rather than a Rust lifetime (`'a`, `'static`).
fn scan_single_quote(bytes: &[u8], start: usize) -> Option<usize> {
    if start >= bytes.len() || bytes[start] != b'\'' {
        return None;
    }
    let mut i = start + 1;
    // Empty ''
    if i < bytes.len() && bytes[i] == b'\'' {
        return Some(i + 1);
    }
    // Escaped char '\n', '\'', etc.
    if i < bytes.len() && bytes[i] == b'\\' {
        i += 2;
        while i < bytes.len() && bytes[i] != b'\'' && bytes[i] != b'\n' {
            if bytes[i] == b'\\' {
                i += 2;
            } else {
                i += 1;
            }
        }
        if i < bytes.len() && bytes[i] == b'\'' {
            return Some(i + 1);
        }
        return None;
    }
    // Check if it closes on the same line (and isn't a Rust lifetime like `'a: `)
    let mut j = i;
    while j < bytes.len() && bytes[j] != b'\n' {
        if bytes[j] == b'\\' {
            j += 2;
            continue;
        }
        if bytes[j] == b'\'' {
            return Some(j + 1);
        }
        j += 1;
    }
    None
}

/// Finds the matching closing delimiter (`}`, `)`, `]`, `>`) for the opening
/// delimiter at `open_pos`. Respects strings, char literals, and comments.
pub fn find_matching_delim(
    src: &str,
    open_pos: usize,
    open_ch: u8,
    close_ch: u8,
) -> Option<usize> {
    let bytes = src.as_bytes();
    if open_pos >= bytes.len() || bytes[open_pos] != open_ch {
        return None;
    }
    let mut depth = 0usize;
    let mut i = open_pos;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' || b == b'`' {
            let quote = b;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && quote != b'`' && i + 1 < bytes.len() {
                    i += 2;
                    continue;
                }
                if bytes[i] == quote {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        if b == b'\'' {
            if let Some(end) = scan_single_quote(bytes, i) {
                i = end;
                continue;
            }
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            i += 2;
            continue;
        }
        if b == open_ch {
            depth += 1;
        } else if b == close_ch {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return Some(i);
            }
        }
        i += 1;
    }
    None
}

/// Splits `s` by `sep` at nesting depth 0 (ignoring `()`, `[]`, `{}`, `<>` when
/// `track_angles` is true, and strings).
pub fn split_top_level(s: &str, sep: char, track_angles: bool) -> Vec<&str> {
    let bytes = s.as_bytes();
    let mut out = Vec::new();
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    let mut angle = 0usize;
    let mut start = 0usize;
    let mut i = 0usize;

    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' || b == b'`' {
            let quote = b;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && quote != b'`' && i + 1 < bytes.len() {
                    i += 2;
                    continue;
                }
                if bytes[i] == quote {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        if b == b'\'' {
            if let Some(end) = scan_single_quote(bytes, i) {
                i = end;
                continue;
            }
        }
        match b {
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => bracket += 1,
            b']' => bracket = bracket.saturating_sub(1),
            b'{' => brace += 1,
            b'}' => brace = brace.saturating_sub(1),
            b'<' if track_angles => angle += 1,
            b'>' if track_angles => {
                // Ignore `=>` arrow
                if i > 0 && bytes[i - 1] == b'=' {
                    // skip
                } else {
                    angle = angle.saturating_sub(1);
                }
            }
            _ => {}
        }

        let ch = s[i..].chars().next().unwrap();
        if ch == sep && paren == 0 && bracket == 0 && brace == 0 && (!track_angles || angle == 0) {
            out.push(&s[start..i]);
            start = i + ch.len_utf8();
        }
        i += ch.len_utf8();
    }
    if start <= s.len() {
        out.push(&s[start..]);
    }
    out
}

/// Finds the first occurrence of a substring `needle` at delimiter depth 0.
pub fn find_top_level(s: &str, needle: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    let nbytes = needle.as_bytes();
    if nbytes.is_empty() || bytes.len() < nbytes.len() {
        return None;
    }
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' || b == b'`' {
            let quote = b;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && quote != b'`' && i + 1 < bytes.len() {
                    i += 2;
                    continue;
                }
                if bytes[i] == quote {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        if b == b'\'' {
            if let Some(end) = scan_single_quote(bytes, i) {
                i = end;
                continue;
            }
        }
        if paren == 0
            && bracket == 0
            && brace == 0
            && i + nbytes.len() <= bytes.len()
            && &bytes[i..i + nbytes.len()] == nbytes
        {
            return Some(i);
        }
        match b {
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => bracket += 1,
            b']' => bracket = bracket.saturating_sub(1),
            b'{' => brace += 1,
            b'}' => brace = brace.saturating_sub(1),
            _ => {}
        }
        i += 1;
    }
    None
}

/// Splits a block body into top-level statements separated by newlines or `;`,
/// keeping multi-line `{ ... }` blocks (like `if`, `for`, `while`, `switch`, `match`)
/// intact as single statement chunks.
pub fn split_block_statements(body: &str) -> Vec<String> {
    let bytes = body.as_bytes();
    let mut stmts = Vec::new();
    let mut current = String::new();
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    let mut i = 0usize;

    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' || b == b'`' {
            let quote = b;
            let start = i;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && quote != b'`' && i + 1 < bytes.len() {
                    i += 2;
                    continue;
                }
                if bytes[i] == quote {
                    i += 1;
                    break;
                }
                i += 1;
            }
            current.push_str(&body[start..i]);
            continue;
        }
        if b == b'\'' {
            if let Some(end) = scan_single_quote(bytes, i) {
                current.push_str(&body[i..end]);
                i = end;
                continue;
            }
        }

        if paren == 0 && bracket == 0 && brace == 0 {
            if b == b';' {
                let trimmed = current.trim();
                if !trimmed.is_empty() {
                    stmts.push(trimmed.to_string());
                }
                current.clear();
                i += 1;
                continue;
            }
            if b == b'\n' {
                let trimmed = current.trim();
                if !trimmed.is_empty() {
                    // Check if the next non-whitespace token continues the statement
                    let rest = body[i + 1..].trim_start();
                    let continues_else = trimmed.ends_with('}')
                        && (rest.starts_with("else ") || rest.starts_with("else{") || rest.starts_with("else\n"));
                    let continues_chain = rest.starts_with('.')
                        || rest.starts_with("&&")
                        || rest.starts_with("||")
                        || rest.starts_with('?')
                        || (rest.starts_with('{') && !trimmed.ends_with('}') && !trimmed.ends_with(';'));
                    let continues_op = trimmed.ends_with('+')
                        || trimmed.ends_with('-')
                        || trimmed.ends_with('*')
                        || trimmed.ends_with("&&")
                        || trimmed.ends_with("||")
                        || trimmed.ends_with('=')
                        || trimmed.ends_with(',')
                        || trimmed.ends_with('.');
                    if !continues_else && !continues_chain && !continues_op {
                        stmts.push(trimmed.to_string());
                        current.clear();
                        i += 1;
                        continue;
                    }
                }
            }
        }

        match b {
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => bracket += 1,
            b']' => bracket = bracket.saturating_sub(1),
            b'{' => brace += 1,
            b'}' => brace = brace.saturating_sub(1),
            _ => {}
        }

        let ch = body[i..].chars().next().unwrap();
        current.push(ch);
        i += ch.len_utf8();
    }

    let trimmed = current.trim();
    if !trimmed.is_empty() {
        stmts.push(trimmed.to_string());
    }
    stmts
}

/// Scans raw statement text to collect variable names that are mutated
/// (reassigned via `=`, `+=`, `-=`, `++`, `--`, or collection mutated via
/// `.push(`, `append(`, `delete(`, `m[k] =`).
pub fn detect_mutated_vars(body: &str) -> HashSet<String> {
    let mut mutated = HashSet::new();
    for line in body.lines() {
        let t = line.trim();
        // Skip declarations
        let is_decl = t.starts_with("const ")
            || t.starts_with("let ")
            || t.starts_with("var ")
            || t.contains(":=");
        if !is_decl {
            // `x += ...`, `x -= ...`, `x = ...` (not `==`, `!=`, `<=`, `>=`, `=>`)
            for op in ["+=", "-=", "*=", "/="] {
                if let Some((lhs, _)) = t.split_once(op) {
                    if let Some(var) = extract_root_ident(lhs.trim()) {
                        mutated.insert(var);
                    }
                }
            }
            if let Some(pos) = find_plain_assignment(t) {
                let lhs = t[..pos].trim();
                if let Some(var) = extract_root_ident(lhs) {
                    mutated.insert(var);
                }
            }
            // `x++` or `x--`
            let no_semi = t.trim_end_matches(';').trim();
            if let Some(lhs) = no_semi.strip_suffix("++").or_else(|| no_semi.strip_suffix("--")) {
                if let Some(var) = extract_root_ident(lhs.trim()) {
                    mutated.insert(var);
                }
            }
        }
        // `.push(` or `.insert(` or `.remove(`
        for method in [".push(", ".insert(", ".remove(", ".set(", ".delete("] {
            if let Some((lhs, _)) = t.split_once(method) {
                let target = lhs.split_whitespace().last().unwrap_or("");
                if let Some(var) = extract_root_ident(target) {
                    mutated.insert(var);
                }
            }
        }
        // Go `delete(m, k)`
        if let Some(rest) = t.strip_prefix("delete(") {
            if let Some((first, _)) = rest.split_once(',') {
                if let Some(var) = extract_root_ident(first.trim()) {
                    mutated.insert(var);
                }
            }
        }
    }
    mutated
}

/// Finds a plain `=` assignment (not `==`, `===`, `!=`, `<=`, `>=`, `=>`, `:=`, `+=`, `-=`).
pub fn find_plain_assignment(s: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' || b == b'`' {
            let quote = b;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && quote != b'`' && i + 1 < bytes.len() {
                    i += 2;
                    continue;
                }
                if bytes[i] == quote {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        match b {
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => bracket += 1,
            b']' => bracket = bracket.saturating_sub(1),
            b'{' => brace += 1,
            b'}' => brace = brace.saturating_sub(1),
            b'=' if paren == 0 && bracket == 0 && brace == 0 => {
                let prev = if i > 0 { bytes[i - 1] } else { 0 };
                let next = if i + 1 < bytes.len() { bytes[i + 1] } else { 0 };
                if !matches!(prev, b'=' | b'!' | b'<' | b'>' | b':' | b'+' | b'-' | b'*' | b'/')
                    && !matches!(next, b'=' | b'>')
                {
                    return Some(i);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn extract_root_ident(lhs: &str) -> Option<String> {
    let trimmed = lhs.trim();
    let root = trimmed
        .split(['.', '['])
        .next()
        .unwrap_or("")
        .trim();
    if !root.is_empty()
        && root
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_')
        && root
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
    {
        Some(root.to_string())
    } else {
        None
    }
}

/// Rewrites C-family operators (`===`, `==`, `!==`, `!=`, `>=`, `<=`, `>`, `<`,
/// `&&`, `||`, `!`) and identifiers (using `ident_map` for known locals/fns/types)
/// into Clarity plain-English expressions.
pub fn rewrite_common_expr(
    expr: &str,
    ident_map: &HashMap<String, String>,
    convert_unknown_idents: bool,
) -> String {
    let bytes = expr.as_bytes();
    let mut out = String::with_capacity(expr.len() + 16);
    let mut i = 0;

    while i < bytes.len() {
        let b = bytes[i];

        // Double-quoted string literal
        if b == b'"' {
            let start = i + 1;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    break;
                }
                i += 1;
            }
            let body = &expr[start..i.min(bytes.len())];
            out.push('"');
            out.push_str(&escape_braces_in_quoted_body(body));
            out.push('"');
            if i < bytes.len() {
                i += 1;
            }
            continue;
        }

        // Single-quoted string literal (JS/TS) -> double-quoted Clarity string
        if b == b'\'' {
            if let Some(end) = scan_single_quote(bytes, i) {
                let body = &expr[i + 1..end - 1];
                let unescaped = body.replace("\\'", "'").replace('"', "\\\"");
                out.push('"');
                out.push_str(&escape_braces_in_quoted_body(&unescaped));
                out.push('"');
                i = end;
                continue;
            }
        }

        // Backtick template literal (TS: `Hello ${name}` -> "Hello {name}")
        if b == b'`' {
            let start = i + 1;
            i += 1;
            while i < bytes.len() && bytes[i] != b'`' {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                    continue;
                }
                i += 1;
            }
            let body = &expr[start..i.min(bytes.len())];
            out.push('"');
            out.push_str(&convert_ts_template_body(body, ident_map, convert_unknown_idents));
            out.push('"');
            if i < bytes.len() {
                i += 1;
            }
            continue;
        }

        // Operators
        if i + 3 <= bytes.len() && &bytes[i..i + 3] == b"===" {
            push_spaced_op(&mut out, "is");
            i += 3;
            continue;
        }
        if i + 3 <= bytes.len() && &bytes[i..i + 3] == b"!==" {
            push_spaced_op(&mut out, "is not");
            i += 3;
            continue;
        }
        if i + 2 <= bytes.len() {
            match &bytes[i..i + 2] {
                b"==" => {
                    push_spaced_op(&mut out, "is");
                    i += 2;
                    continue;
                }
                b"!=" => {
                    push_spaced_op(&mut out, "is not");
                    i += 2;
                    continue;
                }
                b">=" => {
                    push_spaced_op(&mut out, "is at least");
                    i += 2;
                    continue;
                }
                b"<=" => {
                    push_spaced_op(&mut out, "is at most");
                    i += 2;
                    continue;
                }
                b"&&" => {
                    push_spaced_op(&mut out, "and");
                    i += 2;
                    continue;
                }
                b"||" => {
                    // Rust zero-arg closure `|| expr` after `(`, `,`, `=`, `{`
                    let prev_non_ws = out.trim_end().chars().next_back();
                    if matches!(prev_non_ws, Some('(' | ',' | '=' | '{')) || prev_non_ws.is_none() {
                        out.push_str("do ");
                    } else {
                        push_spaced_op(&mut out, "or");
                    }
                    i += 2;
                    continue;
                }
                b"??" => {
                    push_spaced_op(&mut out, "or default");
                    i += 2;
                    continue;
                }
                b"::" => {
                    // Strip Rust turbofish `::<T>`
                    if i + 2 < bytes.len() && bytes[i + 2] == b'<' {
                        if let Some(close) = find_matching_delim(expr, i + 2, b'<', b'>') {
                            i = close + 1;
                            continue;
                        }
                    }
                    out.push('.');
                    i += 2;
                    continue;
                }
                _ => {}
            }
        }

        match b {
            b'>' => {
                push_spaced_op(&mut out, "is above");
                i += 1;
                continue;
            }
            b'<' => {
                push_spaced_op(&mut out, "is below");
                i += 1;
                continue;
            }
            b'!' => {
                // Keep Rust macro suffix `!` (e.g. `format!`, `vec!`, `print!`) intact
                let prev_is_ident = i > 0
                    && (bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
                if prev_is_ident {
                    out.push('!');
                } else {
                    if !out.is_empty() && !out.ends_with([' ', '(', '[']) {
                        out.push(' ');
                    }
                    out.push_str("not ");
                }
                i += 1;
                continue;
            }
            b'?' => {
                // Rust `?` postfix error propagation
                push_spaced_op(&mut out, "or fail");
                i += 1;
                continue;
            }
            _ => {}
        }

        // Identifiers
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let word = &expr[start..i];
            let prev_char = expr[..start].chars().next_back();
            let is_member_access = prev_char == Some('.') || expr[..start].ends_with("::");

            if let Some(mapped) = ident_map.get(word) {
                out.push_str(mapped);
            } else {
                match word {
                    "true" | "false" | "none" | "some" | "ok" | "error" | "print" | "new"
                    | "is" | "and" | "or" | "not" | "if" | "else" => out.push_str(word),
                    "null" | "undefined" | "nil" | "None" => out.push_str("none"),
                    "Some" => out.push_str("some"),
                    "Ok" => out.push_str("ok"),
                    "Err" => out.push_str("error"),
                    _ if is_member_access => {
                        out.push_str(&to_clarity_value_name(word));
                    }
                    _ if convert_unknown_idents => {
                        out.push_str(&to_clarity_value_name(word));
                    }
                    _ => out.push_str(word),
                }
            }
            continue;
        }

        // Avoid double spaces introduced after spaced operators
        if b == b' ' && out.ends_with(' ') {
            i += 1;
            continue;
        }

        let ch = expr[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }

    out.trim().to_string()
}

fn push_spaced_op(out: &mut String, op: &str) {
    if !out.is_empty() && !out.ends_with(' ') {
        out.push(' ');
    }
    out.push_str(op);
    out.push(' ');
}

fn convert_ts_template_body(
    body: &str,
    ident_map: &HashMap<String, String>,
    convert_unknown_idents: bool,
) -> String {
    let bytes = body.as_bytes();
    let mut out = String::with_capacity(body.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'$' && i + 1 < bytes.len() && bytes[i + 1] == b'{' {
            if let Some(close) = find_matching_delim(body, i + 1, b'{', b'}') {
                let inner = &body[i + 2..close];
                let rewritten = rewrite_common_expr(inner, ident_map, convert_unknown_idents);
                out.push('{');
                out.push_str(&rewritten);
                out.push('}');
                i = close + 1;
                continue;
            }
        }
        match bytes[i] {
            b'{' => out.push_str("{{"),
            b'}' => out.push_str("}}"),
            b'"' => out.push_str("\\\""),
            b'\n' => out.push_str("\\n"),
            _ => {
                let ch = body[i..].chars().next().unwrap();
                out.push(ch);
                i += ch.len_utf8();
                continue;
            }
        }
        i += 1;
    }
    out
}

/// Indents every non-empty line of `text` by `spaces` spaces.
pub fn indent_lines(text: &str, spaces: usize) -> String {
    let prefix = " ".repeat(spaces);
    let mut out = String::new();
    for line in text.lines() {
        if line.trim().is_empty() {
            out.push('\n');
        } else {
            out.push_str(&prefix);
            out.push_str(line);
            out.push('\n');
        }
    }
    out
}
