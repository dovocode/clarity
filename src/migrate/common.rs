//! Shared scanning, splitting, and expression-rewriting helpers used by the
//! TypeScript, Go, and Rust migrators.

use std::collections::{HashMap, HashSet};

use crate::migrate::naming::{
    escape_braces_in_quoted_body, to_clarity_member_name, to_clarity_value_name,
};

/// Returns 1-based line number for a byte offset in `src`.
pub fn line_number_at(src: &str, offset: usize) -> usize {
    let clamped = offset.min(src.len());
    src[..clamped].bytes().filter(|&b| b == b'\n').count() + 1
}

/// Scans a Rust raw string literal (`r"..."`, `r#"..."#`, `br"..."`, `br#"..."#`, `cr"..."`)
/// starting at `start`.
pub fn scan_rust_raw_string(bytes: &[u8], start: usize) -> Option<usize> {
    if start >= bytes.len() {
        return None;
    }
    if start > 0 && (bytes[start - 1].is_ascii_alphanumeric() || bytes[start - 1] == b'_') {
        return None;
    }
    let mut i = if bytes[start] == b'r' {
        start + 1
    } else if (bytes[start] == b'b' || bytes[start] == b'c')
        && start + 1 < bytes.len()
        && bytes[start + 1] == b'r'
    {
        start + 2
    } else {
        return None;
    };
    let mut hashes = 0usize;
    while i < bytes.len() && bytes[i] == b'#' {
        hashes += 1;
        i += 1;
    }
    if i >= bytes.len() || bytes[i] != b'"' {
        return None;
    }
    i += 1;
    while i < bytes.len() {
        if bytes[i] == b'"' {
            let mut matched = 0usize;
            while matched < hashes && i + 1 + matched < bytes.len() && bytes[i + 1 + matched] == b'#'
            {
                matched += 1;
            }
            if matched == hashes {
                return Some(i + 1 + hashes);
            }
        }
        i += 1;
    }
    Some(bytes.len())
}

/// Scans a Rust byte string (`b"..."`) or byte char literal (`b'x'`, `b'\n'`) starting at `start`.
pub fn scan_rust_byte_literal(bytes: &[u8], start: usize) -> Option<usize> {
    if start + 1 >= bytes.len() || bytes[start] != b'b' {
        return None;
    }
    if start > 0 && (bytes[start - 1].is_ascii_alphanumeric() || bytes[start - 1] == b'_') {
        return None;
    }
    if bytes[start + 1] == b'"' {
        let mut i = start + 2;
        while i < bytes.len() {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if bytes[i] == b'"' {
                return Some(i + 1);
            }
            i += 1;
        }
        return Some(bytes.len());
    }
    if bytes[start + 1] == b'\'' {
        return scan_single_quote(bytes, start + 1);
    }
    None
}

/// Strips `//` line comments and `/* ... */` block comments while preserving
/// string literals and newline counts (so line numbers stay accurate).
pub fn strip_c_style_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        // Rust raw string literal `r"..."` / `r#"..."#` / `br#"..."#` and byte literals `b"..."` / `b'x'`
        if matches!(b, b'r' | b'b' | b'c')
            && let Some(end) = scan_rust_raw_string(bytes, i)
                .or_else(|| scan_rust_byte_literal(bytes, i))
        {
            out.push_str(&src[i..end]);
            i = end;
            continue;
        }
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
        if matches!(b, b'r' | b'b' | b'c')
            && let Some(end) = scan_rust_raw_string(bytes, i)
                .or_else(|| scan_rust_byte_literal(bytes, i))
        {
            i = end;
            continue;
        }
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
        if matches!(b, b'r' | b'b' | b'c')
            && let Some(end) = scan_rust_raw_string(bytes, i)
                .or_else(|| scan_rust_byte_literal(bytes, i))
        {
            i = end;
            continue;
        }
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
        if matches!(b, b'r' | b'b' | b'c')
            && let Some(end) = scan_rust_raw_string(bytes, i)
                .or_else(|| scan_rust_byte_literal(bytes, i))
        {
            i = end;
            continue;
        }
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
        if matches!(b, b'r' | b'b' | b'c')
            && let Some(end) = scan_rust_raw_string(bytes, i)
                .or_else(|| scan_rust_byte_literal(bytes, i))
        {
            current.push_str(&body[i..end]);
            i = end;
            continue;
        }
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
                // Keep Go `if init; cond {` and `for init; cond; post {` headers intact
                let in_go_header = (trimmed.starts_with("if ") || trimmed.starts_with("for "))
                    && !trimmed.contains('{');
                if !in_go_header {
                    if !trimmed.is_empty() {
                        stmts.push(trimmed.to_string());
                    }
                    current.clear();
                    i += 1;
                    continue;
                }
            }
            if b == b'\n' {
                let trimmed = current.trim();
                if !trimmed.is_empty() {
                    // Check if the next non-whitespace token continues the statement
                    let rest = body[i + 1..].trim_start();
                    let starts_else = rest.starts_with("else ")
                        || rest.starts_with("else{")
                        || rest.starts_with("else\n");
                    let starts_catch_finally = rest.starts_with("catch ")
                        || rest.starts_with("catch(")
                        || rest.starts_with("catch{")
                        || rest.starts_with("finally ")
                        || rest.starts_with("finally{");
                    let continues_else = starts_else
                        || (trimmed.ends_with('}') && starts_catch_finally);
                    let continues_chain = rest.starts_with('.')
                        || rest.starts_with("&&")
                        || rest.starts_with("||")
                        || rest.starts_with("??")
                        || rest.starts_with('?')
                        || rest.starts_with(": ")
                        || rest.starts_with(":\n")
                        || rest.starts_with(":\r")
                        || (rest.starts_with('{') && !trimmed.ends_with('}') && !trimmed.ends_with(';'));
                    let continues_op = trimmed.ends_with('+')
                        || trimmed.ends_with('-')
                        || trimmed.ends_with('*')
                        || trimmed.ends_with("&&")
                        || trimmed.ends_with("||")
                        || trimmed.ends_with("??")
                        || trimmed.ends_with('?')
                        || (trimmed.ends_with(':')
                            && !trimmed.starts_with("case ")
                            && trimmed != "default:"
                            && trimmed.contains('?'))
                        || trimmed.ends_with('=')
                        || trimmed.ends_with(',')
                        || trimmed.ends_with('.')
                        || trimmed.ends_with("->")
                        || trimmed.ends_with("=>")
                        || trimmed.ends_with('|');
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
        if matches!(b, b'r' | b'b' | b'c')
            && let Some(end) = scan_rust_raw_string(bytes, i)
                .or_else(|| scan_rust_byte_literal(bytes, i))
        {
            i = end;
            continue;
        }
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
/// into Clarity plain-English expressions (without Rust `?` -> `or fail` conversion).
pub fn rewrite_common_expr(
    expr: &str,
    ident_map: &HashMap<String, String>,
    convert_unknown_idents: bool,
) -> String {
    rewrite_common_expr_with_opts_ex(expr, ident_map, convert_unknown_idents, false, false)
}

/// Like `rewrite_common_expr`, tailored for TypeScript: preserves exact member/property
/// names after `.` (such as wire payload fields `token.expires_in`, `customAttributes.crm_id`,
/// and constant keys `jobConfig.KEY`) instead of camelCasing them.
pub fn rewrite_ts_common_expr(
    expr: &str,
    ident_map: &HashMap<String, String>,
) -> String {
    rewrite_common_expr_with_opts_ex(expr, ident_map, false, false, true)
}

/// Like `rewrite_common_expr`, with Rust postfix `?` -> `or fail` enabled.
pub fn rewrite_rust_common_expr(
    expr: &str,
    ident_map: &HashMap<String, String>,
    convert_unknown_idents: bool,
) -> String {
    rewrite_common_expr_with_opts_ex(expr, ident_map, convert_unknown_idents, true, false)
}

pub fn rewrite_common_expr_with_opts(
    expr: &str,
    ident_map: &HashMap<String, String>,
    convert_unknown_idents: bool,
    allow_rust_try: bool,
) -> String {
    rewrite_common_expr_with_opts_ex(
        expr,
        ident_map,
        convert_unknown_idents,
        allow_rust_try,
        false,
    )
}

fn rewrite_common_expr_with_opts_ex(
    expr: &str,
    ident_map: &HashMap<String, String>,
    convert_unknown_idents: bool,
    allow_rust_try: bool,
    preserve_member_case: bool,
) -> String {
    let bytes = expr.as_bytes();
    let mut out = String::with_capacity(expr.len() + 16);
    let mut i = 0;

    while i < bytes.len() {
        let b = bytes[i];

        // Rust raw string literal `r"..."` / `r#"..."#` / `br#"..."#` -> regular Clarity string
        if matches!(b, b'r' | b'b' | b'c')
            && let Some(end) = scan_rust_raw_string(bytes, i)
        {
            let raw_tok = &expr[i..end];
            if let Some(first_q) = raw_tok.find('"')
                && let Some(last_q) = raw_tok.rfind('"')
                && last_q > first_q
            {
                let body = &raw_tok[first_q + 1..last_q];
                let escaped = body
                    .replace('\\', "\\\\")
                    .replace('"', "\\\"")
                    .replace('{', "{{")
                    .replace('}', "}}");
                out.push('"');
                out.push_str(&escaped);
                out.push('"');
            } else {
                out.push_str(raw_tok);
            }
            i = end;
            continue;
        }

        // Rust byte string / byte char literal `b"..."` / `b'x'` -> Clarity string
        if b == b'b'
            && let Some(end) = scan_rust_byte_literal(bytes, i)
        {
            let raw_tok = &expr[i + 1..end];
            if raw_tok.len() >= 2 && raw_tok.starts_with('"') && raw_tok.ends_with('"') {
                let body = &raw_tok[1..raw_tok.len() - 1];
                out.push('"');
                out.push_str(&escape_braces_in_quoted_body(body));
                out.push('"');
            } else if raw_tok.len() >= 2 && raw_tok.starts_with('\'') && raw_tok.ends_with('\'') {
                let body = &raw_tok[1..raw_tok.len() - 1];
                let unescaped = body.replace("\\'", "'").replace('"', "\\\"");
                out.push('"');
                out.push_str(&escape_braces_in_quoted_body(&unescaped));
                out.push('"');
            } else {
                out.push_str(&expr[i..end]);
            }
            i = end;
            continue;
        }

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

        // Backtick template literal (TS: `Hello ${name}` -> "Hello {name}") or Go raw string
        if b == b'`' {
            let start = i + 1;
            i += 1;
            while i < bytes.len() && bytes[i] != b'`' {
                if bytes[i] == b'\\'
                    && i + 1 < bytes.len()
                    && matches!(bytes[i + 1], b'`' | b'$')
                {
                    i += 2;
                    continue;
                }
                i += 1;
            }
            let body = &expr[start..i.min(bytes.len())];
            out.push('"');
            out.push_str(&convert_ts_template_body(
                body,
                ident_map,
                convert_unknown_idents,
                preserve_member_case,
            ));
            out.push('"');
            if i < bytes.len() {
                i += 1;
            }
            continue;
        }

        // 3-char operators
        if i + 3 <= bytes.len() {
            match &bytes[i..i + 3] {
                b"===" => {
                    push_spaced_op(&mut out, "is");
                    i += 3;
                    continue;
                }
                b"!==" => {
                    push_spaced_op(&mut out, "is not");
                    i += 3;
                    continue;
                }
                b">>>" | b"<<=" | b">>=" | b"..=" => {
                    out.push_str(&expr[i..i + 3]);
                    i += 3;
                    continue;
                }
                b"??=" | b"&&=" | b"||=" => {
                    out.push_str(&expr[i..i + 3]);
                    i += 3;
                    continue;
                }
                _ => {}
            }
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
                b"=>" | b"->" | b"<<" | b">>" | b".." => {
                    out.push_str(&expr[i..i + 2]);
                    i += 2;
                    continue;
                }
                b"?." | b"?[" | b"?(" if !allow_rust_try => {
                    out.push_str(&expr[i..i + 2]);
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
                        out.push_str("with () returns ");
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

        // Preserve generic type arguments on TS/Rust calls and type assertions
        // (e.g. `vi.fn<AxiosAdapter>(...)`, `Partial<Payment>`, `Record<string, unknown>`)
        // instead of treating `<` / `>` as comparison operators.
        if b == b'<'
            && let Some((generic_rendered, next_i)) = scan_generic_type_args(
                expr,
                i,
                ident_map,
                convert_unknown_idents,
                preserve_member_case,
            )
        {
            out.push_str(&generic_rendered);
            i = next_i;
            continue;
        }

        // Preserve JSX/TSX tags (`<Tag ...>`, `</Tag>`, `<>`, `</>`) while translating `{...}` expressions inside them
        if b == b'<'
            && let Some((jsx_rendered, next_i)) = scan_jsx_tag(
                expr,
                i,
                ident_map,
                convert_unknown_idents,
                preserve_member_case,
            )
        {
            out.push_str(&jsx_rendered);
            i = next_i;
            continue;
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
                // Keep Rust macro suffix `!` (e.g. `format!`, `vec!`, `print!`) intact;
                // strip TypeScript postfix non-null assertions (`rows()[0]!`, `x!.foo`, `val!`).
                let prev_is_postfix = i > 0
                    && (bytes[i - 1].is_ascii_alphanumeric()
                        || matches!(bytes[i - 1], b'_' | b')' | b']'));
                if prev_is_postfix {
                    if allow_rust_try {
                        out.push('!');
                    }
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
                // TypeScript optional chaining `?.`
                if i + 1 < bytes.len() && bytes[i + 1] == b'.' && !allow_rust_try {
                    out.push_str("?.");
                    i += 2;
                    continue;
                }
                if allow_rust_try {
                    // Rust chained `a()?.b()` -> `(a() or fail).b()`
                    if i + 1 < bytes.len() && bytes[i + 1] == b'.' {
                        wrap_preceding_receiver_with_or_fail(&mut out);
                    } else {
                        push_spaced_op(&mut out, "or fail");
                    }
                    i += 1;
                    continue;
                }
                out.push('?');
                i += 1;
                continue;
            }
            b'*' | b'/' | b'%' => {
                // Normalize cramped binary arithmetic like `(weight/500)*150` -> `(weight / 500) * 150`
                let prev_non_ws = out.trim_end().as_bytes().last().copied();
                let next_b = bytes.get(i + 1).copied();
                let is_comment = b == b'/' && matches!(next_b, Some(b'/' | b'*'));
                let is_assign = next_b == Some(b'=');
                let left_operand = prev_non_ws
                    .is_some_and(|p| p.is_ascii_alphanumeric() || matches!(p, b')' | b']' | b'_'));
                let right_operand = next_b
                    .is_some_and(|n| n.is_ascii_alphanumeric() || matches!(n, b'(' | b'[' | b'_'));
                if !is_comment && !is_assign && left_operand && right_operand {
                    let op = match b {
                        b'*' => "*",
                        b'/' => "/",
                        _ => "%",
                    };
                    push_spaced_op(&mut out, op);
                    i += 1;
                    continue;
                }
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

            if is_member_access {
                if preserve_member_case {
                    out.push_str(word);
                } else {
                    out.push_str(&to_clarity_member_name(word));
                }
            } else if let Some(mapped) = ident_map.get(word) {
                out.push_str(mapped);
            } else {
                match word {
                    "true" | "false" | "none" | "some" | "ok" | "error" | "print" | "new"
                    | "is" | "and" | "or" | "not" | "if" | "else" | "await" | "in" => {
                        out.push_str(word)
                    }
                    "null" | "undefined" | "nil" | "None" => out.push_str("none"),
                    "Some" => out.push_str("some"),
                    "Ok" => out.push_str("ok"),
                    "Err" => out.push_str("error"),
                    _ if convert_unknown_idents => {
                        out.push_str(&to_clarity_value_name(word));
                    }
                    _ => out.push_str(word),
                }
            }
            continue;
        }

        // Avoid stray leading spaces right after a newline and double spaces after spaced operators
        if (b == b' ' || b == b'\t') && (out.ends_with(' ') || out.ends_with('\n')) {
            i += 1;
            continue;
        }

        let ch = expr[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }

    let mut result = out.trim().to_string();
    result = simplify_clarity_idioms(&result);
    result
}

fn wrap_preceding_receiver_with_or_fail(out: &mut String) {
    let trimmed_len = out.trim_end().len();
    out.truncate(trimmed_len);
    let bytes = out.as_bytes();
    let mut start = bytes.len();
    let mut paren = 0usize;
    let mut bracket = 0usize;
    while start > 0 {
        let b = bytes[start - 1];
        match b {
            b')' => {
                paren += 1;
                start -= 1;
            }
            b'(' => {
                if paren == 0 {
                    break;
                }
                paren -= 1;
                start -= 1;
            }
            b']' => {
                bracket += 1;
                start -= 1;
            }
            b'[' => {
                if bracket == 0 {
                    break;
                }
                bracket -= 1;
                start -= 1;
            }
            _ if paren > 0 || bracket > 0 => {
                start -= 1;
            }
            _ if b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.') => {
                start -= 1;
            }
            _ => break,
        }
    }
    if start < out.len() {
        out.insert(start, '(');
        out.push_str(" or fail)");
    } else {
        push_spaced_op(out, "or fail");
    }
}

/// Simplifies verbose translated collection checks into idiomatic Balanced Clarity:
/// - `x.length == 0` / `length of (x) == 0` -> `x is empty`
/// - `x.length > 0` / `x.length != 0` / `x.length >= 1` -> `x is not empty`
pub fn simplify_clarity_idioms(s: &str) -> String {
    let mut out = s.to_string();
    // Simplify `<target>.length == 0` / `> 0` / `!= 0` / `>= 1`
    let mut search_from = 0usize;
    while let Some(rel) = out[search_from..].find(".length") {
        let pos = search_from + rel;
        let after = &out[pos + ".length".len()..];
        let matched = [
            (" == 0", " is empty"),
            (" > 0", " is not empty"),
            (" != 0", " is not empty"),
            (" >= 1", " is not empty"),
            (" is 0", " is empty"),
            (" is above 0", " is not empty"),
            (" is not 0", " is not empty"),
            (" is at least 1", " is not empty"),
        ]
        .into_iter()
        .find_map(|(suffix, repl)| {
            if after.starts_with(suffix) {
                let next_ch = after[suffix.len()..].chars().next();
                if next_ch.is_none_or(|c| !c.is_ascii_alphanumeric() && c != '_') {
                    return Some((suffix.len(), repl));
                }
            }
            None
        });
        if let Some((suffix_len, repl)) = matched {
            out.replace_range(pos..pos + ".length".len() + suffix_len, repl);
            search_from = pos + repl.len();
        } else {
            search_from = pos + ".length".len();
        }
    }
    // Also simplify `length of (x) == 0` / `> 0` / `!= 0` / `>= 1`
    let mut search_from = 0usize;
    while let Some(rel) = out[search_from..].find("length of (") {
        let pos = search_from + rel;
        let lp = pos + "length of ".len();
        let Some(rp) = find_matching_delim(&out, lp, b'(', b')') else {
            search_from = lp + 1;
            continue;
        };
        let target = out[lp + 1..rp].trim().to_string();
        let after = &out[rp + 1..];
        let matched = [
            (" == 0", " is empty"),
            (" > 0", " is not empty"),
            (" != 0", " is not empty"),
            (" >= 1", " is not empty"),
            (" is 0", " is empty"),
            (" is above 0", " is not empty"),
            (" is not 0", " is not empty"),
            (" is at least 1", " is not empty"),
        ]
        .into_iter()
        .find_map(|(suffix, repl)| {
            if after.starts_with(suffix) {
                let next_ch = after[suffix.len()..].chars().next();
                if next_ch.is_none_or(|c| !c.is_ascii_alphanumeric() && c != '_') {
                    return Some((suffix.len(), repl));
                }
            }
            None
        });
        if let Some((suffix_len, repl)) = matched {
            let replacement = format!("{}{}", target, repl);
            out.replace_range(pos..rp + 1 + suffix_len, &replacement);
            search_from = pos + replacement.len();
        } else {
            search_from = rp + 1;
        }
    }
    out = collapse_duplicate_none_checks(&out);
    out = collapse_negated_contains(&out);
    out = collapse_repeated_eq_chains(&out);
    out = strip_inline_trailing_commas(&out);
    out
}

/// Formats a plain-English assignment statement (`set target to val`), turning
/// `x = x + y` into `increase x by y` and `x = x - y` into `decrease x by y`.
pub fn format_assignment_stmt(target: &str, val: &str) -> String {
    let t = target.trim();
    let v = val.trim();
    if is_simple_expr_token(t) {
        if let Some(rhs) = v.strip_prefix(&format!("{} + ", t)) {
            let rhs = rhs.trim();
            if !rhs.is_empty() && !rhs.contains('\n') {
                return format!("increase {} by {}", t, rhs);
            }
        }
        if let Some(rhs) = v.strip_prefix(&format!("{} - ", t)) {
            let rhs = rhs.trim();
            if !rhs.is_empty() && !rhs.contains('\n') {
                return format!("decrease {} by {}", t, rhs);
            }
        }
    }
    format!("set {} to {}", t, v)
}

/// Formats a compound assignment (`+=`, `-=`, `*=`, `/=`) in plain English.
pub fn format_compound_assignment_stmt(target: &str, op: &str, val: &str) -> String {
    let t = target.trim();
    let v = val.trim();
    match op {
        "+=" => format!("increase {} by {}", t, v),
        "-=" => format!("decrease {} by {}", t, v),
        "*=" => format!("set {} to {} * {}", t, t, v),
        "/=" => format!("set {} to {} / {}", t, t, v),
        _ => format!("set {} to {}", t, v),
    }
}

fn collapse_duplicate_none_checks(s: &str) -> String {
    let mut out = s.to_string();
    for (op, join) in [
        (" is none", " or "),
        (" is not none", " and "),
        (" == none", " or "),
        (" != none", " and "),
    ] {
        let mut search = 0usize;
        while let Some(rel) = out[search..].find(op) {
            let pos = search + rel;
            let lhs = extract_left_simple_expr(&out[..pos]);
            let after = &out[pos + op.len()..];
            let dup = format!("{}{}{}", join, lhs, op);
            if !lhs.is_empty() && after.starts_with(&dup) {
                out.replace_range(pos + op.len()..pos + op.len() + dup.len(), "");
            }
            search = pos + op.len();
        }
    }
    out
}

fn collapse_negated_contains(s: &str) -> String {
    let mut out = s.to_string();
    let mut search = 0usize;
    while let Some(rel) = out[search..].find("not ") {
        let pos = search + rel;
        let prev_ok = pos == 0
            || (!out.as_bytes()[pos - 1].is_ascii_alphanumeric() && out.as_bytes()[pos - 1] != b'_');
        if !prev_ok {
            search = pos + 4;
            continue;
        }
        let after_not = &out[pos + 4..];
        if let Some(c_pos) = find_top_level(after_not, " contains ") {
            let col = after_not[..c_pos].trim();
            if is_simple_expr_token(col) {
                let item_rest = &after_not[c_pos + " contains ".len()..];
                let item_end = find_simple_operand_end(item_rest);
                let item = item_rest[..item_end].trim();
                if !item.is_empty() {
                    let repl = format!("{} is not in {}", item, col);
                    let total_end = pos + 4 + c_pos + " contains ".len() + item_end;
                    out.replace_range(pos..total_end, &repl);
                    search = pos + repl.len();
                    continue;
                }
            }
        }
        search = pos + 4;
    }
    out
}

fn collapse_repeated_eq_chains(s: &str) -> String {
    let mut out = fold_chain_op(s, " or ", " is ", " is in ");
    out = fold_chain_op(&out, " and ", " is not ", " is not in ");
    out = fold_chain_op(&out, " or ", " == ", " is in ");
    out = fold_chain_op(&out, " and ", " != ", " is not in ");
    out
}

fn fold_chain_op(s: &str, join: &str, cmp: &str, result_op: &str) -> String {
    let parts = split_top_level_str(s, join);
    if parts.len() < 2 {
        return s.to_string();
    }
    let mut rebuilt: Vec<String> = Vec::new();
    let mut i = 0usize;
    let mut changed = false;
    while i < parts.len() {
        if let Some((lhs, rhs)) = split_simple_cmp(parts[i], cmp) {
            let mut vals = vec![rhs.to_string()];
            let mut j = i + 1;
            while j < parts.len() {
                if let Some((next_lhs, next_rhs)) = split_simple_cmp(parts[j], cmp)
                    && next_lhs == lhs
                {
                    vals.push(next_rhs.to_string());
                    j += 1;
                } else {
                    break;
                }
            }
            if vals.len() >= 2 {
                rebuilt.push(format!("{}{}[{}]", lhs, result_op, vals.join(", ")));
                changed = true;
                i = j;
                continue;
            }
        }
        rebuilt.push(parts[i].to_string());
        i += 1;
    }
    if changed {
        rebuilt.join(join)
    } else {
        s.to_string()
    }
}

fn split_simple_cmp<'a>(part: &'a str, cmp: &str) -> Option<(&'a str, &'a str)> {
    let trimmed = part.trim();
    let pos = find_top_level(trimmed, cmp)?;
    let lhs = trimmed[..pos].trim();
    let rhs = trimmed[pos + cmp.len()..].trim();
    if is_simple_expr_token(lhs) && is_simple_literal_or_ident(rhs) {
        Some((lhs, rhs))
    } else {
        None
    }
}

fn split_top_level_str<'a>(s: &'a str, sep: &str) -> Vec<&'a str> {
    let mut parts = Vec::new();
    let mut start = 0usize;
    let mut cur = s;
    while let Some(pos) = find_top_level(cur, sep) {
        parts.push(&s[start..start + pos]);
        start += pos + sep.len();
        cur = &s[start..];
    }
    parts.push(&s[start..]);
    parts
}

fn extract_left_simple_expr(before: &str) -> &str {
    let trimmed = before.trim_end();
    let bytes = trimmed.as_bytes();
    let mut start = bytes.len();
    while start > 0 {
        let b = bytes[start - 1];
        if b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'?') {
            start -= 1;
        } else {
            break;
        }
    }
    &trimmed[start..]
}

fn is_simple_expr_token(s: &str) -> bool {
    !s.is_empty()
        && !s.contains(' ')
        && !s.contains('\n')
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'?' | b'[' | b']'))
}

fn is_simple_literal_or_ident(s: &str) -> bool {
    if s.is_empty() || s.contains('\n') {
        return false;
    }
    if s.starts_with('"') && s.ends_with('"') && s.len() >= 2 {
        return true;
    }
    if s.bytes().all(|b| b.is_ascii_digit() || b == b'_' || b == b'-') {
        return true;
    }
    is_simple_expr_token(s)
}

fn find_simple_operand_end(s: &str) -> usize {
    let bytes = s.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() && bytes[i] == b' ' {
        i += 1;
    }
    if i < bytes.len() && bytes[i] == b'"' {
        i += 1;
        while i < bytes.len() {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if bytes[i] == b'"' {
                return i + 1;
            }
            i += 1;
        }
        return bytes.len();
    }
    let mut paren = 0usize;
    let mut bracket = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        match b {
            b'(' => paren += 1,
            b')' => {
                if paren == 0 {
                    break;
                }
                paren -= 1;
            }
            b'[' => bracket += 1,
            b']' => {
                if bracket == 0 {
                    break;
                }
                bracket -= 1;
            }
            b' ' | b',' | b';' | b'\n' | b'}' if paren == 0 && bracket == 0 => break,
            _ => {}
        }
        i += 1;
    }
    i
}

fn strip_inline_trailing_commas(s: &str) -> String {
    let bytes = s.as_bytes();
    let mut out = String::with_capacity(s.len());
    let mut in_str = false;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if b == b'\\' && i + 1 < bytes.len() {
                out.push_str(&s[i..i + 2]);
                i += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
            let ch = s[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
            continue;
        }
        if b == b'"' {
            in_str = true;
            out.push('"');
            i += 1;
            continue;
        }
        if b == b',' {
            let mut j = i + 1;
            while j < bytes.len() && bytes[j] == b' ' {
                j += 1;
            }
            if j < bytes.len() && bytes[j] == b')' {
                i = j;
                continue;
            }
        }
        let ch = s[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

fn scan_generic_type_args(
    expr: &str,
    start: usize,
    ident_map: &HashMap<String, String>,
    convert_unknown_idents: bool,
    preserve_member_case: bool,
) -> Option<(String, usize)> {
    let bytes = expr.as_bytes();
    if bytes.get(start) != Some(&b'<') || start == 0 {
        return None;
    }
    let prev = bytes[start - 1];
    if !(prev.is_ascii_alphanumeric() || prev == b'_') {
        return None;
    }
    let next_b = *bytes.get(start + 1)?;
    if !(next_b.is_ascii_alphabetic() || matches!(next_b, b'{' | b'[' | b'(' | b'"' | b'\'')) {
        return None;
    }
    let mut depth = 0usize;
    let mut paren = 0usize;
    let mut brace = 0usize;
    let mut bracket = 0usize;
    let mut i = start;
    let mut close = None;
    while i < bytes.len() {
        let b = bytes[i];
        match b {
            b'"' | b'\'' | b'`' => {
                let q = b;
                i += 1;
                while i < bytes.len() && bytes[i] != q {
                    if bytes[i] == b'\\' && i + 1 < bytes.len() {
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
            }
            b'(' => paren += 1,
            b')' => {
                if paren == 0 {
                    return None;
                }
                paren -= 1;
            }
            b'{' => brace += 1,
            b'}' => {
                if brace == 0 {
                    return None;
                }
                brace -= 1;
            }
            b'[' => bracket += 1,
            b']' => {
                if bracket == 0 {
                    return None;
                }
                bracket -= 1;
            }
            b'<' if paren == 0 && brace == 0 && bracket == 0 => depth += 1,
            b'>' if paren == 0 && brace == 0 && bracket == 0 => {
                if i > 0 && bytes[i - 1] == b'=' {
                } else {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        close = Some(i);
                        break;
                    }
                }
            }
            b';' | b'\n' if brace == 0 => return None,
            _ => {}
        }
        i += 1;
    }
    let close = close?;
    let inner = expr[start + 1..close].trim();
    if inner.is_empty() {
        return None;
    }
    if inner.contains("&&") || inner.contains("||") || inner.contains("==") || inner.contains("!=") {
        return None;
    }
    let after = bytes.get(close + 1).copied();
    let valid_after = after.is_none_or(|b| {
        matches!(
            b,
            b'(' | b')' | b',' | b']' | b'}' | b';' | b'.' | b' ' | b'\t' | b'\n' | b'\r' | b'?'
        )
    });
    if !valid_after {
        return None;
    }
    let first_tok = inner
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .next()
        .unwrap_or("");
    let looks_like_type = after == Some(b'(')
        || first_tok.chars().next().is_some_and(|c| c.is_ascii_uppercase())
        || matches!(
            first_tok,
            "string"
                | "number"
                | "boolean"
                | "unknown"
                | "any"
                | "void"
                | "never"
                | "typeof"
                | "keyof"
        )
        || inner.starts_with('{')
        || inner.starts_with('[');
    if !looks_like_type {
        return None;
    }
    let mapped_args: Vec<String> = split_top_level(inner, ',', true)
        .into_iter()
        .map(str::trim)
        .filter(|a| !a.is_empty())
        .map(|a| match a {
            "string" => "Text".to_string(),
            "number" | "bigint" => "Integer".to_string(),
            "boolean" => "Boolean".to_string(),
            "unknown" | "any" => "Any".to_string(),
            "void" => "Nothing".to_string(),
            _ => {
                if let Some(m) = ident_map.get(a) {
                    m.clone()
                } else if a.contains('<') {
                    rewrite_common_expr_with_opts_ex(
                        a,
                        ident_map,
                        convert_unknown_idents,
                        false,
                        preserve_member_case,
                    )
                } else {
                    a.to_string()
                }
            }
        })
        .collect();
    Some((format!("<{}>", mapped_args.join(", ")), close + 1))
}

/// Formats a plain-English optional type (`optional T`), wrapping compound types
/// like `A or B` or `A and B` in parentheses when needed.
pub fn format_optional_type(inner: &str) -> String {
    let t = inner.trim();
    if t.starts_with("optional ") {
        return t.to_string();
    }
    if t.contains(" or ") || t.contains(" and ") || t.contains(" fails with ") || t.contains(" returns ") {
        format!("optional ({})", t)
    } else {
        format!("optional {}", t)
    }
}

/// Formats a plain-English list type (`List of T`), wrapping compound types in parentheses.
pub fn format_list_type(inner: &str) -> String {
    let t = inner.trim();
    if t.contains(" or ") || t.contains(" and ") || t.contains(" fails with ") || t.contains(" returns ") {
        format!("List of ({})", t)
    } else {
        format!("List of {}", t)
    }
}

/// Formats a generic type application (`Observable of ITokenResponse`,
/// `ConfigType of (type of jwtConfig)`, `Extract of (Status, "failed" or "synced")`).
pub fn format_generic_type_usage(base: &str, args: &[String]) -> String {
    if args.is_empty() {
        return base.to_string();
    }
    if args.len() == 1 {
        let a = args[0].trim();
        if a.contains(' ') && !(a.starts_with('(') && a.ends_with(')')) && !(a.starts_with('{') && a.ends_with('}')) {
            format!("{} of ({})", base, a)
        } else {
            format!("{} of {}", base, a)
        }
    } else {
        format!("{} of ({})", base, args.join(", "))
    }
}

/// Formats a plain-English `match` arm with explicit `{ ... }` blocks (no `=>`).
pub fn format_match_arm(pattern: &str, guard: Option<&str>, body: &str) -> String {
    let base = if pattern == "else" || pattern == "otherwise" {
        "otherwise".to_string()
    } else {
        format!("when {}", pattern)
    };
    let head = match guard {
        Some(g) if !g.trim().is_empty() => format!("{} where {}", base, g.trim()),
        _ => base,
    };
    let non_empty: Vec<&str> = body
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect();
    if non_empty.is_empty() {
        return format!("    {} {{}}\n", head);
    }
    let mut out = format!("    {} {{\n", head);
    out.push_str(&indent_lines(body, 8));
    out.push_str("    }\n");
    out
}

/// Formats a `choice` declaration as a clean multi-line block so every option sits
/// on its own line and diffs show exact added/removed options clearly.
pub fn format_choice_decl(
    vis: &str,
    name: &str,
    generics: &str,
    variants: &[(String, Vec<(String, String)>)],
) -> String {
    let mut out = format!("{}choice {}{} {{\n", vis, name, generics);
    for (v, fields) in variants {
        if fields.is_empty() {
            out.push_str(&format!("    {}\n", v));
        } else {
            let fs: Vec<String> = fields.iter().map(|(k, ty)| format!("{}: {}", k, ty)).collect();
            out.push_str(&format!("    {}({})\n", v, fs.join(", ")));
        }
    }
    out.push_str("}\n\n");
    out
}

/// Formats an `if` / `else if` / `else` chain using explicit, readable `{ ... }` blocks.
pub fn format_if_branch_chain(branches: &[(Option<String>, String)]) -> String {
    if branches.is_empty() {
        return String::new();
    }
    let mut out = String::new();
    for (idx, (cond_opt, body)) in branches.iter().enumerate() {
        match (idx, cond_opt) {
            (0, Some(c)) => out.push_str(&format!("if {} {{\n", c)),
            (_, Some(c)) => out.push_str(&format!(" otherwise if {} {{\n", c)),
            (_, None) => out.push_str(" otherwise {\n"),
        }
        out.push_str(&indent_lines(body, 4));
        out.push('}');
    }
    out.push('\n');
    out
}

/// Formats a plain-English inline conditional expression: `if cond then a else b`
/// when concise, or multi-line `if cond { ... } else { ... }` when nested/long.
pub fn format_compact_if_expr(cond: &str, then_expr: &str, else_expr: &str) -> String {
    let t = then_expr.trim();
    let e = else_expr.trim();
    if !t.contains('\n') && !e.contains('\n') && !t.starts_with("if ") {
        let single = format!("if {} then {} otherwise {}", cond.trim(), t, e);
        if single.len() <= 116 {
            return single;
        }
    }
    format!(
        "if {} {{\n{}\n}} otherwise {{\n{}\n}}",
        cond.trim(),
        indent_lines(t, 4).trim_end_matches('\n'),
        indent_lines(e, 4).trim_end_matches('\n')
    )
}

/// Formats a full function/method declaration with an explicit `{ ... }` body block.
pub fn format_action_decl(
    signature_no_brace: &str,
    body: &str,
    _is_void: bool,
    indent: usize,
) -> String {
    let header = format!("{} {{", signature_no_brace);
    let mut out = if indent > 0 {
        indent_lines(&header, indent)
    } else {
        format!("{}\n", header)
    };
    out.push_str(&indent_lines(body, indent + 4));
    out.push_str(&format!("{}}}\n", " ".repeat(indent)));
    out
}

/// Returns true when an object/record field value contains non-trivial logic
/// (a call, arithmetic/comparison operator, conditional, lambda, nested literal, or newline)
/// so multi-field objects break onto separate lines for readability.
pub fn is_complex_field_value(val: &str) -> bool {
    if val.contains('\n') {
        return true;
    }
    let bytes = val.as_bytes();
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
            i += 1;
            continue;
        }
        if b == b'"' {
            in_str = true;
            i += 1;
            continue;
        }
        if matches!(b, b'(' | b'{') {
            return true;
        }
        let rest = &val[i..];
        if rest.starts_with(" + ")
            || rest.starts_with(" - ")
            || rest.starts_with(" * ")
            || rest.starts_with(" / ")
            || rest.starts_with(" is ")
            || rest.starts_with(" and ")
            || rest.starts_with(" or ")
            || rest.starts_with("if ")
            || rest.starts_with("with (")
            || rest.starts_with("match ")
        {
            return true;
        }
        i += 1;
    }
    false
}

/// Formats a record literal with explicit `field: value` entries (no shorthand),
/// wrapping multi-field records with complex values or long lines onto separate
/// lines with trailing commas so diffs stay crisp and easy to scan.
pub fn format_record_literal(type_name: &str, raw_fields: &[(Option<String>, String)]) -> String {
    let rendered: Vec<String> = raw_fields
        .iter()
        .map(|(key_opt, val)| match key_opt {
            Some(k) => format!("{}: {}", k, val),
            None => val.clone(),
        })
        .collect();
    if rendered.is_empty() {
        return format!("{} {{}}", type_name);
    }
    let single = format!("{} {{ {} }}", type_name, rendered.join(", "));
    let has_nl = rendered.iter().any(|f| f.contains('\n'));
    let has_complex = raw_fields.len() >= 2
        && raw_fields.iter().any(|(_, v)| is_complex_field_value(v));
    let keep_inline = !has_nl
        && !has_complex
        && ((rendered.len() <= 3 && single.len() <= 104)
            || (rendered.len() == 4 && single.len() <= 108));
    if !keep_inline {
        let mut out = format!("{} {{\n", type_name);
        for field in &rendered {
            out.push_str("    ");
            out.push_str(field);
            out.push_str(",\n");
        }
        out.push('}');
        out
    } else {
        single
    }
}

/// Scans backwards from the closing `)` of a call expression to find its matching `(`.
pub fn find_call_open_paren(s: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    if bytes.last() != Some(&b')') {
        return None;
    }
    let mut depth = 0usize;
    let mut i = bytes.len();
    while i > 0 {
        i -= 1;
        let b = bytes[i];
        if b == b'"' || b == b'\'' || b == b'`' {
            let q = b;
            while i > 0 {
                i -= 1;
                if bytes[i] == q && (i == 0 || bytes[i - 1] != b'\\') {
                    break;
                }
            }
            continue;
        }
        match b {
            b')' => depth += 1,
            b'(' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return if i > 0 { Some(i) } else { None };
                }
            }
            _ => {}
        }
    }
    None
}

/// Classifies a Clarity `with (...) ...` callback argument:
/// - `Some(true)`: self-delimited block callback (`with (...) { ... }`)
/// - `Some(false)`: open-ended expression callback (`with (...) returns ...`)
/// - `None`: not a native `with (...)` callback
pub fn classify_trailing_callback(arg: &str) -> Option<bool> {
    let trimmed = arg.trim();
    if !trimmed.starts_with("with (") {
        return None;
    }
    let lp = "with ".len();
    let rp = find_matching_delim(trimmed, lp, b'(', b')')?;
    let after = trimmed[rp + 1..].trim_start();
    if after.starts_with('{') {
        let lb = trimmed.len() - after.len();
        if find_matching_delim(trimmed, lb, b'{', b'}') == Some(trimmed.len() - 1) {
            return Some(true);
        }
    }
    if after.starts_with("returns ") {
        return Some(false);
    }
    None
}

/// Formats a function or method call using Clarity's reader-first trailing callback syntax
/// (`callee with (...) ...` / `callee(args) with (...) ...`) and multi-line layout when
/// arguments wrap callbacks or exceed single-line readability.
pub fn format_call_with_args(
    callee: &str,
    args: &[String],
    allow_open_trailing: bool,
) -> String {
    let callee_trimmed = callee.trim();
    if args.is_empty() {
        return format!("{}()", callee_trimmed);
    }

    let can_attach_trailing = !callee_trimmed.is_empty()
        && !callee_trimmed.contains('\n')
        && !callee_trimmed.ends_with(')');

    if can_attach_trailing
        && let Some(last) = args.last()
        && let Some(is_block) = classify_trailing_callback(last)
        && (is_block || allow_open_trailing)
    {
        if args.len() == 1 {
            return format!("{} {}", callee_trimmed, last.trim());
        }
        let prefix = &args[..args.len() - 1];
        let prefix_simple = prefix
            .iter()
            .all(|a| !a.contains('\n') && classify_trailing_callback(a).is_none());
        if prefix_simple {
            let head = format!("{}({})", callee_trimmed, prefix.join(", "));
            if head.len() <= 100 {
                return format!("{} {}", head, last.trim());
            }
        }
    }

    if args.len() == 1 {
        let only = args[0].trim();
        let is_direct_callback = only.starts_with("with (") || only.starts_with("async with (");
        let is_multiline_wrapped_callback = only.contains('\n')
            && !is_direct_callback
            && !only.starts_with('{')
            && !only.starts_with('[')
            && only.contains("with (");
        if is_multiline_wrapped_callback {
            return format!("{}(\n{},\n)", callee_trimmed, only);
        }
        return format!("{}({})", callee_trimmed, only);
    }

    // Keep 2-arg callback-first calls with a short scalar tail (`setTimeout(with () { ... }, ms)`) compact.
    if args.len() == 2
        && (args[0].contains("with (") || args[0].contains("=>"))
        && !args[1].contains('\n')
        && args[1].len() <= 30
        && !args[1].contains("with (")
    {
        return format!("{}({}, {})", callee_trimmed, args[0], args[1]);
    }

    let has_nl = args.iter().any(|a| a.contains('\n'));
    let has_callback_step = args
        .iter()
        .any(|a| a.contains(" with (") || a.starts_with("with (") || a.contains("async with ("));
    let single = format!("{}({})", callee_trimmed, args.join(", "));
    if !has_nl && !has_callback_step && single.len() <= 108 {
        return single;
    }
    format!("{}(\n{},\n)", callee_trimmed, args.join(",\n"))
}

/// Formats an action/function signature (WITHOUT trailing ` {`), wrapping parameters onto
/// separate lines with trailing commas when the single-line signature exceeds 100 chars and has 4+ params.
pub fn format_action_signature(
    prefix: &str,
    name: &str,
    generics: &str,
    params: &[(String, String)],
    suffix: &str,
) -> String {
    let params_inline: Vec<String> = params
        .iter()
        .map(|(k, ty)| format!("{}: {}", k, ty))
        .collect();
    let single = format!(
        "{}{}{}({}){}",
        prefix,
        name,
        generics,
        params_inline.join(", "),
        suffix
    );
    if params.len() >= 2 && single.len() > 100 {
        let mut out = format!("{}{}{}(\n", prefix, name, generics);
        for p in &params_inline {
            out.push_str("    ");
            out.push_str(p);
            out.push_str(",\n");
        }
        out.push_str(&format!("){}", suffix));
        out
    } else {
        single
    }
}

/// Formats an action/function signature header with trailing ` {`.
pub fn format_action_header(
    prefix: &str,
    name: &str,
    generics: &str,
    params: &[(String, String)],
    suffix: &str,
) -> String {
    format!(
        "{} {{",
        format_action_signature(prefix, name, generics, params, suffix)
    )
}

fn scan_jsx_tag(
    expr: &str,
    start: usize,
    ident_map: &HashMap<String, String>,
    convert_unknown_idents: bool,
    preserve_member_case: bool,
) -> Option<(String, usize)> {
    let bytes = expr.as_bytes();
    if bytes.get(start) != Some(&b'<') {
        return None;
    }
    let next_b = *bytes.get(start + 1)?;
    let is_closing = next_b == b'/';
    let is_fragment_open = next_b == b'>';
    if !is_closing && !is_fragment_open && !next_b.is_ascii_alphabetic() {
        return None;
    }

    // Disambiguate from `<` comparison: after an identifier/number/`)`/`]`, `<` is comparison/generic,
    // except after keywords like `return`, `yield`, `await`, `else`, `case`, `default`.
    let before = expr[..start].trim_end();
    if let Some(prev_ch) = before.chars().next_back() {
        if prev_ch == ')' || prev_ch == ']' || prev_ch.is_ascii_digit() {
            return None;
        }
        if prev_ch.is_ascii_alphanumeric() || prev_ch == '_' {
            let last_word = before
                .rsplit(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                .next()
                .unwrap_or("");
            if !matches!(
                last_word,
                "return" | "yield" | "await" | "else" | "case" | "default" | "throw"
            ) {
                return None;
            }
        }
    }

    if is_fragment_open {
        return Some(("<>".to_string(), start + 2));
    }

    if is_closing {
        // `</>` or `</Tag.Name>`
        let mut i = start + 2;
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        while i < bytes.len()
            && (bytes[i].is_ascii_alphanumeric() || matches!(bytes[i], b'_' | b'-' | b'.' | b':'))
        {
            i += 1;
        }
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if bytes.get(i) == Some(&b'>') {
            return Some((expr[start..=i].to_string(), i + 1));
        }
        return None;
    }

    // Opening or self-closing JSX tag `<Tag attr="v" expr={...} />`
    let mut i = start + 1;
    while i < bytes.len()
        && (bytes[i].is_ascii_alphanumeric() || matches!(bytes[i], b'_' | b'-' | b'.' | b':'))
    {
        i += 1;
    }
    // After tag name must be whitespace, `>`, or `/`
    if !matches!(bytes.get(i), Some(b'>' | b'/' | b' ' | b'\t' | b'\n' | b'\r')) {
        return None;
    }

    let mut out = String::from(&expr[start..i]);
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' || b == b'\'' {
            let q = b;
            let qstart = i;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                    continue;
                }
                if bytes[i] == q {
                    i += 1;
                    break;
                }
                i += 1;
            }
            out.push_str(&expr[qstart..i]);
            continue;
        }
        if b == b'{' {
            let close = find_matching_delim(expr, i, b'{', b'}')?;
            let inner = &expr[i + 1..close];
            let rewritten = rewrite_common_expr_with_opts_ex(
                inner,
                ident_map,
                convert_unknown_idents,
                false,
                preserve_member_case,
            );
            out.push('{');
            out.push_str(&rewritten);
            out.push('}');
            i = close + 1;
            continue;
        }
        if b == b'>' {
            out.push('>');
            return Some((out, i + 1));
        }
        if b == b'/' && bytes.get(i + 1) == Some(&b'>') {
            out.push_str("/>");
            return Some((out, i + 2));
        }
        let ch = expr[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    None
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
    preserve_member_case: bool,
) -> String {
    let bytes = body.as_bytes();
    let mut out = String::with_capacity(body.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'$' && i + 1 < bytes.len() && bytes[i + 1] == b'{' {
            if let Some(close) = find_matching_delim(body, i + 1, b'{', b'}') {
                let inner = &body[i + 2..close];
                let rewritten = rewrite_common_expr_with_opts_ex(
                    inner,
                    ident_map,
                    convert_unknown_idents,
                    false,
                    preserve_member_case,
                );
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

/// Formats migrated Clarity code with consistent 4-space delimiter-aware indentation,
/// clean spacing, no stray trailing semicolons, and normalized blank lines.
pub fn format_clarity_code(code: &str) -> String {
    let mut out = String::with_capacity(code.len());
    // Stack of `(open_delim, base_indent_of_opening_line)` so multiple delimiters opened on
    // one line (e.g. `setTimeout(with () {`) indent the body by a single 4-space level and
    // align `}, ms)` cleanly with `setTimeout(...)`.
    let mut stack: Vec<(u8, usize)> = Vec::new();
    let mut prev_blank = true;
    let mut prev_emitted = String::new();

    let raw_lines: Vec<&str> = code.lines().collect();
    let mut line_idx = 0usize;
    while line_idx < raw_lines.len() {
        let raw_line = raw_lines[line_idx];
        line_idx += 1;
        let trimmed = raw_line.trim();
        if trimmed.is_empty() {
            if !prev_blank {
                out.push('\n');
                prev_blank = true;
            }
            prev_emitted.clear();
            continue;
        }
        prev_blank = false;

        let cur_indent = stack.last().map(|&(_, base)| base + 1).unwrap_or(0);

        // Full-line comments align to the current block indent and never mutate the delimiter stack.
        if trimmed.starts_with("//") {
            let comment = normalize_comment_line(trimmed);
            out.push_str(&"    ".repeat(cur_indent));
            out.push_str(&comment);
            out.push('\n');
            continue;
        }

        // Collapse empty `otherwise {\n}` / `else => {\n}` / `when anything else {\n}` blocks onto a single readable line
        if trimmed == "otherwise {" || trimmed == "else => {" || trimmed == "when anything else {" {
            let mut look = line_idx;
            while look < raw_lines.len() && raw_lines[look].trim().is_empty() {
                look += 1;
            }
            if look < raw_lines.len() && raw_lines[look].trim() == "}" {
                out.push_str(&"    ".repeat(cur_indent));
                if trimmed.starts_with("otherwise") {
                    out.push_str("otherwise {}\n");
                } else if trimmed.starts_with("else") {
                    out.push_str("else => {}\n");
                } else {
                    out.push_str("when anything else {}\n");
                }
                line_idx = look + 1;
                continue;
            }
        }

        let cleaned = clean_clarity_line(trimmed);
        let bytes = cleaned.as_bytes();

        // Determine how many leading closing delimiters start this line (`}`, `)`, `]`, `}),`, `} else {`, etc.)
        let mut lead_idx = 0usize;
        let mut line_indent = cur_indent;
        while lead_idx < bytes.len() {
            let b = bytes[lead_idx];
            if matches!(b, b'}' | b')' | b']') {
                if let Some(popped) = pop_matching_delim(&mut stack, b) {
                    line_indent = popped;
                } else {
                    line_indent = line_indent.saturating_sub(1);
                }
                lead_idx += 1;
            } else {
                break;
            }
        }

        // Indent leading-dot method chains (`.enum(...)`, `.describe(...)`, `?.map(...)`)
        // and `from ...` continuations after `get ...` expressions one level deeper.
        let is_dot_chain = (cleaned.starts_with('.') && !cleaned.starts_with("..."))
            || cleaned.starts_with("?.");
        let is_get_from_cont = cleaned.starts_with("from ")
            && (prev_emitted.contains("= get ")
                || prev_emitted.contains("return get ")
                || prev_emitted.contains("to get ")
                || prev_emitted.starts_with("get "));
        if (is_dot_chain || is_get_from_cont) && lead_idx == 0 {
            line_indent = cur_indent + 1;
        }

        // Emit this line with exact 4-space indentation
        out.push_str(&"    ".repeat(line_indent));
        out.push_str(&cleaned);
        out.push('\n');
        prev_emitted = cleaned.clone();

        // Scan the remainder of the line (outside strings and `//` comments) to update the delimiter stack
        let mut i = lead_idx;
        let mut in_string = false;
        while i < bytes.len() {
            let b = bytes[i];
            if in_string {
                if b == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                    continue;
                }
                if b == b'"' {
                    in_string = false;
                }
                i += 1;
                continue;
            }
            if b == b'"' {
                in_string = true;
                i += 1;
                continue;
            }
            if b == b'/' && bytes.get(i + 1) == Some(&b'/') {
                break;
            }
            match b {
                b'{' | b'(' | b'[' => {
                    stack.push((b, line_indent));
                }
                b'}' | b')' | b']' => {
                    pop_matching_delim(&mut stack, b);
                }
                _ => {}
            }
            i += 1;
        }
    }

    // Trim excess trailing blank lines while keeping a single trailing newline
    while out.ends_with("\n\n") {
        out.pop();
    }
    if !out.is_empty() && !out.ends_with('\n') {
        out.push('\n');
    }
    out
}

fn pop_matching_delim(stack: &mut Vec<(u8, usize)>, close: u8) -> Option<usize> {
    let expected = match close {
        b'}' => b'{',
        b')' => b'(',
        b']' => b'[',
        _ => return None,
    };
    if let Some(pos) = stack.iter().rposition(|&(open, _)| open == expected) {
        let (_, base) = stack[pos];
        stack.truncate(pos);
        Some(base)
    } else {
        None
    }
}

fn normalize_comment_line(line: &str) -> String {
    // Collapse accidental `//  foo` produced by joining already-indented continuation lines,
    // while preserving intentional 4-space indented comment blocks (`//     code`).
    if let Some(rest) = line.strip_prefix("//  ")
        && !rest.starts_with(' ')
    {
        return format!("// {}", rest);
    }
    line.to_string()
}

/// Cleans a single non-comment Clarity line: strips trailing `;` outside strings/comments
/// and collapses accidental multiple spaces outside strings/comments.
fn clean_clarity_line(line: &str) -> String {
    let bytes = line.as_bytes();
    let mut out = String::with_capacity(line.len());
    let mut i = 0usize;
    let mut in_string = false;

    while i < bytes.len() {
        let b = bytes[i];
        if in_string {
            if b == b'\\' && i + 1 < bytes.len() {
                let ch1 = line[i..].chars().next().unwrap();
                out.push(ch1);
                i += ch1.len_utf8();
                let ch2 = line[i..].chars().next().unwrap();
                out.push(ch2);
                i += ch2.len_utf8();
                continue;
            }
            if b == b'"' {
                in_string = false;
            }
            let ch = line[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
            continue;
        }
        if b == b'"' {
            in_string = true;
            out.push('"');
            i += 1;
            continue;
        }
        if b == b'/' && bytes.get(i + 1) == Some(&b'/') {
            // Strip any stray semicolon immediately before a trailing comment (`foo; // note`)
            let trimmed_code = out.trim_end();
            if let Some(without_semi) = trimmed_code.strip_suffix(';') {
                let mut rebuilt = without_semi.trim_end().to_string();
                if !rebuilt.is_empty() {
                    rebuilt.push(' ');
                }
                out = rebuilt;
            }
            out.push_str(&line[i..]);
            return out;
        }
        if b == b' ' {
            if !out.ends_with(' ') {
                out.push(' ');
            }
            i += 1;
            continue;
        }
        let ch = line[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }

    let trimmed = out.trim_end();
    let without_semi = if let Some(s) = trimmed.strip_suffix(';') {
        s.trim_end()
    } else {
        trimmed
    };
    strip_inline_trailing_commas(without_semi)
}
