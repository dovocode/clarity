//! Identifier and literal conversion helpers for translating TypeScript, Go,
//! and Rust names into valid, idiomatic Clarity `camelCase` value names and
//! `PascalCase` type names (no spaces in identifiers).

/// Tier-1 hard keywords in Clarity (`src/lexer.rs`) that can never appear as
/// standalone words inside a spaced identifier.
const HARD_KEYWORDS: &[&str] = &[
    "public", "record", "choice", "class", "async", "mutable", "set", "if", "else", "check",
    "when", "while", "break", "continue", "return", "succeed", "fail", "emit", "wait", "ignore",
    "is", "and", "or", "contains", "then", "do", "ask", "tell", "true", "false", "none",
];

/// Tier-2 contextual keywords that collide with statement/expression starters
/// when used as a standalone value or function identifier.
const VALUE_COLLISION_WORDS: &[&str] = &[
    "var", "fn", "match", "await", "not", "new", "some", "ok", "error", "for", "to", "type",
    "stream", "use", "in", "from", "where", "returning", "returns", "variable", "emitting", "as", "with", "each",
    "through", "add", "subtract", "increase", "decrease", "append", "remove", "using", "marked",
    "handling", "needs", "borrowed",
];

pub fn is_hard_keyword(word: &str) -> bool {
    HARD_KEYWORDS.contains(&word)
}

pub fn is_reserved_word(word: &str) -> bool {
    HARD_KEYWORDS.contains(&word) || VALUE_COLLISION_WORDS.contains(&word)
}

/// Splits a camelCase, PascalCase, snake_case, or kebab-case identifier into
/// lowercase words.
///
/// Examples:
/// - `totalCents` -> `["total", "cents"]`
/// - `LineItem` -> `["line", "item"]`
/// - `HTTPServer` -> `["http", "server"]`
/// - `order_id` -> `["order", "id"]`
pub fn split_identifier_words(raw: &str) -> Vec<String> {
    let trimmed = raw.trim().trim_matches('_');
    if trimmed.is_empty() {
        return Vec::new();
    }

    let chars: Vec<char> = trimmed.chars().collect();
    let mut words = Vec::new();
    let mut current = String::new();

    for i in 0..chars.len() {
        let ch = chars[i];
        if ch == '_' || ch == '-' || ch == '$' || ch.is_whitespace() {
            if !current.is_empty() {
                words.push(current.to_ascii_lowercase());
                current.clear();
            }
            continue;
        }
        if !ch.is_ascii_alphanumeric() {
            continue;
        }

        if ch.is_ascii_uppercase() && !current.is_empty() {
            let prev = chars[i - 1];
            let next_is_lower = chars.get(i + 1).is_some_and(|c| c.is_ascii_lowercase());
            if prev.is_ascii_lowercase()
                || prev.is_ascii_digit()
                || (prev.is_ascii_uppercase() && next_is_lower)
            {
                words.push(current.to_ascii_lowercase());
                current.clear();
            }
        }
        current.push(ch);
    }

    if !current.is_empty() {
        words.push(current.to_ascii_lowercase());
    }

    words
}

/// Converts a host value, parameter, or function name into a valid Clarity
/// `camelCase` identifier (sanitizing single-word keyword collisions cleanly,
/// e.g. `error` -> `err`, `type` -> `typeVal`).
pub fn to_clarity_value_name(raw: &str) -> String {
    let trimmed = raw.trim();
    if trimmed == "_" {
        return "_".to_string();
    }
    if trimmed == "main" {
        return "main".to_string();
    }
    let words = split_identifier_words(trimmed);
    if words.is_empty() {
        return "value".to_string();
    }
    if words.len() == 1 {
        let w = &words[0];
        if w == "error" {
            return "err".to_string();
        }
        if is_reserved_word(w) {
            return format!("{}Val", w);
        }
        if w.chars().next().is_some_and(|c| c.is_ascii_digit()) {
            return format!("v{}", w);
        }
        return w.clone();
    }

    let mut joined = String::with_capacity(trimmed.len());
    joined.push_str(&words[0]);
    for w in &words[1..] {
        joined.push_str(&capitalize_word(w));
    }
    if joined.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        joined = format!("v{}", joined);
    }
    joined
}

/// Returns true for `SCREAMING_SNAKE_CASE` or all-caps constant identifiers
/// (e.g. `MAX_RETRIES`, `INVOICE_STATUS_MAP`, `DEFAULT_VISIBLE_COLUMNS`, `STATUSES`, `DRAFT`, `KEY`).
pub fn is_screaming_constant(raw: &str) -> bool {
    let t = raw.trim();
    t.len() >= 2
        && t.chars().any(|c| c.is_ascii_uppercase())
        && t.chars()
            .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_')
}

/// Converts a TypeScript value/constant name into Clarity, preserving intentional
/// `SCREAMING_SNAKE_CASE` / all-caps constant names verbatim so reviewers can
/// cross-reference them directly with the source code.
pub fn to_clarity_ts_value_name(raw: &str) -> String {
    let trimmed = raw.trim();
    if is_screaming_constant(trimmed) {
        return trimmed.to_string();
    }
    to_clarity_value_name(trimmed)
}

/// Preserves exact TypeScript property / wire field names (`expires_in`, `crm_id`,
/// `DRAFT`, `KEY`, `refreshAt`, `type`) so external API payloads and lookup keys
/// are never silently renamed in reviews.
pub fn to_clarity_ts_member_name(raw: &str) -> String {
    let trimmed = raw.trim();
    if trimmed == "_" {
        return "_".to_string();
    }
    let mut chars = trimmed.chars();
    let valid_ident = chars
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_' || c == '$')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$');
    if valid_ident {
        trimmed.to_string()
    } else {
        to_clarity_member_name(trimmed)
    }
}

/// Converts a host field, property, or member name into clean `camelCase`
/// WITHOUT appending `Val` suffixes, since Clarity accepts member words
/// (`obj.type`, `obj.to`, `obj.error`, `obj.default`, `obj.wait`) directly.
pub fn to_clarity_member_name(raw: &str) -> String {
    let trimmed = raw.trim();
    if trimmed == "_" {
        return "_".to_string();
    }
    let words = split_identifier_words(trimmed);
    if words.is_empty() {
        return "value".to_string();
    }
    let mut joined = String::with_capacity(trimmed.len());
    joined.push_str(&words[0]);
    for w in &words[1..] {
        joined.push_str(&capitalize_word(w));
    }
    if joined.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        joined = format!("v{}", joined);
    }
    joined
}

/// Converts a host type name (`LineItem`, `OrderError`, `user_profile`) into a
/// Clarity `PascalCase` type name (`LineItem`, `OrderError`, `UserProfile`).
/// PascalCase names never collide with lowercase Clarity keywords (`Error`, `Set`, `Type`).
pub fn to_clarity_type_name(raw: &str) -> String {
    let words = split_identifier_words(raw);
    if words.is_empty() {
        return "Item".to_string();
    }
    words.iter().map(|w| capitalize_word(w)).collect()
}

/// Converts a host enum/union variant name into a clean Clarity `camelCase`
/// variant name without ugly `Val` suffixes (`none`, `wait`, `import`, `default`).
pub fn to_clarity_variant_name(raw: &str) -> String {
    let words = split_identifier_words(raw);
    if words.is_empty() {
        return "variant".to_string();
    }
    to_clarity_member_name(raw)
}

/// Converts a host function/method name into a valid Clarity action name.
pub fn to_clarity_action_name(raw: &str) -> String {
    let trimmed = raw.trim();
    if trimmed == "main" {
        return "main".to_string();
    }
    to_clarity_value_name(trimmed)
}

/// Escapes a plain literal string so Clarity does not treat `{` or `}` as
/// string interpolation.
pub fn escape_clarity_literal_text(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len() + 4);
    for ch in raw.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '{' => out.push_str("{{"),
            '}' => out.push_str("}}"),
            other => out.push(other),
        }
    }
    out
}

/// Converts a raw string token (already stripped of outer quotes, with source
/// escapes preserved) so `{` and `}` are escaped for Clarity interpolation.
pub fn escape_braces_in_quoted_body(inner: &str) -> String {
    let mut out = String::with_capacity(inner.len() + 4);
    let mut chars = inner.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            out.push('\\');
            if let Some(next) = chars.next() {
                out.push(next);
            }
        } else if ch == '{' {
            out.push_str("{{");
        } else if ch == '}' {
            out.push_str("}}");
        } else {
            out.push(ch);
        }
    }
    out
}

fn capitalize_word(word: &str) -> String {
    let mut chars = word.chars();
    match chars.next() {
        Some(first) => {
            let mut s = String::with_capacity(word.len());
            s.push(first.to_ascii_uppercase());
            s.extend(chars);
            s
        }
        None => String::new(),
    }
}
