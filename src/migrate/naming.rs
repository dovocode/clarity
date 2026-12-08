//! Identifier and literal conversion helpers for translating TypeScript, Go,
//! and Rust names into valid, idiomatic plain-English Clarity names.

/// Tier-1 hard keywords in Clarity (`src/lexer.rs`) that can never appear as
/// standalone words inside a spaced identifier.
const HARD_KEYWORDS: &[&str] = &[
    "public", "record", "choice", "class", "async", "mutable", "set", "if", "else", "check",
    "when", "while", "break", "continue", "return", "succeed", "fail", "emit", "wait", "ignore",
    "is", "and", "or", "contains", "then", "do", "ask", "tell", "true", "false", "none",
];

/// Tier-2 contextual keywords that act as phrase boundaries or statement/type
/// keywords in Clarity's parser and can cause ambiguity inside spaced names.
const CONTEXTUAL_STOP_WORDS: &[&str] = &[
    "from",
    "to",
    "in",
    "with",
    "where",
    "returning",
    "emitting",
    "as",
    "of",
    "for",
    "by",
    "at",
    "on",
    "into",
    "not",
    "new",
    "type",
    "stream",
    "each",
    "through",
    "add",
    "subtract",
    "increase",
    "decrease",
    "append",
    "remove",
    "anything",
    "some",
    "ok",
    "error",
    "default",
    "via",
    "use",
    "using",
    "marked",
    "handling",
    "needs",
    "borrowed",
    "method",
];

/// Words that terminate multi-word spaced names in Clarity's parser anywhere they appear.
const MULTI_WORD_STOP_WORDS: &[&str] = &[
    "to",
    "through",
    "by",
    "where",
    "returning",
    "emitting",
    "fails",
    "otherwise",
];

/// Contextual keywords that trigger a statement or prefix expression when they
/// appear as the FIRST word of a multi-word spaced identifier.
const MULTI_WORD_LEADING_STOP_WORDS: &[&str] = &[
    "not",
    "new",
    "with",
    "as",
    "add",
    "subtract",
    "increase",
    "decrease",
    "append",
    "remove",
];

fn requires_underscore_in_multi_word(words: &[String]) -> bool {
    if words
        .iter()
        .any(|w| HARD_KEYWORDS.contains(&w.as_str()) || MULTI_WORD_STOP_WORDS.contains(&w.as_str()))
    {
        return true;
    }
    if let Some(first) = words.first() {
        if MULTI_WORD_LEADING_STOP_WORDS.contains(&first.as_str()) {
            return true;
        }
        if first == "for"
            && words
                .get(1)
                .is_some_and(|second| second == "each" || second == "target")
        {
            return true;
        }
    }
    if let Some(last) = words.last()
        && matches!(last.as_str(), "with" | "as")
    {
        return true;
    }
    words
        .windows(2)
        .any(|pair| pair[0] == "for" && pair[1] == "any")
}

pub fn is_hard_keyword(word: &str) -> bool {
    HARD_KEYWORDS.contains(&word)
}

pub fn is_reserved_word(word: &str) -> bool {
    HARD_KEYWORDS.contains(&word) || CONTEXTUAL_STOP_WORDS.contains(&word)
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

/// Converts a host value, parameter, field, or function name into a valid
/// Clarity lowercase spaced name (or underscore-joined when any word collides
/// with a Clarity keyword).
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
        if is_reserved_word(w) {
            return format!("{}_val", w);
        }
        if w.chars().next().is_some_and(|c| c.is_ascii_digit()) {
            return format!("v_{}", w);
        }
        return w.clone();
    }

    let needs_underscore = requires_underscore_in_multi_word(&words);
    let mut joined = if needs_underscore {
        words.join("_")
    } else {
        words.join(" ")
    };
    if joined.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        joined = format!("v_{}", joined);
    }
    joined
}

/// Converts a host type name (`LineItem`, `OrderError`, `user_profile`) into a
/// Clarity Title-Case spaced name (`Line Item`, `Order Error`, `User Profile`).
pub fn to_clarity_type_name(raw: &str) -> String {
    let words = split_identifier_words(raw);
    if words.is_empty() {
        return "Item".to_string();
    }
    let titled: Vec<String> = words.iter().map(|w| capitalize_word(w)).collect();
    if titled.len() == 1 {
        let w = &titled[0];
        if is_reserved_word(&w.to_ascii_lowercase()) {
            return format!("{}Type", w);
        }
        return w.clone();
    }
    // Title-cased words never collide with lowercase Clarity keywords.
    titled.join(" ")
}

/// Converts a host enum/union variant name into a Clarity variant name.
/// Preserves `none` verbatim since Clarity explicitly allows `none` as a
/// variant name.
pub fn to_clarity_variant_name(raw: &str) -> String {
    let words = split_identifier_words(raw);
    if words.is_empty() {
        return "variant".to_string();
    }
    if words.len() == 1 && words[0] == "none" {
        return "none".to_string();
    }
    to_clarity_value_name(raw)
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
