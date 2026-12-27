//! Pure-Rust RFC 8259 JSON parser, serializer, pretty-printer, and typed path accessor
//! backing `clarity:json`.

use std::collections::BTreeMap;

use crate::lsp::json::{JsonValue, parse_json};

pub fn is_valid(raw: &str) -> bool {
    parse_json(raw).is_ok()
}

pub fn format_json(val: &JsonValue) -> String {
    format_compact(val)
}

pub fn format_compact(val: &JsonValue) -> String {
    let mut out = String::new();
    write_json(val, &mut out, None, 0);
    out
}

pub fn format_pretty(val: &JsonValue, indent: usize) -> String {
    let mut out = String::new();
    write_json(val, &mut out, Some(indent.clamp(1, 8)), 0);
    out
}

pub fn normalize_compact(raw: &str) -> Result<String, String> {
    let v = parse_json(raw)?;
    Ok(format_compact(&v))
}

pub fn normalize_pretty(raw: &str, indent: i64) -> Result<String, String> {
    let v = parse_json(raw)?;
    Ok(format_pretty(&v, indent.clamp(1, 8) as usize))
}

pub fn escape_json_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{08}' => out.push_str("\\b"),
            '\u{0C}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn write_json(val: &JsonValue, out: &mut String, indent: Option<usize>, depth: usize) {
    match val {
        JsonValue::Null => out.push_str("null"),
        JsonValue::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        JsonValue::Int(n) => out.push_str(&n.to_string()),
        JsonValue::Float(n) => {
            if n.is_finite() {
                if n.fract() == 0.0 && *n >= i64::MIN as f64 && *n <= i64::MAX as f64 {
                    out.push_str(&format!("{}", *n as i64));
                } else {
                    out.push_str(&format!("{n}"));
                }
            } else {
                out.push_str("null");
            }
        }
        JsonValue::String(s) => out.push_str(&escape_json_str(s)),
        JsonValue::Array(items) => {
            out.push('[');
            if !items.is_empty() {
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    if let Some(ind) = indent {
                        out.push('\n');
                        for _ in 0..((depth + 1) * ind) {
                            out.push(' ');
                        }
                    }
                    write_json(item, out, indent, depth + 1);
                }
                if let Some(ind) = indent {
                    out.push('\n');
                    for _ in 0..(depth * ind) {
                        out.push(' ');
                    }
                }
            }
            out.push(']');
        }
        JsonValue::Object(entries) => {
            out.push('{');
            if !entries.is_empty() {
                for (i, (k, v)) in entries.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    if let Some(ind) = indent {
                        out.push('\n');
                        for _ in 0..((depth + 1) * ind) {
                            out.push(' ');
                        }
                    }
                    out.push_str(&escape_json_str(k));
                    out.push(':');
                    if indent.is_some() {
                        out.push(' ');
                    }
                    write_json(v, out, indent, depth + 1);
                }
                if let Some(ind) = indent {
                    out.push('\n');
                    for _ in 0..(depth * ind) {
                        out.push(' ');
                    }
                }
            }
            out.push('}');
        }
    }
}

/// Navigates dotted paths (`user.name`, `items.0.price`) or RFC 6901 JSON Pointers (`/user/name`).
pub fn lookup_path<'a>(root: &'a JsonValue, path: &str) -> Option<&'a JsonValue> {
    if path.is_empty() || path == "/" {
        return Some(root);
    }
    let mut cur = root;
    let segments: Vec<&str> = if let Some(rest) = path.strip_prefix('/') {
        rest.split('/').collect()
    } else {
        path.split('.').collect()
    };
    for seg in segments {
        match cur {
            JsonValue::Object(entries) => {
                cur = entries.iter().find(|(k, _)| k == seg).map(|(_, v)| v)?;
            }
            JsonValue::Array(items) => {
                let idx = seg.parse::<usize>().ok()?;
                cur = items.get(idx)?;
            }
            _ => return None,
        }
    }
    Some(cur)
}

pub fn get_text(raw: &str, path: &str) -> Result<String, String> {
    let root = parse_json(raw)?;
    match lookup_path(&root, path) {
        Some(JsonValue::String(s)) => Ok(s.clone()),
        Some(other) => Err(format!(
            "JSON path '{path}' is not a string (got {})",
            format_compact(other)
        )),
        None => Err(format!("JSON path '{path}' not found")),
    }
}

pub fn get_int(raw: &str, path: &str) -> Result<i64, String> {
    let root = parse_json(raw)?;
    match lookup_path(&root, path) {
        Some(JsonValue::Int(n)) => Ok(*n),
        Some(JsonValue::Float(n)) if n.is_finite() => Ok(*n as i64),
        Some(other) => Err(format!(
            "JSON path '{path}' is not a number (got {})",
            format_compact(other)
        )),
        None => Err(format!("JSON path '{path}' not found")),
    }
}

pub fn get_float(raw: &str, path: &str) -> Result<f64, String> {
    let root = parse_json(raw)?;
    match lookup_path(&root, path) {
        Some(JsonValue::Int(n)) => Ok(*n as f64),
        Some(JsonValue::Float(n)) if n.is_finite() => Ok(*n),
        Some(other) => Err(format!(
            "JSON path '{path}' is not a number (got {})",
            format_compact(other)
        )),
        None => Err(format!("JSON path '{path}' not found")),
    }
}

pub fn get_bool(raw: &str, path: &str) -> Result<bool, String> {
    let root = parse_json(raw)?;
    match lookup_path(&root, path) {
        Some(JsonValue::Bool(b)) => Ok(*b),
        Some(other) => Err(format!(
            "JSON path '{path}' is not a boolean (got {})",
            format_compact(other)
        )),
        None => Err(format!("JSON path '{path}' not found")),
    }
}

pub fn get_raw(raw: &str, path: &str) -> Result<String, String> {
    let root = parse_json(raw)?;
    let v = lookup_path(&root, path).ok_or_else(|| format!("JSON path '{path}' not found"))?;
    Ok(format_compact(v))
}

pub fn keys(raw: &str) -> Result<Vec<String>, String> {
    let root = parse_json(raw)?;
    match root {
        JsonValue::Object(entries) => Ok(entries.into_iter().map(|(k, _)| k).collect()),
        _ => Err("JSON value is not an object".to_string()),
    }
}

pub fn array_len(raw: &str) -> Result<i64, String> {
    let root = parse_json(raw)?;
    match root {
        JsonValue::Array(items) => Ok(items.len() as i64),
        _ => Err("JSON value is not an array".to_string()),
    }
}

pub fn array_get(raw: &str, index: i64) -> Result<String, String> {
    let root = parse_json(raw)?;
    let idx = usize::try_from(index).map_err(|_| "negative array index".to_string())?;
    match root {
        JsonValue::Array(items) => items
            .get(idx)
            .map(format_compact)
            .ok_or_else(|| format!("JSON array index {idx} out of bounds")),
        _ => Err("JSON value is not an array".to_string()),
    }
}

pub fn object_set(raw: &str, key: &str, value_json: &str) -> Result<String, String> {
    let root = parse_json(raw)?;
    let val = parse_json(value_json)?;
    let JsonValue::Object(mut entries) = root else {
        return Err("JSON root is not an object".to_string());
    };
    if let Some((_, slot)) = entries.iter_mut().find(|(k, _)| k == key) {
        *slot = val;
    } else {
        entries.push((key.to_string(), val));
    }
    Ok(format_compact(&JsonValue::Object(entries)))
}

pub fn merge_objects(left_raw: &str, right_raw: &str) -> Result<String, String> {
    let left = parse_json(left_raw)?;
    let right = parse_json(right_raw)?;
    let (JsonValue::Object(l), JsonValue::Object(r)) = (left, right) else {
        return Err("merge expects two JSON objects".to_string());
    };
    let mut map: BTreeMap<String, JsonValue> = l.into_iter().collect();
    for (k, v) in r {
        map.insert(k, v);
    }
    Ok(format_compact(&JsonValue::Object(
        map.into_iter().collect(),
    )))
}

pub fn from_string_map(map: &BTreeMap<String, String>) -> String {
    let entries = map
        .iter()
        .map(|(k, v)| (k.clone(), JsonValue::String(v.clone())))
        .collect();
    format_compact(&JsonValue::Object(entries))
}
