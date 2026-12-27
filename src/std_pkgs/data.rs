//! Zero-dependency structured data codecs (TOML, YAML, CSV), line diff, fuzzy matching,
//! embedded KV store (`clarity:kv`), and OpenTelemetry/Prometheus telemetry (`clarity:telemetry`).

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::atomic::{AtomicI64, Ordering};
use std::sync::{Mutex, OnceLock};

use crate::lsp::json::{JsonValue, parse_json};
use crate::std_pkgs::async_rt;
use crate::std_pkgs::json::format_json;

// =========================================================================
// TOML
// =========================================================================

pub fn toml_parse_json(input: &str) -> Result<String, String> {
    let mut root = JsonValue::Object(Vec::new());
    let mut current_section: Vec<String> = Vec::new();
    for (line_no, raw_line) in input.lines().enumerate() {
        let line = strip_comment(raw_line, '#').trim();
        if line.is_empty() {
            continue;
        }
        if line.starts_with('[') && line.ends_with(']') {
            let sec = line[1..line.len() - 1].trim();
            if sec.is_empty() {
                return Err(format!("empty TOML table header on line {}", line_no + 1));
            }
            current_section = sec.split('.').map(|s| s.trim().to_string()).collect();
            let _ = ensure_section(&mut root, &current_section);
            continue;
        }
        let Some((k, v)) = line.split_once('=') else {
            return Err(format!("invalid TOML line {}: '{line}'", line_no + 1));
        };
        let key = unquote_key(k.trim());
        let val = parse_toml_value(v.trim())?;
        let target = ensure_section(&mut root, &current_section);
        obj_set(target, key, val);
    }
    Ok(format_json(&root))
}

fn obj_set(entries: &mut Vec<(String, JsonValue)>, key: String, val: JsonValue) {
    if let Some((_, slot)) = entries.iter_mut().find(|(k, _)| *k == key) {
        *slot = val;
    } else {
        entries.push((key, val));
    }
}

fn ensure_section<'a>(
    root: &'a mut JsonValue,
    path: &[String],
) -> &'a mut Vec<(String, JsonValue)> {
    let mut cur = root;
    for seg in path {
        if !matches!(cur, JsonValue::Object(_)) {
            *cur = JsonValue::Object(Vec::new());
        }
        let JsonValue::Object(entries) = cur else {
            unreachable!();
        };
        let pos = if let Some(idx) = entries.iter().position(|(k, _)| k == seg) {
            idx
        } else {
            entries.push((seg.clone(), JsonValue::Object(Vec::new())));
            entries.len() - 1
        };
        cur = &mut entries[pos].1;
    }
    if !matches!(cur, JsonValue::Object(_)) {
        *cur = JsonValue::Object(Vec::new());
    }
    match cur {
        JsonValue::Object(entries) => entries,
        _ => unreachable!(),
    }
}

fn strip_comment(line: &str, marker: char) -> &str {
    let mut in_dq = false;
    let mut in_sq = false;
    let mut escaped = false;
    for (idx, ch) in line.char_indices() {
        if escaped {
            escaped = false;
            continue;
        }
        if ch == '\\' && in_dq {
            escaped = true;
            continue;
        }
        if ch == '"' && !in_sq {
            in_dq = !in_dq;
        } else if ch == '\'' && !in_dq {
            in_sq = !in_sq;
        } else if ch == marker && !in_dq && !in_sq {
            return &line[..idx];
        }
    }
    line
}

fn unquote_key(k: &str) -> String {
    if (k.starts_with('"') && k.ends_with('"')) || (k.starts_with('\'') && k.ends_with('\'')) {
        k[1..k.len() - 1].to_string()
    } else {
        k.to_string()
    }
}

fn parse_toml_value(raw: &str) -> Result<JsonValue, String> {
    if raw == "true" {
        return Ok(JsonValue::Bool(true));
    }
    if raw == "false" {
        return Ok(JsonValue::Bool(false));
    }
    if raw.starts_with('"') && raw.ends_with('"') && raw.len() >= 2 {
        return parse_json(raw).map_err(|e| format!("invalid TOML string: {e}"));
    }
    if raw.starts_with('\'') && raw.ends_with('\'') && raw.len() >= 2 {
        return Ok(JsonValue::String(raw[1..raw.len() - 1].to_string()));
    }
    if raw.starts_with('[') && raw.ends_with(']') {
        let inner = raw[1..raw.len() - 1].trim();
        if inner.is_empty() {
            return Ok(JsonValue::Array(Vec::new()));
        }
        let mut items = Vec::new();
        for part in split_top_level(inner, ',') {
            let p = part.trim();
            if !p.is_empty() {
                items.push(parse_toml_value(p)?);
            }
        }
        return Ok(JsonValue::Array(items));
    }
    if raw.starts_with('{') && raw.ends_with('}') {
        let inner = raw[1..raw.len() - 1].trim();
        let mut obj = Vec::new();
        if !inner.is_empty() {
            for part in split_top_level(inner, ',') {
                if let Some((k, v)) = part.split_once('=') {
                    obj_set(&mut obj, unquote_key(k.trim()), parse_toml_value(v.trim())?);
                }
            }
        }
        return Ok(JsonValue::Object(obj));
    }
    let clean = raw.replace('_', "");
    if let Ok(n) = clean.parse::<i64>() {
        return Ok(JsonValue::Int(n));
    }
    if let Ok(f) = clean.parse::<f64>() {
        return Ok(JsonValue::Float(f));
    }
    Ok(JsonValue::String(raw.to_string()))
}

fn split_top_level(s: &str, delim: char) -> Vec<String> {
    let mut parts = Vec::new();
    let mut cur = String::new();
    let mut depth = 0i32;
    let mut in_dq = false;
    let mut in_sq = false;
    let mut escaped = false;
    for ch in s.chars() {
        if escaped {
            cur.push(ch);
            escaped = false;
            continue;
        }
        if ch == '\\' && in_dq {
            cur.push(ch);
            escaped = true;
            continue;
        }
        if ch == '"' && !in_sq {
            in_dq = !in_dq;
            cur.push(ch);
        } else if ch == '\'' && !in_dq {
            in_sq = !in_sq;
            cur.push(ch);
        } else if !in_dq && !in_sq {
            if matches!(ch, '[' | '{') {
                depth += 1;
                cur.push(ch);
            } else if matches!(ch, ']' | '}') {
                depth -= 1;
                cur.push(ch);
            } else if ch == delim && depth == 0 {
                parts.push(std::mem::take(&mut cur));
            } else {
                cur.push(ch);
            }
        } else {
            cur.push(ch);
        }
    }
    parts.push(cur);
    parts
}

pub fn toml_stringify_json(json_str: &str) -> Result<String, String> {
    let val = parse_json(json_str)?;
    let JsonValue::Object(obj) = val else {
        return Err("TOML root must be a JSON object".to_string());
    };
    let mut out = String::new();
    write_toml_table(&mut out, None, &obj);
    Ok(out)
}

fn write_toml_table(out: &mut String, prefix: Option<&str>, obj: &[(String, JsonValue)]) {
    if let Some(sec) = prefix {
        if !out.is_empty() {
            out.push('\n');
        }
        out.push_str(&format!("[{sec}]\n"));
    }
    for (k, v) in obj {
        if !matches!(v, JsonValue::Object(_)) {
            out.push_str(&format!("{k} = {}\n", toml_scalar(v)));
        }
    }
    for (k, v) in obj {
        if let JsonValue::Object(child) = v {
            let next = match prefix {
                Some(p) => format!("{p}.{k}"),
                None => k.clone(),
            };
            write_toml_table(out, Some(&next), child);
        }
    }
}

fn toml_scalar(v: &JsonValue) -> String {
    match v {
        JsonValue::Null => "\"\"".to_string(),
        JsonValue::Bool(b) => b.to_string(),
        JsonValue::Int(n) => n.to_string(),
        JsonValue::Float(n) => {
            if n.fract() == 0.0 && *n >= i64::MIN as f64 && *n <= i64::MAX as f64 {
                format!("{}", *n as i64)
            } else {
                n.to_string()
            }
        }
        JsonValue::String(_) => format_json(v),
        JsonValue::Array(arr) => {
            let inner: Vec<String> = arr.iter().map(toml_scalar).collect();
            format!("[{}]", inner.join(", "))
        }
        JsonValue::Object(map) => {
            let inner: Vec<String> = map
                .iter()
                .map(|(k, mv)| format!("{k} = {}", toml_scalar(mv)))
                .collect();
            format!("{{ {} }}", inner.join(", "))
        }
    }
}

// =========================================================================
// YAML (clean subset: mappings, nested blocks, sequences, scalars)
// =========================================================================

pub fn yaml_parse_json(input: &str) -> Result<String, String> {
    let lines: Vec<(usize, String)> = input
        .lines()
        .filter_map(|raw| {
            let stripped = strip_comment(raw, '#');
            let trimmed = stripped.trim();
            if trimmed.is_empty() || trimmed == "---" || trimmed == "..." {
                None
            } else {
                let indent = stripped.bytes().take_while(|b| *b == b' ').count();
                Some((indent, trimmed.to_string()))
            }
        })
        .collect();
    if lines.is_empty() {
        return Ok("{}".to_string());
    }
    let (val, _) = parse_yaml_block(&lines, 0, lines[0].0);
    Ok(format_json(&val))
}

fn parse_yaml_block(lines: &[(usize, String)], mut idx: usize, base_indent: usize) -> (JsonValue, usize) {
    if idx >= lines.len() {
        return (JsonValue::Null, idx);
    }
    if lines[idx].1.starts_with("- ") || lines[idx].1 == "-" {
        let mut items = Vec::new();
        while idx < lines.len() && lines[idx].0 == base_indent {
            let line = &lines[idx].1;
            if let Some(rest) = line.strip_prefix("- ") {
                let rest = rest.trim();
                if rest.contains(": ") {
                    let mut map = Vec::new();
                    if let Some((k, v)) = rest.split_once(':') {
                        obj_set(&mut map, k.trim().to_string(), parse_yaml_scalar(v.trim()));
                    }
                    idx += 1;
                    while idx < lines.len() && lines[idx].0 > base_indent {
                        if let Some((k, v)) = lines[idx].1.split_once(':') {
                            obj_set(&mut map, k.trim().to_string(), parse_yaml_scalar(v.trim()));
                        }
                        idx += 1;
                    }
                    items.push(JsonValue::Object(map));
                } else {
                    items.push(parse_yaml_scalar(rest));
                    idx += 1;
                }
            } else if line == "-" {
                idx += 1;
                if idx < lines.len() && lines[idx].0 > base_indent {
                    let (child, next_idx) = parse_yaml_block(lines, idx, lines[idx].0);
                    items.push(child);
                    idx = next_idx;
                } else {
                    items.push(JsonValue::Null);
                }
            } else {
                break;
            }
        }
        return (JsonValue::Array(items), idx);
    }

    let mut map = Vec::new();
    while idx < lines.len() && lines[idx].0 == base_indent {
        let line = &lines[idx].1;
        let Some((k, rest)) = line.split_once(':') else {
            idx += 1;
            continue;
        };
        let key = unquote_key(k.trim());
        let val_str = rest.trim();
        idx += 1;
        if val_str.is_empty() {
            if idx < lines.len() && lines[idx].0 > base_indent {
                let (child, next_idx) = parse_yaml_block(lines, idx, lines[idx].0);
                obj_set(&mut map, key, child);
                idx = next_idx;
            } else {
                obj_set(&mut map, key, JsonValue::Null);
            }
        } else {
            obj_set(&mut map, key, parse_yaml_scalar(val_str));
        }
    }
    (JsonValue::Object(map), idx)
}

fn parse_yaml_scalar(s: &str) -> JsonValue {
    if s == "null" || s == "~" {
        return JsonValue::Null;
    }
    if s == "true" {
        return JsonValue::Bool(true);
    }
    if s == "false" {
        return JsonValue::Bool(false);
    }
    if s.starts_with('[') && s.ends_with(']') {
        let inner = s[1..s.len() - 1].trim();
        if inner.is_empty() {
            return JsonValue::Array(Vec::new());
        }
        return JsonValue::Array(
            split_top_level(inner, ',')
                .into_iter()
                .map(|p| parse_yaml_scalar(p.trim()))
                .collect(),
        );
    }
    if (s.starts_with('"') && s.ends_with('"')) || (s.starts_with('\'') && s.ends_with('\'')) {
        return JsonValue::String(s[1..s.len() - 1].to_string());
    }
    if let Ok(n) = s.parse::<i64>() {
        return JsonValue::Int(n);
    }
    if let Ok(f) = s.parse::<f64>() {
        return JsonValue::Float(f);
    }
    JsonValue::String(s.to_string())
}

pub fn yaml_stringify_json(json_str: &str) -> Result<String, String> {
    let val = parse_json(json_str)?;
    let mut out = String::new();
    write_yaml(&val, 0, &mut out);
    Ok(out)
}

fn write_yaml(v: &JsonValue, indent: usize, out: &mut String) {
    let pad = " ".repeat(indent);
    match v {
        JsonValue::Object(map) => {
            for (k, mv) in map {
                match mv {
                    JsonValue::Object(_) | JsonValue::Array(_) => {
                        out.push_str(&format!("{pad}{k}:\n"));
                        write_yaml(mv, indent + 2, out);
                    }
                    _ => {
                        out.push_str(&format!("{pad}{k}: {}\n", yaml_inline(mv)));
                    }
                }
            }
        }
        JsonValue::Array(arr) => {
            for item in arr {
                match item {
                    JsonValue::Object(_) | JsonValue::Array(_) => {
                        out.push_str(&format!("{pad}-\n"));
                        write_yaml(item, indent + 2, out);
                    }
                    _ => {
                        out.push_str(&format!("{pad}- {}\n", yaml_inline(item)));
                    }
                }
            }
        }
        other => {
            out.push_str(&format!("{pad}{}\n", yaml_inline(other)));
        }
    }
}

fn yaml_inline(v: &JsonValue) -> String {
    match v {
        JsonValue::Null => "null".to_string(),
        JsonValue::Bool(b) => b.to_string(),
        JsonValue::Int(n) => n.to_string(),
        JsonValue::Float(n) => {
            if n.fract() == 0.0 && *n >= i64::MIN as f64 && *n <= i64::MAX as f64 {
                format!("{}", *n as i64)
            } else {
                n.to_string()
            }
        }
        JsonValue::String(s) => {
            if s.is_empty()
                || s.contains(':')
                || s.contains('#')
                || s.contains('\n')
                || s.starts_with(' ')
                || s.ends_with(' ')
            {
                format_json(v)
            } else {
                s.clone()
            }
        }
        _ => format_json(v),
    }
}

// =========================================================================
// RFC 4180 CSV
// =========================================================================

pub fn csv_parse_json(input: &str) -> String {
    let mut rows: Vec<JsonValue> = Vec::new();
    let mut row: Vec<JsonValue> = Vec::new();
    let mut field = String::new();
    let mut in_quotes = false;
    let mut chars = input.chars().peekable();
    while let Some(c) = chars.next() {
        if in_quotes {
            if c == '"' {
                if chars.peek() == Some(&'"') {
                    chars.next();
                    field.push('"');
                } else {
                    in_quotes = false;
                }
            } else {
                field.push(c);
            }
        } else {
            match c {
                '"' if field.is_empty() => in_quotes = true,
                ',' => {
                    row.push(JsonValue::String(std::mem::take(&mut field)));
                }
                '\r' => {
                    if chars.peek() == Some(&'\n') {
                        chars.next();
                    }
                    row.push(JsonValue::String(std::mem::take(&mut field)));
                    rows.push(JsonValue::Array(std::mem::take(&mut row)));
                }
                '\n' => {
                    row.push(JsonValue::String(std::mem::take(&mut field)));
                    rows.push(JsonValue::Array(std::mem::take(&mut row)));
                }
                _ => field.push(c),
            }
        }
    }
    if !field.is_empty() || !row.is_empty() {
        row.push(JsonValue::String(field));
        rows.push(JsonValue::Array(row));
    }
    format_json(&JsonValue::Array(rows))
}

pub fn csv_stringify_json(json_str: &str) -> Result<String, String> {
    let val = parse_json(json_str)?;
    let Some(rows) = val.as_array() else {
        return Err("csvStringify expects a JSON array of row arrays".to_string());
    };
    let mut out = String::new();
    for (ri, row) in rows.iter().enumerate() {
        if ri > 0 {
            out.push('\n');
        }
        let Some(cells) = row.as_array() else {
            continue;
        };
        for (ci, cell) in cells.iter().enumerate() {
            if ci > 0 {
                out.push(',');
            }
            let s = match cell {
                JsonValue::String(s) => s.clone(),
                JsonValue::Null => String::new(),
                other => format_json(other),
            };
            if s.contains(',') || s.contains('"') || s.contains('\n') || s.contains('\r') {
                out.push('"');
                out.push_str(&s.replace('"', "\"\""));
                out.push('"');
            } else {
                out.push_str(&s);
            }
        }
    }
    Ok(out)
}

// =========================================================================
// Line diff (LCS) & Fuzzy matcher
// =========================================================================

pub fn diff_lines(a: &str, b: &str) -> String {
    let la: Vec<&str> = a.lines().collect();
    let lb: Vec<&str> = b.lines().collect();
    let m = la.len();
    let n = lb.len();
    let mut dp = vec![vec![0usize; n + 1]; m + 1];
    for i in (0..m).rev() {
        for j in (0..n).rev() {
            dp[i][j] = if la[i] == lb[j] {
                dp[i + 1][j + 1] + 1
            } else {
                dp[i + 1][j].max(dp[i][j + 1])
            };
        }
    }
    let mut out = Vec::new();
    let (mut i, mut j) = (0usize, 0usize);
    while i < m && j < n {
        if la[i] == lb[j] {
            out.push(format!("  {}", la[i]));
            i += 1;
            j += 1;
        } else if dp[i + 1][j] >= dp[i][j + 1] {
            out.push(format!("- {}", la[i]));
            i += 1;
        } else {
            out.push(format!("+ {}", lb[j]));
            j += 1;
        }
    }
    while i < m {
        out.push(format!("- {}", la[i]));
        i += 1;
    }
    while j < n {
        out.push(format!("+ {}", lb[j]));
        j += 1;
    }
    out.join("\n")
}

pub fn fuzzy_score(query: &str, candidate: &str) -> i64 {
    if query.is_empty() {
        return 1;
    }
    let q: Vec<char> = query.to_ascii_lowercase().chars().collect();
    let c: Vec<char> = candidate.to_ascii_lowercase().chars().collect();
    let orig: Vec<char> = candidate.chars().collect();
    let mut qi = 0usize;
    let mut score = 0i64;
    let mut consecutive = 0i64;
    for ci in 0..c.len() {
        if qi < q.len() && c[ci] == q[qi] {
            score += 10 + consecutive * 6;
            if ci == 0 {
                score += 15;
            } else if matches!(orig[ci - 1], '_' | '-' | '/' | ' ' | '.')
                || (orig[ci].is_uppercase() && orig[ci - 1].is_lowercase())
            {
                score += 12;
            }
            consecutive += 1;
            qi += 1;
        } else {
            consecutive = 0;
        }
    }
    if qi == q.len() {
        score - (c.len().saturating_sub(q.len()) as i64)
    } else {
        -1
    }
}

pub fn fuzzy_filter(query: &str, candidates: &[String]) -> Vec<String> {
    let mut scored: Vec<(i64, usize, String)> = candidates
        .iter()
        .enumerate()
        .filter_map(|(idx, cand)| {
            let s = fuzzy_score(query, cand);
            if s >= 0 {
                Some((s, idx, cand.clone()))
            } else {
                None
            }
        })
        .collect();
    scored.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    scored.into_iter().map(|(_, _, c)| c).collect()
}

// =========================================================================
// Embedded KV store (`clarity:kv`)
// =========================================================================

static NEXT_KV_ID: AtomicI64 = AtomicI64::new(1);
static KV_STORES: OnceLock<Mutex<BTreeMap<i64, KvStore>>> = OnceLock::new();

fn kv_stores() -> &'static Mutex<BTreeMap<i64, KvStore>> {
    KV_STORES.get_or_init(|| Mutex::new(BTreeMap::new()))
}

#[derive(Debug, Clone)]
struct KvEntry {
    value: String,
    expires_at_ms: Option<i64>,
}

#[derive(Debug, Default)]
struct KvStore {
    entries: BTreeMap<String, KvEntry>,
    file_path: Option<PathBuf>,
}

impl KvStore {
    fn purge_expired(&mut self, now: i64) {
        self.entries
            .retain(|_, e| e.expires_at_ms.is_none_or(|exp| exp > now));
    }

    fn persist(&self) -> Result<(), String> {
        let Some(path) = &self.file_path else {
            return Ok(());
        };
        let mut obj = Vec::new();
        for (k, e) in &self.entries {
            let mut em = vec![("v".to_string(), JsonValue::String(e.value.clone()))];
            if let Some(exp) = e.expires_at_ms {
                em.push(("exp".to_string(), JsonValue::Int(exp)));
            }
            obj.push((k.clone(), JsonValue::Object(em)));
        }
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
        {
            std::fs::create_dir_all(parent).map_err(|e| format!("kv mkdir failed: {e}"))?;
        }
        std::fs::write(path, format_json(&JsonValue::Object(obj)))
            .map_err(|e| format!("kv write failed: {e}"))
    }
}

pub fn kv_open_memory() -> i64 {
    let id = NEXT_KV_ID.fetch_add(1, Ordering::SeqCst);
    let mut guard = kv_stores().lock().unwrap_or_else(|e| e.into_inner());
    guard.insert(id, KvStore::default());
    id
}

pub fn kv_open_file(path: &str) -> Result<i64, String> {
    let pb = PathBuf::from(path);
    let mut store = KvStore {
        entries: BTreeMap::new(),
        file_path: Some(pb.clone()),
    };
    if pb.exists() {
        let raw = std::fs::read_to_string(&pb).map_err(|e| format!("kv read failed: {e}"))?;
        if let Ok(JsonValue::Object(map)) = parse_json(&raw) {
            for (k, v) in map {
                let val = v
                    .get("v")
                    .and_then(|x| x.as_str())
                    .unwrap_or("")
                    .to_string();
                let exp = v.get("exp").and_then(|x| x.as_i64());
                store.entries.insert(
                    k,
                    KvEntry {
                        value: val,
                        expires_at_ms: exp,
                    },
                );
            }
        }
    }
    let id = NEXT_KV_ID.fetch_add(1, Ordering::SeqCst);
    let mut guard = kv_stores().lock().unwrap_or_else(|e| e.into_inner());
    guard.insert(id, store);
    Ok(id)
}

pub fn kv_set(handle: i64, key: &str, value: &str, ttl_ms: i64) -> bool {
    let mut guard = kv_stores().lock().unwrap_or_else(|e| e.into_inner());
    let Some(store) = guard.get_mut(&handle) else {
        return false;
    };
    let expires_at_ms = if ttl_ms > 0 {
        Some(async_rt::now_ms() + ttl_ms)
    } else {
        None
    };
    store.entries.insert(
        key.to_string(),
        KvEntry {
            value: value.to_string(),
            expires_at_ms,
        },
    );
    let _ = store.persist();
    true
}

pub fn kv_get(handle: i64, key: &str) -> Option<String> {
    let mut guard = kv_stores().lock().unwrap_or_else(|e| e.into_inner());
    let store = guard.get_mut(&handle)?;
    store.purge_expired(async_rt::now_ms());
    store.entries.get(key).map(|e| e.value.clone())
}

pub fn kv_delete(handle: i64, key: &str) -> bool {
    let mut guard = kv_stores().lock().unwrap_or_else(|e| e.into_inner());
    let Some(store) = guard.get_mut(&handle) else {
        return false;
    };
    let removed = store.entries.remove(key).is_some();
    let _ = store.persist();
    removed
}

pub fn kv_incr(handle: i64, key: &str, delta: i64) -> i64 {
    let mut guard = kv_stores().lock().unwrap_or_else(|e| e.into_inner());
    let Some(store) = guard.get_mut(&handle) else {
        return 0;
    };
    store.purge_expired(async_rt::now_ms());
    let cur = store
        .entries
        .get(key)
        .and_then(|e| e.value.parse::<i64>().ok())
        .unwrap_or(0);
    let next = cur + delta;
    store.entries.insert(
        key.to_string(),
        KvEntry {
            value: next.to_string(),
            expires_at_ms: None,
        },
    );
    let _ = store.persist();
    next
}

pub fn kv_prefix_scan(handle: i64, prefix: &str) -> Vec<String> {
    let mut guard = kv_stores().lock().unwrap_or_else(|e| e.into_inner());
    let Some(store) = guard.get_mut(&handle) else {
        return Vec::new();
    };
    store.purge_expired(async_rt::now_ms());
    store
        .entries
        .keys()
        .filter(|k| k.starts_with(prefix))
        .cloned()
        .collect()
}

pub fn kv_close(handle: i64) -> bool {
    let mut guard = kv_stores().lock().unwrap_or_else(|e| e.into_inner());
    if let Some(store) = guard.remove(&handle) {
        let _ = store.persist();
        true
    } else {
        false
    }
}

// =========================================================================
// Telemetry: OpenTelemetry-style spans + Prometheus metrics (`clarity:telemetry`)
// =========================================================================

static NEXT_SPAN_ID: AtomicI64 = AtomicI64::new(1);
static TELEMETRY: OnceLock<Mutex<TelemetryState>> = OnceLock::new();

fn telemetry() -> &'static Mutex<TelemetryState> {
    TELEMETRY.get_or_init(|| Mutex::new(TelemetryState::default()))
}

#[derive(Debug, Clone)]
struct SpanRecord {
    id: i64,
    parent_id: i64,
    name: String,
    start_ms: i64,
    end_ms: Option<i64>,
    status: String,
    attrs_json: String,
}

#[derive(Debug, Default)]
struct TelemetryState {
    spans: Vec<SpanRecord>,
    counters: BTreeMap<String, f64>,
    gauges: BTreeMap<String, f64>,
    histograms: BTreeMap<String, Vec<f64>>,
}

pub fn span_start(name: &str, parent_id: i64, attrs_json: &str) -> i64 {
    let id = NEXT_SPAN_ID.fetch_add(1, Ordering::SeqCst);
    let mut guard = telemetry().lock().unwrap_or_else(|e| e.into_inner());
    guard.spans.push(SpanRecord {
        id,
        parent_id,
        name: name.to_string(),
        start_ms: async_rt::now_ms(),
        end_ms: None,
        status: "running".to_string(),
        attrs_json: attrs_json.to_string(),
    });
    id
}

pub fn span_end(span_id: i64, status: &str) -> bool {
    let mut guard = telemetry().lock().unwrap_or_else(|e| e.into_inner());
    if let Some(span) = guard.spans.iter_mut().find(|s| s.id == span_id) {
        span.end_ms = Some(async_rt::now_ms());
        span.status = status.to_string();
        true
    } else {
        false
    }
}

pub fn spans_export_json() -> String {
    let guard = telemetry().lock().unwrap_or_else(|e| e.into_inner());
    let arr = guard
        .spans
        .iter()
        .map(|s| {
            let mut obj = vec![
                ("id".to_string(), JsonValue::Int(s.id)),
                ("parentId".to_string(), JsonValue::Int(s.parent_id)),
                ("name".to_string(), JsonValue::String(s.name.clone())),
                ("startMs".to_string(), JsonValue::Int(s.start_ms)),
            ];
            if let Some(end) = s.end_ms {
                obj.push(("endMs".to_string(), JsonValue::Int(end)));
                obj.push(("durationMs".to_string(), JsonValue::Int(end - s.start_ms)));
            }
            obj.push(("status".to_string(), JsonValue::String(s.status.clone())));
            if let Ok(attrs) = parse_json(&s.attrs_json) {
                obj.push(("attributes".to_string(), attrs));
            }
            JsonValue::Object(obj)
        })
        .collect();
    format_json(&JsonValue::Array(arr))
}

pub fn counter_inc(name: &str, delta: f64) -> f64 {
    let mut guard = telemetry().lock().unwrap_or_else(|e| e.into_inner());
    let entry = guard.counters.entry(name.to_string()).or_insert(0.0);
    *entry += delta;
    *entry
}

pub fn gauge_set(name: &str, value: f64) -> f64 {
    let mut guard = telemetry().lock().unwrap_or_else(|e| e.into_inner());
    guard.gauges.insert(name.to_string(), value);
    value
}

pub fn histogram_observe(name: &str, value: f64) -> i64 {
    let mut guard = telemetry().lock().unwrap_or_else(|e| e.into_inner());
    let list = guard.histograms.entry(name.to_string()).or_default();
    list.push(value);
    list.len() as i64
}

pub fn export_prometheus() -> String {
    let guard = telemetry().lock().unwrap_or_else(|e| e.into_inner());
    let mut out = String::new();
    for (name, val) in &guard.counters {
        out.push_str(&format!("# TYPE {name} counter\n{name} {val}\n"));
    }
    for (name, val) in &guard.gauges {
        out.push_str(&format!("# TYPE {name} gauge\n{name} {val}\n"));
    }
    for (name, vals) in &guard.histograms {
        let sum: f64 = vals.iter().sum();
        out.push_str(&format!("# TYPE {name} histogram\n"));
        for bound in [1.0, 5.0, 10.0, 50.0, 100.0, 500.0] {
            let cnt = vals.iter().filter(|&&v| v <= bound).count();
            out.push_str(&format!("{name}_bucket{{le=\"{bound}\"}} {cnt}\n"));
        }
        out.push_str(&format!("{name}_bucket{{le=\"+Inf\"}} {}\n", vals.len()));
        out.push_str(&format!("{name}_sum {sum}\n"));
        out.push_str(&format!("{name}_count {}\n", vals.len()));
    }
    out
}

pub fn telemetry_reset() -> bool {
    let mut guard = telemetry().lock().unwrap_or_else(|e| e.into_inner());
    guard.spans.clear();
    guard.counters.clear();
    guard.gauges.clear();
    guard.histograms.clear();
    true
}

// ============================================================================
// RFC 8949 CBOR (Concise Binary Object Representation)
// ============================================================================

fn cbor_write_head(out: &mut Vec<u8>, major: u8, n: u64) {
    let hi = major << 5;
    if n < 24 {
        out.push(hi | (n as u8));
    } else if n <= 0xff {
        out.push(hi | 24);
        out.push(n as u8);
    } else if n <= 0xffff {
        out.push(hi | 25);
        out.extend_from_slice(&(n as u16).to_be_bytes());
    } else if n <= 0xffff_ffff {
        out.push(hi | 26);
        out.extend_from_slice(&(n as u32).to_be_bytes());
    } else {
        out.push(hi | 27);
        out.extend_from_slice(&n.to_be_bytes());
    }
}

fn cbor_encode_val(v: &JsonValue, out: &mut Vec<u8>) {
    match v {
        JsonValue::Null => out.push(0xf6),
        JsonValue::Bool(false) => out.push(0xf4),
        JsonValue::Bool(true) => out.push(0xf5),
        JsonValue::Int(n) => {
            if *n >= 0 {
                cbor_write_head(out, 0, *n as u64);
            } else {
                cbor_write_head(out, 1, (-1i128 - (*n as i128)) as u64);
            }
        }
        JsonValue::Float(f) => {
            out.push(0xfb);
            out.extend_from_slice(&f.to_be_bytes());
        }
        JsonValue::String(s) => {
            cbor_write_head(out, 3, s.len() as u64);
            out.extend_from_slice(s.as_bytes());
        }
        JsonValue::Array(items) => {
            cbor_write_head(out, 4, items.len() as u64);
            for item in items {
                cbor_encode_val(item, out);
            }
        }
        JsonValue::Object(entries) => {
            cbor_write_head(out, 5, entries.len() as u64);
            for (k, val) in entries {
                cbor_write_head(out, 3, k.len() as u64);
                out.extend_from_slice(k.as_bytes());
                cbor_encode_val(val, out);
            }
        }
    }
}

fn cbor_read_arg(data: &[u8], pos: &mut usize, ai: u8) -> Result<u64, String> {
    match ai {
        0..=23 => Ok(ai as u64),
        24 => {
            if *pos >= data.len() {
                return Err("truncated CBOR u8".to_string());
            }
            let v = data[*pos] as u64;
            *pos += 1;
            Ok(v)
        }
        25 => {
            if *pos + 2 > data.len() {
                return Err("truncated CBOR u16".to_string());
            }
            let v = u16::from_be_bytes([data[*pos], data[*pos + 1]]) as u64;
            *pos += 2;
            Ok(v)
        }
        26 => {
            if *pos + 4 > data.len() {
                return Err("truncated CBOR u32".to_string());
            }
            let v = u32::from_be_bytes([
                data[*pos],
                data[*pos + 1],
                data[*pos + 2],
                data[*pos + 3],
            ]) as u64;
            *pos += 4;
            Ok(v)
        }
        27 => {
            if *pos + 8 > data.len() {
                return Err("truncated CBOR u64".to_string());
            }
            let v = u64::from_be_bytes([
                data[*pos],
                data[*pos + 1],
                data[*pos + 2],
                data[*pos + 3],
                data[*pos + 4],
                data[*pos + 5],
                data[*pos + 6],
                data[*pos + 7],
            ]);
            *pos += 8;
            Ok(v)
        }
        other => Err(format!("unsupported CBOR additional info {other}")),
    }
}

fn cbor_decode_val(data: &[u8], pos: &mut usize) -> Result<JsonValue, String> {
    if *pos >= data.len() {
        return Err("unexpected end of CBOR data".to_string());
    }
    let head = data[*pos];
    *pos += 1;
    let major = head >> 5;
    let ai = head & 0x1f;
    match major {
        0 => Ok(JsonValue::Int(cbor_read_arg(data, pos, ai)? as i64)),
        1 => {
            let n = cbor_read_arg(data, pos, ai)?;
            Ok(JsonValue::Int((-1i128 - n as i128) as i64))
        }
        2 | 3 => {
            let len = cbor_read_arg(data, pos, ai)? as usize;
            if *pos + len > data.len() {
                return Err("truncated CBOR string".to_string());
            }
            let s = if major == 3 {
                String::from_utf8_lossy(&data[*pos..*pos + len]).into_owned()
            } else {
                crate::std_pkgs::base64_encode(&data[*pos..*pos + len])
            };
            *pos += len;
            Ok(JsonValue::String(s))
        }
        4 => {
            let len = cbor_read_arg(data, pos, ai)? as usize;
            let mut arr = Vec::with_capacity(len.min(65536));
            for _ in 0..len {
                arr.push(cbor_decode_val(data, pos)?);
            }
            Ok(JsonValue::Array(arr))
        }
        5 => {
            let len = cbor_read_arg(data, pos, ai)? as usize;
            let mut obj = Vec::with_capacity(len.min(65536));
            for _ in 0..len {
                let k = match cbor_decode_val(data, pos)? {
                    JsonValue::String(s) => s,
                    other => format_json(&other),
                };
                let v = cbor_decode_val(data, pos)?;
                obj.push((k, v));
            }
            Ok(JsonValue::Object(obj))
        }
        6 => {
            let _tag = cbor_read_arg(data, pos, ai)?;
            cbor_decode_val(data, pos)
        }
        7 => match ai {
            20 => Ok(JsonValue::Bool(false)),
            21 => Ok(JsonValue::Bool(true)),
            22 | 23 => Ok(JsonValue::Null),
            26 => {
                if *pos + 4 > data.len() {
                    return Err("truncated CBOR f32".to_string());
                }
                let f = f32::from_be_bytes([
                    data[*pos],
                    data[*pos + 1],
                    data[*pos + 2],
                    data[*pos + 3],
                ]) as f64;
                *pos += 4;
                Ok(JsonValue::Float(f))
            }
            27 => {
                if *pos + 8 > data.len() {
                    return Err("truncated CBOR f64".to_string());
                }
                let f = f64::from_be_bytes([
                    data[*pos],
                    data[*pos + 1],
                    data[*pos + 2],
                    data[*pos + 3],
                    data[*pos + 4],
                    data[*pos + 5],
                    data[*pos + 6],
                    data[*pos + 7],
                ]);
                *pos += 8;
                Ok(JsonValue::Float(f))
            }
            other => Err(format!("unsupported CBOR simple value {other}")),
        },
        _ => unreachable!(),
    }
}

pub fn cbor_encode_json(json_str: &str) -> Result<String, String> {
    let val = parse_json(json_str).map_err(|e| format!("invalid JSON for cborEncode: {e}"))?;
    let mut out = Vec::new();
    cbor_encode_val(&val, &mut out);
    Ok(crate::std_pkgs::base64_encode(&out))
}

pub fn cbor_decode_json(b64: &str) -> Result<String, String> {
    let raw = crate::std_pkgs::base64_decode(b64)?;
    let mut pos = 0usize;
    let val = cbor_decode_val(&raw, &mut pos)?;
    Ok(format_json(&val))
}

// ============================================================================
// MessagePack Binary Serialization Codec
// ============================================================================

fn msgpack_encode_val(v: &JsonValue, out: &mut Vec<u8>) {
    match v {
        JsonValue::Null => out.push(0xc0),
        JsonValue::Bool(false) => out.push(0xc2),
        JsonValue::Bool(true) => out.push(0xc3),
        JsonValue::Int(n) => {
            if *n >= 0 && *n <= 127 {
                out.push(*n as u8);
            } else if *n >= -32 && *n < 0 {
                out.push((*n as i8) as u8);
            } else if *n >= i8::MIN as i64 && *n <= i8::MAX as i64 {
                out.push(0xd0);
                out.push((*n as i8) as u8);
            } else if *n >= i16::MIN as i64 && *n <= i16::MAX as i64 {
                out.push(0xd1);
                out.extend_from_slice(&(*n as i16).to_be_bytes());
            } else if *n >= i32::MIN as i64 && *n <= i32::MAX as i64 {
                out.push(0xd2);
                out.extend_from_slice(&(*n as i32).to_be_bytes());
            } else {
                out.push(0xd3);
                out.extend_from_slice(&n.to_be_bytes());
            }
        }
        JsonValue::Float(f) => {
            out.push(0xcb);
            out.extend_from_slice(&f.to_be_bytes());
        }
        JsonValue::String(s) => {
            let b = s.as_bytes();
            if b.len() < 32 {
                out.push(0xa0 | (b.len() as u8));
            } else if b.len() <= 0xff {
                out.push(0xd9);
                out.push(b.len() as u8);
            } else if b.len() <= 0xffff {
                out.push(0xda);
                out.extend_from_slice(&(b.len() as u16).to_be_bytes());
            } else {
                out.push(0xdb);
                out.extend_from_slice(&(b.len() as u32).to_be_bytes());
            }
            out.extend_from_slice(b);
        }
        JsonValue::Array(items) => {
            if items.len() < 16 {
                out.push(0x90 | (items.len() as u8));
            } else if items.len() <= 0xffff {
                out.push(0xdc);
                out.extend_from_slice(&(items.len() as u16).to_be_bytes());
            } else {
                out.push(0xdd);
                out.extend_from_slice(&(items.len() as u32).to_be_bytes());
            }
            for item in items {
                msgpack_encode_val(item, out);
            }
        }
        JsonValue::Object(entries) => {
            if entries.len() < 16 {
                out.push(0x80 | (entries.len() as u8));
            } else if entries.len() <= 0xffff {
                out.push(0xde);
                out.extend_from_slice(&(entries.len() as u16).to_be_bytes());
            } else {
                out.push(0xdf);
                out.extend_from_slice(&(entries.len() as u32).to_be_bytes());
            }
            for (k, val) in entries {
                msgpack_encode_val(&JsonValue::String(k.clone()), out);
                msgpack_encode_val(val, out);
            }
        }
    }
}

fn msgpack_take<'a>(data: &'a [u8], pos: &mut usize, n: usize) -> Result<&'a [u8], String> {
    if *pos + n > data.len() {
        return Err("truncated MessagePack data".to_string());
    }
    let s = &data[*pos..*pos + n];
    *pos += n;
    Ok(s)
}

fn msgpack_decode_val(data: &[u8], pos: &mut usize) -> Result<JsonValue, String> {
    if *pos >= data.len() {
        return Err("unexpected end of MessagePack stream".to_string());
    }
    let tag = data[*pos];
    *pos += 1;
    let take = msgpack_take;
    match tag {
        0x00..=0x7f => Ok(JsonValue::Int(tag as i64)),
        0xe0..=0xff => Ok(JsonValue::Int((tag as i8) as i64)),
        0xc0 => Ok(JsonValue::Null),
        0xc2 => Ok(JsonValue::Bool(false)),
        0xc3 => Ok(JsonValue::Bool(true)),
        0xca => {
            let b = take(data, pos, 4)?;
            Ok(JsonValue::Float(f32::from_be_bytes([b[0], b[1], b[2], b[3]]) as f64))
        }
        0xcb => {
            let b = take(data, pos, 8)?;
            Ok(JsonValue::Float(f64::from_be_bytes([
                b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
            ])))
        }
        0xcc => Ok(JsonValue::Int(take(data, pos, 1)?[0] as i64)),
        0xcd => {
            let b = take(data, pos, 2)?;
            Ok(JsonValue::Int(u16::from_be_bytes([b[0], b[1]]) as i64))
        }
        0xce => {
            let b = take(data, pos, 4)?;
            Ok(JsonValue::Int(u32::from_be_bytes([b[0], b[1], b[2], b[3]]) as i64))
        }
        0xcf => {
            let b = take(data, pos, 8)?;
            Ok(JsonValue::Int(u64::from_be_bytes([
                b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
            ]) as i64))
        }
        0xd0 => Ok(JsonValue::Int((take(data, pos, 1)?[0] as i8) as i64)),
        0xd1 => {
            let b = take(data, pos, 2)?;
            Ok(JsonValue::Int(i16::from_be_bytes([b[0], b[1]]) as i64))
        }
        0xd2 => {
            let b = take(data, pos, 4)?;
            Ok(JsonValue::Int(i32::from_be_bytes([b[0], b[1], b[2], b[3]]) as i64))
        }
        0xd3 => {
            let b = take(data, pos, 8)?;
            Ok(JsonValue::Int(i64::from_be_bytes([
                b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
            ])))
        }
        0xa0..=0xbf => {
            let len = (tag & 0x1f) as usize;
            let b = take(data, pos, len)?;
            Ok(JsonValue::String(String::from_utf8_lossy(b).into_owned()))
        }
        0xd9 => {
            let len = take(data, pos, 1)?[0] as usize;
            let b = take(data, pos, len)?;
            Ok(JsonValue::String(String::from_utf8_lossy(b).into_owned()))
        }
        0xda => {
            let lb = take(data, pos, 2)?;
            let len = u16::from_be_bytes([lb[0], lb[1]]) as usize;
            let b = take(data, pos, len)?;
            Ok(JsonValue::String(String::from_utf8_lossy(b).into_owned()))
        }
        0xdb => {
            let lb = take(data, pos, 4)?;
            let len = u32::from_be_bytes([lb[0], lb[1], lb[2], lb[3]]) as usize;
            let b = take(data, pos, len)?;
            Ok(JsonValue::String(String::from_utf8_lossy(b).into_owned()))
        }
        0x90..=0x9f | 0xdc | 0xdd => {
            let len = match tag {
                0x90..=0x9f => (tag & 0x0f) as usize,
                0xdc => {
                    let lb = take(data, pos, 2)?;
                    u16::from_be_bytes([lb[0], lb[1]]) as usize
                }
                _ => {
                    let lb = take(data, pos, 4)?;
                    u32::from_be_bytes([lb[0], lb[1], lb[2], lb[3]]) as usize
                }
            };
            let mut arr = Vec::with_capacity(len.min(65536));
            for _ in 0..len {
                arr.push(msgpack_decode_val(data, pos)?);
            }
            Ok(JsonValue::Array(arr))
        }
        0x80..=0x8f | 0xde | 0xdf => {
            let len = match tag {
                0x80..=0x8f => (tag & 0x0f) as usize,
                0xde => {
                    let lb = take(data, pos, 2)?;
                    u16::from_be_bytes([lb[0], lb[1]]) as usize
                }
                _ => {
                    let lb = take(data, pos, 4)?;
                    u32::from_be_bytes([lb[0], lb[1], lb[2], lb[3]]) as usize
                }
            };
            let mut obj = Vec::with_capacity(len.min(65536));
            for _ in 0..len {
                let k = match msgpack_decode_val(data, pos)? {
                    JsonValue::String(s) => s,
                    other => format_json(&other),
                };
                let v = msgpack_decode_val(data, pos)?;
                obj.push((k, v));
            }
            Ok(JsonValue::Object(obj))
        }
        other => Err(format!("unsupported MessagePack tag 0x{other:02x}")),
    }
}

pub fn msgpack_encode_json(json_str: &str) -> Result<String, String> {
    let val = parse_json(json_str).map_err(|e| format!("invalid JSON for msgpackEncode: {e}"))?;
    let mut out = Vec::new();
    msgpack_encode_val(&val, &mut out);
    Ok(crate::std_pkgs::base64_encode(&out))
}

pub fn msgpack_decode_json(b64: &str) -> Result<String, String> {
    let raw = crate::std_pkgs::base64_decode(b64)?;
    let mut pos = 0usize;
    let val = msgpack_decode_val(&raw, &mut pos)?;
    Ok(format_json(&val))
}

// ============================================================================
// Markdown to HTML Renderer & Multi-Language Syntax Highlighter
// ============================================================================

fn html_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            _ => out.push(c),
        }
    }
    out
}

fn render_inline_md(line: &str) -> String {
    let chars: Vec<char> = line.chars().collect();
    let n = chars.len();
    let mut i = 0usize;
    let mut out = String::new();
    while i < n {
        if chars[i] == '`' {
            if let Some(end) = ((i + 1)..n).find(|&j| chars[j] == '`') {
                let inner: String = chars[i + 1..end].iter().collect();
                out.push_str("<code>");
                out.push_str(&html_escape(&inner));
                out.push_str("</code>");
                i = end + 1;
                continue;
            }
        }
        if i + 1 < n && chars[i] == '*' && chars[i + 1] == '*' {
            if let Some(end) = ((i + 2)..n.saturating_sub(1))
                .find(|&j| chars[j] == '*' && chars[j + 1] == '*')
            {
                let inner: String = chars[i + 2..end].iter().collect();
                out.push_str("<strong>");
                out.push_str(&render_inline_md(&inner));
                out.push_str("</strong>");
                i = end + 2;
                continue;
            }
        }
        if chars[i] == '*' {
            if let Some(end) = ((i + 1)..n).find(|&j| chars[j] == '*') {
                let inner: String = chars[i + 1..end].iter().collect();
                out.push_str("<em>");
                out.push_str(&render_inline_md(&inner));
                out.push_str("</em>");
                i = end + 1;
                continue;
            }
        }
        if chars[i] == '[' {
            if let Some(cb) = ((i + 1)..n).find(|&j| chars[j] == ']')
                && cb + 1 < n
                && chars[cb + 1] == '('
                && let Some(cp) = ((cb + 2)..n).find(|&j| chars[j] == ')')
            {
                let label: String = chars[i + 1..cb].iter().collect();
                let href: String = chars[cb + 2..cp].iter().collect();
                out.push_str("<a href=\"");
                out.push_str(&html_escape(&href));
                out.push_str("\">");
                out.push_str(&html_escape(&label));
                out.push_str("</a>");
                i = cp + 1;
                continue;
            }
        }
        match chars[i] {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            c => out.push(c),
        }
        i += 1;
    }
    out
}

pub fn markdown_to_html(input: &str) -> String {
    let mut out = String::new();
    let mut in_code = false;
    let mut code_lang = String::new();
    let mut code_buf = String::new();
    let mut in_ul = false;

    for line in input.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("```") {
            if in_ul {
                out.push_str("</ul>\n");
                in_ul = false;
            }
            if !in_code {
                in_code = true;
                code_lang = rest.trim().to_string();
                code_buf.clear();
            } else {
                in_code = false;
                let cls = if code_lang.is_empty() {
                    String::new()
                } else {
                    format!(" class=\"language-{}\"", html_escape(&code_lang))
                };
                out.push_str(&format!(
                    "<pre><code{cls}>{}</code></pre>\n",
                    html_escape(code_buf.trim_end_matches('\n'))
                ));
            }
            continue;
        }
        if in_code {
            code_buf.push_str(line);
            code_buf.push('\n');
            continue;
        }
        if trimmed.is_empty() {
            if in_ul {
                out.push_str("</ul>\n");
                in_ul = false;
            }
            continue;
        }
        if let Some(item) = trimmed
            .strip_prefix("- ")
            .or_else(|| trimmed.strip_prefix("* "))
        {
            if !in_ul {
                out.push_str("<ul>\n");
                in_ul = true;
            }
            out.push_str(&format!("<li>{}</li>\n", render_inline_md(item)));
            continue;
        }
        if in_ul {
            out.push_str("</ul>\n");
            in_ul = false;
        }
        if trimmed == "---" || trimmed == "***" {
            out.push_str("<hr/>\n");
            continue;
        }
        if let Some(q) = trimmed.strip_prefix("> ") {
            out.push_str(&format!(
                "<blockquote>{}</blockquote>\n",
                render_inline_md(q)
            ));
            continue;
        }
        let hashes = trimmed.bytes().take_while(|&b| b == b'#').count();
        if (1..=6).contains(&hashes) && trimmed.as_bytes().get(hashes) == Some(&b' ') {
            let text = &trimmed[hashes + 1..];
            out.push_str(&format!(
                "<h{hashes}>{}</h{hashes}>\n",
                render_inline_md(text)
            ));
            continue;
        }
        out.push_str(&format!("<p>{}</p>\n", render_inline_md(trimmed)));
    }
    if in_ul {
        out.push_str("</ul>\n");
    }
    out.trim_end().to_string()
}

pub fn highlight_code(lang: &str, code: &str) -> String {
    let kws: &[&str] = match lang.trim().to_ascii_lowercase().as_str() {
        "clarity" => &[
            "from", "use", "public", "pure", "function", "async", "returns", "let", "mutable",
            "set", "if", "else", "while", "for", "each", "in", "match", "when", "return", "record",
            "choice", "linear", "derives", "capability", "provide", "race", "together", "require",
            "ensure", "invariant", "model", "property", "test", "true", "false", "none",
        ],
        "ts" | "typescript" | "js" => &[
            "import", "export", "from", "const", "let", "function", "async", "await", "return",
            "if", "else", "for", "while", "switch", "case", "type", "interface", "class", "true",
            "false", "null",
        ],
        "go" => &[
            "package", "import", "func", "var", "const", "type", "struct", "interface", "return",
            "if", "else", "for", "range", "switch", "case", "go", "chan", "select", "defer",
            "true", "false", "nil",
        ],
        "rust" | "rs" => &[
            "use", "pub", "fn", "let", "mut", "struct", "enum", "impl", "trait", "match", "if",
            "else", "while", "for", "in", "return", "async", "await", "true", "false",
        ],
        "sql" => &[
            "SELECT", "FROM", "WHERE", "INSERT", "INTO", "VALUES", "UPDATE", "SET", "DELETE",
            "CREATE", "TABLE", "JOIN", "INNER", "LEFT", "ON", "GROUP", "BY", "ORDER", "LIMIT",
            "BEGIN", "COMMIT", "ROLLBACK", "AND", "OR", "NOT", "NULL",
        ],
        _ => &["true", "false", "null"],
    };

    let chars: Vec<char> = code.chars().collect();
    let n = chars.len();
    let mut i = 0usize;
    let mut out = String::with_capacity(code.len() * 2);
    while i < n {
        if i + 1 < n && chars[i] == '/' && chars[i + 1] == '/' {
            let start = i;
            while i < n && chars[i] != '\n' {
                i += 1;
            }
            let s: String = chars[start..i].iter().collect();
            out.push_str("<span class=\"hl-cmt\">");
            out.push_str(&html_escape(&s));
            out.push_str("</span>");
            continue;
        }
        if chars[i] == '"' || chars[i] == '\'' {
            let q = chars[i];
            let start = i;
            i += 1;
            while i < n && chars[i] != q {
                if chars[i] == '\\' && i + 1 < n {
                    i += 2;
                } else {
                    i += 1;
                }
            }
            if i < n {
                i += 1;
            }
            let s: String = chars[start..i].iter().collect();
            out.push_str("<span class=\"hl-str\">");
            out.push_str(&html_escape(&s));
            out.push_str("</span>");
            continue;
        }
        if chars[i].is_ascii_digit() {
            let start = i;
            while i < n && (chars[i].is_ascii_alphanumeric() || chars[i] == '.') {
                i += 1;
            }
            let s: String = chars[start..i].iter().collect();
            out.push_str("<span class=\"hl-num\">");
            out.push_str(&html_escape(&s));
            out.push_str("</span>");
            continue;
        }
        if chars[i].is_ascii_alphabetic() || chars[i] == '_' {
            let start = i;
            while i < n && (chars[i].is_ascii_alphanumeric() || chars[i] == '_') {
                i += 1;
            }
            let word: String = chars[start..i].iter().collect();
            let is_kw = kws.iter().any(|k| {
                if lang.eq_ignore_ascii_case("sql") {
                    k.eq_ignore_ascii_case(&word)
                } else {
                    *k == word
                }
            });
            if is_kw {
                out.push_str("<span class=\"hl-kw\">");
                out.push_str(&html_escape(&word));
                out.push_str("</span>");
            } else if word.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
                out.push_str("<span class=\"hl-ty\">");
                out.push_str(&html_escape(&word));
                out.push_str("</span>");
            } else {
                out.push_str(&html_escape(&word));
            }
            continue;
        }
        out.push_str(&html_escape(&chars[i].to_string()));
        i += 1;
    }
    out
}
