use std::collections::HashMap;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

#[derive(Debug, Clone)]
pub struct GoParamInfo {
    pub go_type: String,
    pub needs_int_cast: bool,
    pub is_handler_func: Option<Vec<String>>,
}

#[derive(Debug, Clone)]
pub struct GoReturnInfo {
    /// Non-error return Go types (0 for void, 1 for single value).
    pub value_types: Vec<String>,
    pub returns_error: bool,
}

#[derive(Debug, Clone)]
pub struct GoCallableSig {
    pub params: Vec<GoParamInfo>,
    pub ret: GoReturnInfo,
}

#[derive(Debug, Default)]
pub struct GoInspector {
    cache: HashMap<(String, String), Option<GoCallableSig>>,
    /// Map of module@version pairs needed for third-party inspection workspace.
    modules: Vec<(String, String)>,
    /// Go module name for local `.go` files staged into the inspection workspace.
    local_module: Option<String>,
    /// Local `.go` files `(staged_rel_path, content)` to stage for `go doc` inspection.
    local_files: Vec<(PathBuf, String)>,
    workspace_dir: Option<PathBuf>,
}

impl GoInspector {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn register_module(&mut self, mod_path: String, version: String) {
        if !self.modules.iter().any(|(m, _)| m == &mod_path) {
            self.modules.push((mod_path, version));
            self.workspace_dir = None;
        }
    }

    pub fn register_local_module(&mut self, module_name: String) {
        if self.local_module.as_deref() != Some(module_name.as_str()) {
            self.local_module = Some(module_name);
            self.workspace_dir = None;
        }
    }

    pub fn register_local_file(&mut self, staged_path: PathBuf, content: String) {
        self.local_files.push((staged_path, content));
        self.workspace_dir = None;
    }

    fn ensure_workspace(&mut self) -> Option<PathBuf> {
        if self.modules.is_empty() && self.local_files.is_empty() {
            return None;
        }
        if let Some(dir) = &self.workspace_dir {
            return Some(dir.clone());
        }
        let mod_name = if self.local_files.is_empty() {
            "clarityinspect"
        } else {
            self.local_module.as_deref().unwrap_or("clarityinspect")
        };
        let mut key = String::new();
        if !self.local_files.is_empty() {
            key.push_str(mod_name);
            key.push('|');
        }
        let mut sorted = self.modules.clone();
        sorted.sort();
        for (m, v) in &sorted {
            key.push_str(m);
            key.push('@');
            key.push_str(v);
            key.push(';');
        }
        for (p, content) in &self.local_files {
            key.push_str(&p.to_string_lossy());
            key.push('=');
            key.push_str(content);
            key.push(';');
        }
        let hash = fnv1a_hex(&key);
        let dir = std::env::temp_dir()
            .join("clarity_go_inspect")
            .join(hash);
        let _ = fs::create_dir_all(&dir);

        let mut go_mod = format!("module {}\n\ngo 1.24\n", mod_name);
        if !sorted.is_empty() {
            go_mod.push_str("\nrequire (\n");
            for (m, v) in &sorted {
                go_mod.push_str(&format!("\t{} {}\n", m, v));
            }
            go_mod.push_str(")\n");
        }

        for (rel_path, content) in &self.local_files {
            let full = dir.join(rel_path);
            if let Some(parent) = full.parent() {
                let _ = fs::create_dir_all(parent);
            }
            let _ = fs::write(full, content);
        }

        if !sorted.is_empty() {
            let sum_path = dir.join("go.sum");
            if !sum_path.exists() {
                let _ = fs::write(dir.join("go.mod"), &go_mod);
                let mut tools_go = String::from("package clarityinspecttools\n\nimport (\n");
                for (m, _) in &sorted {
                    tools_go.push_str(&format!("\t_ \"{}\"\n", m));
                }
                tools_go.push_str(")\n");
                // Avoid leading `_` directory name because Go tooling ignores `_`-prefixed dirs.
                let tools_dir = dir.join("clarityinspecttools");
                let _ = fs::create_dir_all(&tools_dir);
                let _ = fs::write(tools_dir.join("tools.go"), &tools_go);
                let _ = Command::new("go")
                    .args(["mod", "tidy"])
                    .current_dir(&dir)
                    .output();
            }
        } else {
            let _ = fs::write(dir.join("go.mod"), &go_mod);
        }
        self.workspace_dir = Some(dir.clone());
        Some(dir)
    }

    /// Inspects a package-level function or type method using `go doc`.
    /// `pkg` is e.g. `"net/http"`, `"github.com/go-chi/chi/v5"`, `"example.com/app/pricing"`,
    /// or `""` for local root `package main`.
    /// `symbol` is e.g. `"NewServeMux"` or `"ServeMux.HandleFunc"` or `"ResponseWriter.WriteHeader"`.
    pub fn lookup_callable(&mut self, pkg: &str, symbol: &str) -> Option<GoCallableSig> {
        let key = (pkg.to_string(), symbol.to_string());
        if let Some(cached) = self.cache.get(&key) {
            return cached.clone();
        }
        let effective_pkg = if pkg.is_empty() {
            self.local_module.as_deref().unwrap_or("clarityinspect")
        } else {
            pkg
        };
        let query = format!("{}.{}", effective_pkg, symbol);
        let mut cmd = Command::new("go");
        cmd.args(["doc", &query]);
        if let Some(ws) = self.ensure_workspace() {
            cmd.current_dir(ws);
        }
        let output = cmd.output().ok()?;
        if !output.status.success() {
            self.cache.insert(key, None);
            return None;
        }
        let stdout = String::from_utf8_lossy(&output.stdout);
        let sig = parse_go_doc_signature(&stdout, pkg, symbol, self);
        self.cache.insert(key, sig.clone());
        sig
    }

    /// Resolves a named function type like `http.HandlerFunc` -> `["http.ResponseWriter", "*http.Request"]`.
    pub fn resolve_func_type_params(&mut self, current_pkg: &str, go_ty: &str) -> Option<Vec<String>> {
        let trimmed = go_ty.trim();
        if let Some(rest) = trimmed.strip_prefix("func(") {
            let close = find_matching_paren(rest)?;
            let inside = &rest[..close];
            let params = split_top_level_commas(inside)
                .into_iter()
                .filter(|s| !s.trim().is_empty())
                .map(|p| qualify_param_type(current_pkg, extract_go_param_type(&p)))
                .collect();
            return Some(params);
        }
        // Check named function type like `http.HandlerFunc` or `HandlerFunc`.
        let (target_pkg, sym) = if let Some((prefix, name)) = trimmed.split_once('.') {
            if prefix == "http" {
                ("net/http", name)
            } else {
                (current_pkg, name)
            }
        } else {
            (current_pkg, trimmed)
        };
        if sym == "HandlerFunc" && target_pkg == "net/http" {
            return Some(vec![
                "net/http::http.ResponseWriter".to_string(),
                "net/http::*http.Request".to_string(),
            ]);
        }
        let query = format!("{}.{}", target_pkg, sym);
        let mut cmd = Command::new("go");
        cmd.args(["doc", &query]);
        if let Some(ws) = self.ensure_workspace() {
            cmd.current_dir(ws);
        }
        let output = cmd.output().ok()?;
        if !output.status.success() {
            return None;
        }
        let stdout = String::from_utf8_lossy(&output.stdout);
        for line in stdout.lines() {
            let l = line.trim();
            if let Some(after) = l.strip_prefix(&format!("type {} func(", sym))
                && let Some(close) = find_matching_paren(after)
            {
                let inside = &after[..close];
                let params = split_top_level_commas(inside)
                    .into_iter()
                    .filter(|s| !s.trim().is_empty())
                    .map(|p| qualify_param_type(target_pkg, extract_go_param_type(&p)))
                    .collect();
                return Some(params);
            }
        }
        None
    }
}

fn parse_go_doc_signature(
    doc: &str,
    pkg: &str,
    symbol: &str,
    inspector: &mut GoInspector,
) -> Option<GoCallableSig> {
    let method_name = symbol.rsplit('.').next().unwrap_or(symbol);
    let mut sig_line: Option<String> = None;
    for line in doc.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("func ") {
            sig_line = Some(trimmed.to_string());
            break;
        }
        // Interface method line inside `go doc net/http.ResponseWriter.WriteHeader`
        if trimmed.starts_with(&format!("{}(", method_name)) {
            sig_line = Some(format!("func {}", trimmed));
            break;
        }
    }
    let line = sig_line?;
    // Strip `func ` and optional receiver `(r *Type) `
    let mut rest = line.strip_prefix("func ")?.trim();
    if rest.starts_with('(') {
        let close = find_matching_paren(&rest[1..])?;
        rest = rest[close + 2..].trim();
    }
    // Strip function name up to first `(`
    let open = rest.find('(')?;
    let after_open = &rest[open + 1..];
    let close = find_matching_paren(after_open)?;
    let params_str = &after_open[..close];
    let ret_str = after_open[close + 1..].trim();

    let raw_params = parse_go_param_list(params_str);
    let mut params = Vec::new();
    for raw_ty in raw_params {
        let qualified = qualify_param_type(pkg, &raw_ty);
        let needs_int_cast = raw_ty.trim() == "int";
        let is_handler_func = if raw_ty.trim().starts_with("func(")
            || raw_ty.trim().ends_with("HandlerFunc")
        {
            inspector.resolve_func_type_params(pkg, &raw_ty)
        } else {
            None
        };
        params.push(GoParamInfo {
            go_type: qualified,
            needs_int_cast,
            is_handler_func,
        });
    }

    let ret = parse_go_return_list(pkg, ret_str);
    Some(GoCallableSig { params, ret })
}

fn parse_go_param_list(params_str: &str) -> Vec<String> {
    if params_str.trim().is_empty() {
        return Vec::new();
    }
    let parts = split_top_level_commas(params_str);
    // In Go, `a, b string` shares the type `string` across both params.
    let mut parsed: Vec<(bool, String)> = Vec::new();
    for part in parts {
        let p = part.trim();
        if p.is_empty() {
            continue;
        }
        let ty = extract_go_param_type(p);
        let is_bare_name = !p.contains(' ')
            && !p.starts_with('*')
            && !p.starts_with('[')
            && !p.starts_with("func(")
            && !p.contains('.')
            && !matches!(
                p,
                "string"
                    | "int"
                    | "int64"
                    | "int32"
                    | "uint"
                    | "uint16"
                    | "float64"
                    | "bool"
                    | "error"
                    | "any"
                    | "byte"
            )
            && p.chars().next().is_some_and(|c| c.is_ascii_lowercase());
        parsed.push((is_bare_name, ty.to_string()));
    }
    // Backfill shared types from right to left.
    let mut last_ty: Option<String> = None;
    for (is_bare, ty) in parsed.iter_mut().rev() {
        if *is_bare {
            if let Some(ref lt) = last_ty {
                *ty = lt.clone();
            }
        } else {
            last_ty = Some(ty.clone());
        }
    }
    parsed.into_iter().map(|(_, t)| t).collect()
}

fn extract_go_param_type(param: &str) -> &str {
    let p = param.trim();
    if p.starts_with("func(") || p.starts_with('*') || p.starts_with('[') {
        return p;
    }
    if let Some((first, rest)) = p.split_once(char::is_whitespace) {
        let rest = rest.trim();
        if !rest.is_empty() && !first.contains('(') {
            return rest;
        }
    }
    p
}

fn parse_go_return_list(pkg: &str, ret_str: &str) -> GoReturnInfo {
    let r = ret_str.trim();
    if r.is_empty() {
        return GoReturnInfo {
            value_types: Vec::new(),
            returns_error: false,
        };
    }
    let items: Vec<String> = if r.starts_with('(') && r.ends_with(')') {
        parse_go_param_list(&r[1..r.len() - 1])
    } else {
        vec![r.to_string()]
    };
    let mut value_types = Vec::new();
    let mut returns_error = false;
    for (idx, item) in items.iter().enumerate() {
        if idx + 1 == items.len() && item.trim() == "error" {
            returns_error = true;
        } else {
            value_types.push(qualify_param_type(pkg, item));
        }
    }
    GoReturnInfo {
        value_types,
        returns_error,
    }
}

/// Qualifies an exported Go type from `pkg` into `"pkg::*short.Type"` so codegen knows which import owns it.
fn qualify_param_type(pkg: &str, raw_ty: &str) -> String {
    let t = raw_ty.trim();
    if matches!(
        t,
        "string" | "int" | "int64" | "float64" | "bool" | "error" | "any" | "[]byte"
    ) || t.starts_with("func(")
    {
        return t.to_string();
    }
    // Already package-qualified like `*http.Request` or `http.ResponseWriter`
    if let Some(dot) = t.find('.') {
        let before = &t[..dot];
        let pkg_alias = before.trim_start_matches(['*', '[', ']']);
        if pkg_alias == "http" {
            return format!("net/http::{}", t);
        }
        return format!("{}::{}", pkg, t);
    }
    // Unqualified exported type in `pkg` (e.g. `*ServeMux`, `ResponseWriter`, `*Request`, `*Mux`)
    let short = go_pkg_short(pkg);
    if let Some(rest) = t.strip_prefix('*') {
        if rest.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
            return format!("{}::*{}.{}", pkg, short, rest);
        }
    } else if t.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
        return format!("{}::{}.{}", pkg, short, t);
    }
    t.to_string()
}

pub fn go_pkg_short(pkg_path: &str) -> &str {
    let mut parts = pkg_path.rsplit('/');
    let last = parts.next().unwrap_or(pkg_path);
    if last.starts_with('v')
        && last.len() > 1
        && last[1..].bytes().all(|b| b.is_ascii_digit())
    {
        parts.next().unwrap_or(last)
    } else {
        last
    }
}

fn find_matching_paren(s: &str) -> Option<usize> {
    let mut depth = 1usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(idx);
                }
            }
            _ => {}
        }
    }
    None
}

fn split_top_level_commas(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                out.push(s[start..idx].trim().to_string());
                start = idx + 1;
            }
            _ => {}
        }
    }
    if start <= s.len() {
        let tail = s[start..].trim();
        if !tail.is_empty() {
            out.push(tail.to_string());
        }
    }
    out
}

fn fnv1a_hex(input: &str) -> String {
    let mut hash: u64 = 0xcbf29ce484222325;
    for b in input.bytes() {
        hash ^= u64::from(b);
        hash = hash.wrapping_mul(0x100000001b3);
    }
    format!("{:016x}", hash)
}
