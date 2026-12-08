use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

use crate::ast::Module;
use crate::diagnostics::{Diagnostic, FileId, SourceMap, Span};
use crate::lexer;
use crate::parser;

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RustDepSpec {
    pub version: String,
    pub features: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct ProjectConfig {
    pub name: String,
    pub version: String,
    pub entry: PathBuf,
    pub go_module: String,
    pub ts_package_name: String,
    pub rust_crate_name: String,
    pub ts_dependencies: BTreeMap<String, String>,
    pub ts_dev_dependencies: BTreeMap<String, String>,
    pub go_dependencies: BTreeMap<String, String>,
    pub rust_dependencies: BTreeMap<String, RustDepSpec>,
}

impl ProjectConfig {
    pub fn default_for_name(name: &str, entry: PathBuf) -> Self {
        let slug = sanitize_kebab(name);
        let crate_name = sanitize_snake(name);
        Self {
            name: slug.clone(),
            version: "0.1.0".to_string(),
            entry,
            go_module: format!("example.com/{}", slug),
            ts_package_name: slug,
            rust_crate_name: crate_name,
            ts_dependencies: BTreeMap::new(),
            ts_dev_dependencies: BTreeMap::new(),
            go_dependencies: BTreeMap::new(),
            rust_dependencies: BTreeMap::new(),
        }
    }
}

#[derive(Debug, Clone)]
pub struct LoadedModule {
    pub id: usize,
    pub file: FileId,
    pub path: PathBuf,
    pub module: Module,
    /// Maps import path string -> loaded module index.
    pub resolved_imports: HashMap<String, usize>,
}

#[derive(Debug)]
pub struct LoadedProject {
    pub root_dir: PathBuf,
    pub config: ProjectConfig,
    pub sources: SourceMap,
    /// Topologically sorted modules (dependencies first, entry module last).
    pub modules: Vec<LoadedModule>,
    pub entry_module_index: usize,
}

pub fn load_project(input_path: &Path) -> Result<LoadedProject, (SourceMap, Vec<Diagnostic>)> {
    load_project_with_overlays(input_path, &HashMap::new())
}

pub fn load_project_with_overlays(
    input_path: &Path,
    overlays: &HashMap<PathBuf, String>,
) -> Result<LoadedProject, (SourceMap, Vec<Diagnostic>)> {
    let mut sources = SourceMap::new();
    let (root_dir, config) = match resolve_config(input_path) {
        Ok(res) => res,
        Err(diag) => return Err((sources, vec![diag])),
    };

    let entry_path = if config.entry.is_absolute() {
        config.entry.clone()
    } else {
        root_dir.join(&config.entry)
    };
    let entry_canonical = match fs::canonicalize(&entry_path) {
        Ok(p) => p,
        Err(err) => {
            if overlays.contains_key(&entry_path) {
                entry_path.clone()
            } else {
                return Err((
                    sources,
                    vec![Diagnostic::global(
                        "E201",
                        format!("Could not open entry file '{}': {}", entry_path.display(), err),
                    )],
                ));
            }
        }
    };

    let mut parsed_by_path: HashMap<PathBuf, (FileId, Module)> = HashMap::new();
    let mut diagnostics = Vec::new();
    let mut visiting = HashSet::new();
    let mut visited = HashSet::new();
    let mut order = Vec::new();
    let mut edges: HashMap<PathBuf, HashMap<String, PathBuf>> = HashMap::new();

    load_recursive(
        &entry_canonical,
        None,
        overlays,
        &mut sources,
        &mut parsed_by_path,
        &mut visiting,
        &mut visited,
        &mut order,
        &mut edges,
        &mut diagnostics,
    );

    if !diagnostics.is_empty() {
        return Err((sources, diagnostics));
    }

    let mut path_to_idx = HashMap::new();
    for (idx, path) in order.iter().enumerate() {
        path_to_idx.insert(path.clone(), idx);
    }

    let mut modules = Vec::with_capacity(order.len());
    for (idx, path) in order.iter().enumerate() {
        let (file, module) = parsed_by_path.remove(path).expect("parsed module exists");
        let mut resolved_imports = HashMap::new();
        if let Some(import_map) = edges.get(path) {
            for (raw, target_path) in import_map {
                if let Some(&target_idx) = path_to_idx.get(target_path) {
                    resolved_imports.insert(raw.clone(), target_idx);
                }
            }
        }
        modules.push(LoadedModule {
            id: idx,
            file,
            path: path.clone(),
            module,
            resolved_imports,
        });
    }

    let entry_module_index = *path_to_idx.get(&entry_canonical).expect("entry in order");

    Ok(LoadedProject {
        root_dir,
        config,
        sources,
        modules,
        entry_module_index,
    })
}

pub fn load_single_source(
    name: &str,
    source: &str,
) -> Result<LoadedProject, (SourceMap, Vec<Diagnostic>)> {
    let mut sources = SourceMap::new();
    let path = PathBuf::from(format!("{}.clarity", name));
    let file = sources.add_file(path.clone(), source.to_string());
    let tokens = match lexer::lex(file, source) {
        Ok(t) => t,
        Err(diags) => return Err((sources, diags)),
    };
    let module = match parser::parse(file, name, tokens) {
        Ok(m) => m,
        Err(diags) => return Err((sources, diags)),
    };
    let config = ProjectConfig::default_for_name(name, path.clone());
    Ok(LoadedProject {
        root_dir: PathBuf::from("."),
        config,
        sources,
        modules: vec![LoadedModule {
            id: 0,
            file,
            path,
            module,
            resolved_imports: HashMap::new(),
        }],
        entry_module_index: 0,
    })
}

#[allow(clippy::too_many_arguments)]
fn load_recursive(
    path: &PathBuf,
    import_span: Option<Span>,
    overlays: &HashMap<PathBuf, String>,
    sources: &mut SourceMap,
    parsed: &mut HashMap<PathBuf, (FileId, Module)>,
    visiting: &mut HashSet<PathBuf>,
    visited: &mut HashSet<PathBuf>,
    order: &mut Vec<PathBuf>,
    edges: &mut HashMap<PathBuf, HashMap<String, PathBuf>>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    if visited.contains(path) {
        return;
    }
    if !visiting.insert(path.clone()) {
        let diag = if let Some(span) = import_span {
            Diagnostic::error(
                "E203",
                format!("Circular module import involving '{}'", path.display()),
                span,
            )
        } else {
            Diagnostic::global(
                "E203",
                format!("Circular module import involving '{}'", path.display()),
            )
        };
        diagnostics.push(diag);
        return;
    }

    let content = if let Some(overlaid) = overlays.get(path) {
        overlaid.clone()
    } else {
        match fs::read_to_string(path) {
            Ok(s) => s,
            Err(err) => {
                let diag = if let Some(span) = import_span {
                    Diagnostic::error(
                        "E202",
                        format!("Could not read imported module '{}': {}", path.display(), err),
                        span,
                    )
                } else {
                    Diagnostic::global(
                        "E202",
                        format!("Could not read module '{}': {}", path.display(), err),
                    )
                };
                diagnostics.push(diag);
                visiting.remove(path);
                return;
            }
        }
    };

    let file = sources.add_file(path.clone(), content.clone());
    let default_name = path
        .file_stem()
        .and_then(|s| s.to_str())
        .map(sanitize_snake)
        .unwrap_or_else(|| "main".to_string());

    let tokens = match lexer::lex(file, &content) {
        Ok(t) => t,
        Err(mut errs) => {
            diagnostics.append(&mut errs);
            visiting.remove(path);
            return;
        }
    };

    let module = match parser::parse(file, &default_name, tokens) {
        Ok(m) => m,
        Err(mut errs) => {
            diagnostics.append(&mut errs);
            visiting.remove(path);
            return;
        }
    };

    let parent_dir = path.parent().unwrap_or_else(|| Path::new("."));
    let mut local_edges = HashMap::new();
    let import_specs: Vec<(String, Span)> = module
        .imports
        .iter()
        .map(|i| (i.path.clone(), i.span))
        .collect();

    parsed.insert(path.clone(), (file, module));

    for (raw_import, span) in import_specs {
        let mut candidate = parent_dir.join(&raw_import);
        if candidate.extension().is_none() {
            candidate.set_extension("clarity");
        }
        let canonical = match fs::canonicalize(&candidate) {
            Ok(p) => p,
            Err(err) => {
                diagnostics.push(Diagnostic::error(
                    "E202",
                    format!(
                        "Could not resolve import '{}' ({}): {}",
                        raw_import,
                        candidate.display(),
                        err
                    ),
                    span,
                ));
                continue;
            }
        };
        local_edges.insert(raw_import, canonical.clone());
        load_recursive(
            &canonical,
            Some(span),
            overlays,
            sources,
            parsed,
            visiting,
            visited,
            order,
            edges,
            diagnostics,
        );
    }

    edges.insert(path.clone(), local_edges);
    visiting.remove(path);
    visited.insert(path.clone());
    order.push(path.clone());
}

fn resolve_config(input_path: &Path) -> Result<(PathBuf, ProjectConfig), Diagnostic> {
    if input_path.is_dir() {
        let manifest_path = input_path.join("clarity.toml");
        if manifest_path.exists() {
            return parse_manifest(&manifest_path);
        }
        let default_entry = input_path.join("src").join("main.clarity");
        let name = input_path
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("clarity_app");
        let mut cfg = ProjectConfig::default_for_name(name, default_entry);
        load_native_package_files(input_path, &mut cfg);
        return Ok((input_path.to_path_buf(), cfg));
    }

    if input_path
        .file_name()
        .and_then(|s| s.to_str())
        .is_some_and(|n| n == "clarity.toml")
    {
        return parse_manifest(input_path);
    }

    let root_dir = input_path
        .parent()
        .map(Path::to_path_buf)
        .unwrap_or_else(|| PathBuf::from("."));
    let name = input_path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("clarity_app");
    Ok((
        root_dir,
        ProjectConfig::default_for_name(name, input_path.to_path_buf()),
    ))
}

fn parse_manifest(manifest_path: &Path) -> Result<(PathBuf, ProjectConfig), Diagnostic> {
    let raw = fs::read_to_string(manifest_path).map_err(|err| {
        Diagnostic::global(
            "E200",
            format!("Could not read '{}': {}", manifest_path.display(), err),
        )
    })?;
    let root_dir = manifest_path
        .parent()
        .map(Path::to_path_buf)
        .unwrap_or_else(|| PathBuf::from("."));

    let default_name = root_dir
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("clarity_app");
    let mut cfg = ProjectConfig::default_for_name(default_name, PathBuf::from("src/main.clarity"));

    // Load native host package files (`package.json`, `go.mod`, `Cargo.toml`) if present next to `clarity.toml`.
    // Entries in `clarity.toml` override native files if both declare the same package.
    load_native_package_files(&root_dir, &mut cfg);

    let mut section = String::new();
    for (idx, raw_line) in raw.lines().enumerate() {
        let line = strip_toml_comment(raw_line).trim();
        if line.is_empty() {
            continue;
        }
        if line.starts_with('[') && line.ends_with(']') {
            section = line[1..line.len() - 1].trim().to_string();
            continue;
        }
        let Some((k, v)) = line.split_once('=') else {
            return Err(Diagnostic::global(
                "E200",
                format!(
                    "Invalid line {} in '{}': {}",
                    idx + 1,
                    manifest_path.display(),
                    raw_line
                ),
            ));
        };
        let key = unquote_toml_key(k.trim());
        let raw_val = v.trim();

        match section.as_str() {
            "dependencies.typescript" | "dependencies.ts" => {
                let ver = parse_toml_string(raw_val).ok_or_else(|| {
                    Diagnostic::global(
                        "E200",
                        format!(
                            "Expected quoted version string for '{}' on line {} in '{}'",
                            key,
                            idx + 1,
                            manifest_path.display()
                        ),
                    )
                })?;
                cfg.ts_dependencies.insert(key, ver);
            }
            "dev-dependencies.typescript" | "dev-dependencies.ts" => {
                let ver = parse_toml_string(raw_val).ok_or_else(|| {
                    Diagnostic::global(
                        "E200",
                        format!(
                            "Expected quoted version string for '{}' on line {} in '{}'",
                            key,
                            idx + 1,
                            manifest_path.display()
                        ),
                    )
                })?;
                cfg.ts_dev_dependencies.insert(key, ver);
            }
            "dependencies.go" => {
                let ver = parse_toml_string(raw_val).ok_or_else(|| {
                    Diagnostic::global(
                        "E200",
                        format!(
                            "Expected quoted version string for '{}' on line {} in '{}'",
                            key,
                            idx + 1,
                            manifest_path.display()
                        ),
                    )
                })?;
                cfg.go_dependencies.insert(key, ver);
            }
            "dependencies.rust" => {
                let spec = parse_rust_dep_spec(raw_val).ok_or_else(|| {
                    Diagnostic::global(
                        "E200",
                        format!(
                            "Expected version string or inline table for Rust crate '{}' on line {} in '{}'",
                            key,
                            idx + 1,
                            manifest_path.display()
                        ),
                    )
                })?;
                cfg.rust_dependencies.insert(key, spec);
            }
            _ => {
                let val = parse_toml_string(raw_val).ok_or_else(|| {
                    Diagnostic::global(
                        "E200",
                        format!(
                            "Expected quoted string value for '{}' on line {} in '{}'",
                            key,
                            idx + 1,
                            manifest_path.display()
                        ),
                    )
                })?;
                match (section.as_str(), key.as_str()) {
                    ("project", "name") => {
                        cfg.name = sanitize_kebab(&val);
                        cfg.go_module = format!("example.com/{}", cfg.name);
                        cfg.ts_package_name = cfg.name.clone();
                        cfg.rust_crate_name = sanitize_snake(&val);
                    }
                    ("project", "version") => cfg.version = val,
                    ("project", "entry") => cfg.entry = PathBuf::from(val),
                    ("targets.go", "module") => cfg.go_module = val,
                    ("targets.typescript", "package_name") => cfg.ts_package_name = val,
                    ("targets.rust", "crate_name") => cfg.rust_crate_name = sanitize_snake(&val),
                    _ => {}
                }
            }
        }
    }

    Ok((root_dir, cfg))
}

fn load_native_package_files(root_dir: &Path, cfg: &mut ProjectConfig) {
    // 1. Optional native `package.json` for TypeScript dependencies & devDependencies
    let pkg_json = root_dir.join("package.json");
    if let Ok(raw) = fs::read_to_string(&pkg_json) {
        for (k, v) in parse_json_string_map_section(&raw, "dependencies") {
            cfg.ts_dependencies.entry(k).or_insert(v);
        }
        for (k, v) in parse_json_string_map_section(&raw, "devDependencies") {
            cfg.ts_dev_dependencies.entry(k).or_insert(v);
        }
    }

    // 2. Optional native `go.mod` for Go module dependencies
    let go_mod = root_dir.join("go.mod");
    if let Ok(raw) = fs::read_to_string(&go_mod) {
        let mut in_require_block = false;
        for line in raw.lines() {
            let trimmed = line.split("//").next().unwrap_or("").trim();
            if trimmed.is_empty() {
                continue;
            }
            if trimmed == ")" {
                in_require_block = false;
                continue;
            }
            if trimmed.starts_with("require (") || trimmed == "require(" {
                in_require_block = true;
                continue;
            }
            if let Some(rest) = trimmed.strip_prefix("require ") {
                let parts: Vec<&str> = rest.split_whitespace().collect();
                if parts.len() >= 2 {
                    cfg.go_dependencies
                        .entry(parts[0].to_string())
                        .or_insert_with(|| parts[1].to_string());
                }
                continue;
            }
            if in_require_block {
                let parts: Vec<&str> = trimmed.split_whitespace().collect();
                if parts.len() >= 2 {
                    cfg.go_dependencies
                        .entry(parts[0].to_string())
                        .or_insert_with(|| parts[1].to_string());
                }
            }
        }
    }

    // 3. Optional native `Cargo.toml` for Rust crate dependencies
    let cargo_toml = root_dir.join("Cargo.toml");
    if let Ok(raw) = fs::read_to_string(&cargo_toml) {
        let mut section = String::new();
        let mut package_name: Option<String> = None;
        let mut pending_deps: Vec<(String, RustDepSpec)> = Vec::new();
        for raw_line in raw.lines() {
            let line = strip_toml_comment(raw_line).trim();
            if line.is_empty() {
                continue;
            }
            if line.starts_with('[') && line.ends_with(']') {
                section = line[1..line.len() - 1].trim().to_string();
                continue;
            }
            if section == "package"
                && let Some((k, v)) = line.split_once('=')
                && k.trim() == "name"
                && let Some(name) = parse_toml_string(v.trim())
            {
                package_name = Some(name);
            } else if section == "dependencies"
                && let Some((k, v)) = line.split_once('=')
                && let Some(spec) = parse_rust_dep_spec(v.trim())
            {
                let crate_name = unquote_toml_key(k.trim());
                pending_deps.push((crate_name, spec));
            }
        }
        if package_name.as_deref() != Some("clarity") {
            for (crate_name, spec) in pending_deps {
                cfg.rust_dependencies.entry(crate_name).or_insert(spec);
            }
        }
    }
}

fn strip_toml_comment(line: &str) -> &str {
    let mut in_quotes = false;
    let mut escaped = false;
    for (idx, ch) in line.char_indices() {
        if escaped {
            escaped = false;
            continue;
        }
        match ch {
            '\\' if in_quotes => escaped = true,
            '"' => in_quotes = !in_quotes,
            '#' if !in_quotes => return &line[..idx],
            _ => {}
        }
    }
    line
}

fn unquote_toml_key(k: &str) -> String {
    parse_toml_string(k).unwrap_or_else(|| k.to_string())
}

fn parse_rust_dep_spec(raw: &str) -> Option<RustDepSpec> {
    if let Some(version) = parse_toml_string(raw) {
        return Some(RustDepSpec {
            version,
            features: Vec::new(),
        });
    }
    if raw.starts_with('{') && raw.ends_with('}') {
        let inner = &raw[1..raw.len() - 1];
        let mut version = None;
        let mut features = Vec::new();
        for part in split_top_level(inner, ',') {
            let Some((k, v)) = part.split_once('=') else {
                continue;
            };
            match k.trim() {
                "version" => version = parse_toml_string(v.trim()),
                "features" => {
                    let vt = v.trim();
                    if vt.starts_with('[') && vt.ends_with(']') {
                        for f in split_top_level(&vt[1..vt.len() - 1], ',') {
                            if let Some(s) = parse_toml_string(f.trim()) {
                                features.push(s);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        return version.map(|v| RustDepSpec {
            version: v,
            features,
        });
    }
    None
}

fn split_top_level(s: &str, sep: char) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut in_quotes = false;
    let mut start = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '"' => in_quotes = !in_quotes,
            '[' | '{' if !in_quotes => depth += 1,
            ']' | '}' if !in_quotes => depth = depth.saturating_sub(1),
            c if c == sep && !in_quotes && depth == 0 => {
                out.push(&s[start..idx]);
                start = idx + c.len_utf8();
            }
            _ => {}
        }
    }
    if start <= s.len() {
        out.push(&s[start..]);
    }
    out
}

/// Minimal parser for top-level `"dependencies": { "pkg": "ver" }` sections in `package.json`.
fn parse_json_string_map_section(raw: &str, section: &str) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    let needle = format!("\"{}\"", section);
    let Some(pos) = raw.find(&needle) else {
        return out;
    };
    let after = &raw[pos + needle.len()..];
    let Some(colon) = after.find(':') else {
        return out;
    };
    let after_colon = &after[colon + 1..];
    let Some(open) = after_colon.find('{') else {
        return out;
    };
    let rest = &after_colon[open + 1..];
    let mut end = None;
    let mut in_quotes = false;
    let mut escaped = false;
    for (idx, ch) in rest.char_indices() {
        if escaped {
            escaped = false;
            continue;
        }
        match ch {
            '\\' if in_quotes => escaped = true,
            '"' => in_quotes = !in_quotes,
            '}' if !in_quotes => {
                end = Some(idx);
                break;
            }
            _ => {}
        }
    }
    let Some(close) = end else {
        return out;
    };
    for pair in split_top_level(&rest[..close], ',') {
        let Some((k, v)) = pair.split_once(':') else {
            continue;
        };
        if let (Some(ks), Some(vs)) = (parse_toml_string(k.trim()), parse_toml_string(v.trim())) {
            out.insert(ks, vs);
        }
    }
    out
}

fn parse_toml_string(raw: &str) -> Option<String> {
    if raw.len() >= 2 && raw.starts_with('"') && raw.ends_with('"') {
        Some(raw[1..raw.len() - 1].replace("\\\"", "\"").replace("\\\\", "\\"))
    } else {
        None
    }
}

pub fn sanitize_kebab(input: &str) -> String {
    let mut out = String::new();
    let mut last_dash = false;
    for ch in input.chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch.to_ascii_lowercase());
            last_dash = false;
        } else if !last_dash && !out.is_empty() {
            out.push('-');
            last_dash = true;
        }
    }
    let trimmed = out.trim_end_matches('-').to_string();
    if trimmed.is_empty() {
        "clarity-app".to_string()
    } else {
        trimmed
    }
}

pub fn sanitize_snake(input: &str) -> String {
    let mut out = String::new();
    let mut last_under = false;
    for ch in input.chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch.to_ascii_lowercase());
            last_under = false;
        } else if !last_under && !out.is_empty() {
            out.push('_');
            last_under = true;
        }
    }
    let trimmed = out.trim_end_matches('_').to_string();
    if trimmed.is_empty() {
        "clarity_app".to_string()
    } else if trimmed.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        format!("m_{}", trimmed)
    } else {
        trimmed
    }
}
