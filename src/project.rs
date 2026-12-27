use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::ast::{
    ExternalImportKind, ExternalPackageDecl, ImportDecl, ImportedItem, InferredImportItem, Module,
    Target, infer_target_from_file_ext, is_local_native_path,
};
use crate::diagnostics::{Diagnostic, FileId, SourceMap, Span};
use crate::lexer;
use crate::migrate::{SourceLanguage, migrate_source};
use crate::native_bridge::NativeBridgeArtifact;
use crate::parser;
use crate::wasm_bridge::WasmModuleArtifact;

/// A real local TypeScript, Go, or Rust source file imported by a Clarity module
/// (and any transitive local files it depends on) staged into the generated target project.
#[derive(Debug, Clone)]
pub struct LocalNativeFile {
    pub target: Target,
    pub source_path: PathBuf,
    pub staged_path: PathBuf,
    pub content: String,
    /// Top-level Rust module identifier (`pub mod <name>;`) emitted in crate root.
    pub rust_root_mod: Option<String>,
    /// Full Go import path (`<go_module>/<subpkg>`), or `None` when staged at root `package main`.
    pub go_import_path: Option<String>,
}

/// Target-specific binding resolved for a local native import specifier (e.g. `"./helper.ts"`).
#[derive(Debug, Clone)]
pub struct ResolvedNativeImport {
    pub target: Target,
    pub source_path: PathBuf,
    /// Specifier emitted by codegen:
    /// - TypeScript: relative ESM specifier from `src/` (e.g. `"./helper.js"`)
    /// - Go: Go import path (`"<go_module>/<subpkg>"`), or `""` when same `package main`
    /// - Rust: crate-relative module path (`"crate::<mod>"`)
    pub emitted_specifier: String,
    pub go_same_package_main: bool,
}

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
    /// Packages explicitly opted into WebAssembly fallback when native transpilation fails
    /// (configured via `[transpile] wasm = ["go:...", "rust:..."]` in `clarity.toml`).
    pub wasm_packages: Vec<String>,
    /// Packages explicitly opted into persistent Native Runtime Bridge fallback (supports C/C++
    /// `.node` addons, CGO, OS/network/DB, async Promises, and full host runtimes) when native
    /// transpiling (and optional Wasm) fails (configured via `[transpile] native = [...]`).
    pub native_packages: Vec<String>,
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
            wasm_packages: Vec::new(),
            native_packages: Vec::new(),
        }
    }

    fn matches_opt_in_list(
        list: &[String],
        env_var: &str,
        source_target: Option<Target>,
        pkg_or_path: &str,
        inline_allow: bool,
    ) -> bool {
        if inline_allow {
            return true;
        }
        let matches_entry = |raw_entry: &str| -> bool {
            let entry = raw_entry.trim();
            if entry.is_empty() {
                return false;
            }
            if entry == "*" {
                return true;
            }
            if let Some((prefix, rest)) = entry.split_once(':')
                && let Some(entry_target) = Target::parse_name(prefix)
            {
                if let Some(st) = source_target
                    && st != entry_target
                {
                    return false;
                }
                return rest == pkg_or_path
                    || (entry_target == Target::Rust
                        && rest.replace('-', "_") == pkg_or_path.replace('-', "_"));
            }
            entry == pkg_or_path
                || (source_target == Some(Target::Rust)
                    && entry.replace('-', "_") == pkg_or_path.replace('-', "_"))
        };
        if list.iter().any(|e| matches_entry(e)) {
            return true;
        }
        if let Ok(env_list) = std::env::var(env_var) {
            if env_list.split(',').any(matches_entry) {
                return true;
            }
        }
        false
    }

    /// Returns true if the given cross-language package or path is opted into Wasm fallback
    /// (via inline `transpile wasm from`, `clarity.toml [transpile] wasm = [...]`, or `CLARITY_WASM_PACKAGES`).
    pub fn is_wasm_allowed(
        &self,
        source_target: Option<Target>,
        pkg_or_path: &str,
        inline_allow: bool,
    ) -> bool {
        Self::matches_opt_in_list(
            &self.wasm_packages,
            "CLARITY_WASM_PACKAGES",
            source_target,
            pkg_or_path,
            inline_allow,
        )
    }

    /// Returns true if the given cross-language package or path is opted into Native Runtime Bridge
    /// fallback (via inline `transpile native from`, `clarity.toml [transpile] native = [...]`, or `CLARITY_NATIVE_PACKAGES`).
    pub fn is_native_bridge_allowed(
        &self,
        source_target: Option<Target>,
        pkg_or_path: &str,
        inline_allow: bool,
    ) -> bool {
        Self::matches_opt_in_list(
            &self.native_packages,
            "CLARITY_NATIVE_PACKAGES",
            source_target,
            pkg_or_path,
            inline_allow,
        )
    }
}

#[derive(Debug, Clone)]
pub struct TranspileSourceMeta {
    pub source_target: Target,
    pub package_name: String,
    pub allow_wasm: bool,
    pub allow_native: bool,
    pub from_dir: PathBuf,
}

pub fn wasm_opt_in_hint(source_target: Target, pkg_or_path: &str) -> String {
    let lang = source_target.as_str();
    format!(
        "Native transpiling failed for '{}:{}'. Opt in per package: use 'transpile wasm from {} \"{}\" ...' (or [transpile] wasm = [\"{}:{}\"] / '?wasm' in Node) for WebAssembly fallback, or 'transpile native from {} \"{}\" ...' (or [transpile] native = [\"{}:{}\"] / '?native' in Node) for packages with native dependencies/OS/CGO/Node addons.",
        lang, pkg_or_path, lang, pkg_or_path, lang, pkg_or_path, lang, pkg_or_path, lang, pkg_or_path
    )
}

/// Checks whether a package or file path is opted into Wasm fallback via an enclosing
/// `clarity.toml` (`[transpile] wasm = [...]`) or the `CLARITY_WASM_PACKAGES` environment variable.
pub fn is_package_wasm_opted_in_from_dir(
    search_dir: &Path,
    source_target: Option<Target>,
    pkg_or_path: &str,
) -> bool {
    let mut cur = fs::canonicalize(search_dir).unwrap_or_else(|_| search_dir.to_path_buf());
    loop {
        let manifest = cur.join("clarity.toml");
        if manifest.is_file()
            && let Ok((_, cfg)) = parse_manifest(&manifest)
        {
            return cfg.is_wasm_allowed(source_target, pkg_or_path, false);
        }
        match cur.parent() {
            Some(p) if p != cur => cur = p.to_path_buf(),
            _ => break,
        }
    }
    ProjectConfig::default_for_name("clarity", PathBuf::new()).is_wasm_allowed(
        source_target,
        pkg_or_path,
        false,
    )
}

/// Checks whether a package or file path is opted into Native Runtime Bridge fallback via an
/// enclosing `clarity.toml` (`[transpile] native = [...]`) or `CLARITY_NATIVE_PACKAGES`.
pub fn is_package_native_opted_in_from_dir(
    search_dir: &Path,
    source_target: Option<Target>,
    pkg_or_path: &str,
) -> bool {
    let mut cur = fs::canonicalize(search_dir).unwrap_or_else(|_| search_dir.to_path_buf());
    loop {
        let manifest = cur.join("clarity.toml");
        if manifest.is_file()
            && let Ok((_, cfg)) = parse_manifest(&manifest)
        {
            return cfg.is_native_bridge_allowed(source_target, pkg_or_path, false);
        }
        match cur.parent() {
            Some(p) if p != cur => cur = p.to_path_buf(),
            _ => break,
        }
    }
    ProjectConfig::default_for_name("clarity", PathBuf::new()).is_native_bridge_allowed(
        source_target,
        pkg_or_path,
        false,
    )
}

pub const NODE_BUILTIN_PATH_PREFIX: &str = "clarity-node-builtin://";

pub fn node_builtin_virtual_path(canonical: &str) -> PathBuf {
    PathBuf::from(format!("{}{}", NODE_BUILTIN_PATH_PREFIX, canonical))
}

pub fn parse_node_builtin_virtual_path(path: &Path) -> Option<&str> {
    path.to_str()?.strip_prefix(NODE_BUILTIN_PATH_PREFIX)
}

#[derive(Debug, Clone)]
pub struct LoadedModule {
    pub id: usize,
    pub file: FileId,
    pub path: PathBuf,
    pub module: Module,
    /// True when this module was auto-transpiled from a `.ts`, `.go`, or `.rs` source file/package.
    pub is_transpiled_source: bool,
    /// Metadata for cross-language transpiled sources (including per-package Wasm/Native opt-in).
    pub transpile_meta: Option<TranspileSourceMeta>,
    /// Populated when native transpiling failed AND this package was opted into Wasm fallback.
    pub wasm_artifact: Option<WasmModuleArtifact>,
    /// Populated when native transpiling failed AND this package was opted into Native Bridge fallback.
    pub native_bridge: Option<NativeBridgeArtifact>,
    /// Populated when this module is a virtual portable Node.js built-in (e.g. `"node:path"`, `"node:fs"`).
    pub node_builtin: Option<String>,
    /// Maps Clarity import path string -> loaded module index.
    pub resolved_imports: HashMap<String, usize>,
    /// Maps local native import path string (e.g. `"./helper.ts"`) -> resolved native binding.
    pub resolved_native_imports: HashMap<String, ResolvedNativeImport>,
}

struct ParsedModuleEntry {
    file: FileId,
    module: Module,
    is_transpiled_source: bool,
    transpile_meta: Option<TranspileSourceMeta>,
    wasm_artifact: Option<WasmModuleArtifact>,
    native_bridge: Option<NativeBridgeArtifact>,
    node_builtin: Option<String>,
}

#[derive(Debug)]
pub struct LoadedProject {
    pub root_dir: PathBuf,
    pub config: ProjectConfig,
    pub sources: SourceMap,
    /// Topologically sorted modules (dependencies first, entry module last).
    pub modules: Vec<LoadedModule>,
    pub entry_module_index: usize,
    /// Real local `.ts` / `.go` / `.rs` files imported by Clarity modules, ready to stage.
    pub local_native_files: Vec<LocalNativeFile>,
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

    let mut parsed_by_path: HashMap<PathBuf, ParsedModuleEntry> = HashMap::new();
    let mut diagnostics = Vec::new();
    let mut visiting = HashSet::new();
    let mut visited = HashSet::new();
    let mut order = Vec::new();
    let mut edges: HashMap<PathBuf, HashMap<String, PathBuf>> = HashMap::new();

    load_recursive(
        &entry_canonical,
        &root_dir,
        &config,
        None,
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
    let mut used_mod_names: HashSet<String> = HashSet::new();
    for (idx, path) in order.iter().enumerate() {
        let ParsedModuleEntry {
            file,
            mut module,
            is_transpiled_source,
            transpile_meta,
            wasm_artifact,
            native_bridge,
            node_builtin,
        } = parsed_by_path.remove(path).expect("parsed module exists");
        // Guarantee distinct Clarity module names when transpiling packages (e.g. `lib.rs` / `index.ts`).
        if !used_mod_names.insert(module.name.clone()) {
            let unique = pick_unique_ident(&module.name, "pkg", &mut used_mod_names);
            module.name = unique;
        }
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
            is_transpiled_source,
            transpile_meta,
            wasm_artifact,
            native_bridge,
            node_builtin,
            resolved_imports,
            resolved_native_imports: HashMap::new(),
        });
    }

    let entry_module_index = *path_to_idx.get(&entry_canonical).expect("entry in order");

    let mut local_native_files = Vec::new();
    resolve_local_native_imports(
        &root_dir,
        &entry_canonical,
        &config,
        overlays,
        &mut modules,
        entry_module_index,
        &mut local_native_files,
        &mut diagnostics,
    );

    if !diagnostics.is_empty() {
        return Err((sources, diagnostics));
    }

    Ok(LoadedProject {
        root_dir,
        config,
        sources,
        modules,
        entry_module_index,
        local_native_files,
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
    let mut modules = Vec::new();
    let mut builtin_idx_by_canonical: HashMap<&'static str, usize> = HashMap::new();
    let mut resolved_imports = HashMap::new();
    for imp in &module.imports {
        if let Some(canonical) = crate::node_compat::canonical_node_builtin(&imp.path)
            && let Some(mod_name) = crate::node_compat::node_builtin_module_name(canonical)
        {
            let b_idx = if let Some(&existing) = builtin_idx_by_canonical.get(canonical) {
                existing
            } else {
                let idx = modules.len();
                let vpath = node_builtin_virtual_path(canonical);
                let vfile = sources.add_file(vpath.clone(), String::new());
                modules.push(LoadedModule {
                    id: idx,
                    file: vfile,
                    path: vpath,
                    module: Module {
                        file: vfile,
                        name: mod_name.to_string(),
                        name_span: Span::new(vfile, 0, 0),
                        imports: Vec::new(),
                        externals: Vec::new(),
                        c_externs: Vec::new(),
                        aliases: Vec::new(),
                        records: Vec::new(),
                        choices: Vec::new(),
                        classes: Vec::new(),
                        capabilities: Vec::new(),
                        models: Vec::new(),
                        properties: Vec::new(),
                        tests: Vec::new(),
                        functions: Vec::new(),
                    },
                    is_transpiled_source: true,
                    transpile_meta: None,
                    wasm_artifact: None,
                    native_bridge: None,
                    node_builtin: Some(canonical.to_string()),
                    resolved_imports: HashMap::new(),
                    resolved_native_imports: HashMap::new(),
                });
                builtin_idx_by_canonical.insert(canonical, idx);
                idx
            };
            resolved_imports.insert(imp.path.clone(), b_idx);
        }
    }
    let entry_module_index = modules.len();
    modules.push(LoadedModule {
        id: entry_module_index,
        file,
        path,
        module,
        is_transpiled_source: false,
        transpile_meta: None,
        wasm_artifact: None,
        native_bridge: None,
        node_builtin: None,
        resolved_imports,
        resolved_native_imports: HashMap::new(),
    });
    Ok(LoadedProject {
        root_dir: PathBuf::from("."),
        config,
        sources,
        modules,
        entry_module_index,
        local_native_files: Vec::new(),
    })
}

#[allow(clippy::too_many_arguments)]
fn load_recursive(
    path: &PathBuf,
    root_dir: &Path,
    config: &ProjectConfig,
    import_span: Option<Span>,
    transpile_meta: Option<TranspileSourceMeta>,
    overlays: &HashMap<PathBuf, String>,
    sources: &mut SourceMap,
    parsed: &mut HashMap<PathBuf, ParsedModuleEntry>,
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

    if let Some(canonical) = parse_node_builtin_virtual_path(path)
        && let Some(mod_name) = crate::node_compat::node_builtin_module_name(canonical)
    {
        let file = sources.add_file(path.clone(), String::new());
        let synth_module = Module {
            file,
            name: mod_name.to_string(),
            name_span: Span::new(file, 0, 0),
            imports: Vec::new(),
            externals: Vec::new(),
            c_externs: Vec::new(),
            aliases: Vec::new(),
            records: Vec::new(),
            choices: Vec::new(),
            classes: Vec::new(),
            capabilities: Vec::new(),
            models: Vec::new(),
            properties: Vec::new(),
            tests: Vec::new(),
            functions: Vec::new(),
        };
        parsed.insert(
            path.clone(),
            ParsedModuleEntry {
                file,
                module: synth_module,
                is_transpiled_source: true,
                transpile_meta: None,
                wasm_artifact: None,
                native_bridge: None,
                node_builtin: Some(canonical.to_string()),
            },
        );
        edges.insert(path.clone(), HashMap::new());
        visiting.remove(path);
        visited.insert(path.clone());
        order.push(path.clone());
        return;
    }

    let raw_content = if let Some(overlaid) = overlays.get(path) {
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

    // If this file is a real `.ts`/`.js`/`.go`/`.rs` source file (either entry to `clarity transpile`
    // or imported via `transpile [wasm] from ...`), auto-migrate it to Clarity in memory FIRST.
    let native_target = infer_target_from_file_ext(&path.to_string_lossy());
    let native_lang = native_target.map(|t| match t {
        Target::TypeScript => SourceLanguage::TypeScript,
        Target::Go => SourceLanguage::Go,
        Target::Rust => SourceLanguage::Rust,
    });
    let is_transpiled_source = native_lang.is_some();
    let effective_meta = if let Some(src_target) = native_target {
        Some(transpile_meta.unwrap_or_else(|| {
            let pkg_str = path.to_string_lossy().into_owned();
            let allow_wasm = config.is_wasm_allowed(Some(src_target), &pkg_str, false);
            let allow_native = config.is_native_bridge_allowed(Some(src_target), &pkg_str, false);
            TranspileSourceMeta {
                source_target: src_target,
                package_name: pkg_str,
                allow_wasm,
                allow_native,
                from_dir: path
                    .parent()
                    .map(Path::to_path_buf)
                    .unwrap_or_else(|| root_dir.to_path_buf()),
            }
        }))
    } else {
        None
    };

    let content = if let Some(lang) = native_lang {
        migrate_file_to_clarity_for_transpile(path, lang, &raw_content, overlays)
    } else {
        raw_content
    };

    let file = sources.add_file(path.clone(), content.clone());
    let default_name = derive_module_name(path);

    let try_bridge_fallback = |meta: &TranspileSourceMeta,
                               mut native_errs: Vec<Diagnostic>,
                               parsed_map: &mut HashMap<PathBuf, ParsedModuleEntry>,
                               visiting_set: &mut HashSet<PathBuf>,
                               visited_set: &mut HashSet<PathBuf>,
                               order_vec: &mut Vec<PathBuf>,
                               edges_map: &mut HashMap<PathBuf, HashMap<String, PathBuf>>,
                               out_diags: &mut Vec<Diagnostic>| {
        let mut fallback_errs: Vec<String> = Vec::new();
        if meta.allow_wasm {
            match crate::wasm_bridge::compile_wasm_package(
                meta.source_target,
                &meta.package_name,
                path,
                root_dir,
                &meta.from_dir,
            ) {
                Ok(artifact) => {
                    let synth_module = Module {
                        file,
                        name: artifact.module_name.clone(),
                        name_span: Span::new(file, 0, 0),
                        imports: Vec::new(),
                        externals: Vec::new(),
                        c_externs: Vec::new(),
                        aliases: Vec::new(),
                        records: Vec::new(),
                        choices: Vec::new(),
                        classes: Vec::new(),
                        capabilities: Vec::new(),
                        models: Vec::new(),
                        properties: Vec::new(),
                        tests: Vec::new(),
                        functions: Vec::new(),
                    };
                    parsed_map.insert(
                        path.clone(),
                        ParsedModuleEntry {
                            file,
                            module: synth_module,
                            is_transpiled_source: true,
                            transpile_meta: Some(meta.clone()),
                            wasm_artifact: Some(artifact),
                            native_bridge: None,
                            node_builtin: None,
                        },
                    );
                    edges_map.insert(path.clone(), HashMap::new());
                    visiting_set.remove(path);
                    visited_set.insert(path.clone());
                    order_vec.push(path.clone());
                    return;
                }
                Err(wasm_err) => {
                    fallback_errs.push(format!("WebAssembly fallback: {}", wasm_err));
                }
            }
        }
        if meta.allow_native {
            match crate::native_bridge::compile_native_bridge_package(
                meta.source_target,
                &meta.package_name,
                path,
                root_dir,
                &meta.from_dir,
            ) {
                Ok(artifact) => {
                    let synth_module = Module {
                        file,
                        name: artifact.module_name.clone(),
                        name_span: Span::new(file, 0, 0),
                        imports: Vec::new(),
                        externals: Vec::new(),
                        c_externs: Vec::new(),
                        aliases: Vec::new(),
                        records: Vec::new(),
                        choices: Vec::new(),
                        classes: Vec::new(),
                        capabilities: Vec::new(),
                        models: Vec::new(),
                        properties: Vec::new(),
                        tests: Vec::new(),
                        functions: Vec::new(),
                    };
                    parsed_map.insert(
                        path.clone(),
                        ParsedModuleEntry {
                            file,
                            module: synth_module,
                            is_transpiled_source: true,
                            transpile_meta: Some(meta.clone()),
                            wasm_artifact: None,
                            native_bridge: Some(artifact),
                            node_builtin: None,
                        },
                    );
                    edges_map.insert(path.clone(), HashMap::new());
                    visiting_set.remove(path);
                    visited_set.insert(path.clone());
                    order_vec.push(path.clone());
                    return;
                }
                Err(native_err) => {
                    fallback_errs.push(format!("Native bridge fallback: {}", native_err));
                }
            }
        }
        if !fallback_errs.is_empty() {
            let msg = format!(
                "Native transpiling failed and opted-in fallback also failed for '{}': {}",
                meta.package_name,
                fallback_errs.join("; ")
            );
            let diag = if let Some(span) = import_span {
                Diagnostic::error("E202", msg, span)
            } else {
                Diagnostic::global("E202", msg)
            };
            out_diags.push(diag);
            visiting_set.remove(path);
            return;
        }
        if let Some(first) = native_errs.first_mut()
            && first.hint.is_none()
        {
            first.hint = Some(wasm_opt_in_hint(meta.source_target, &meta.package_name));
        }
        out_diags.append(&mut native_errs);
        visiting_set.remove(path);
    };

    let tokens = match lexer::lex(file, &content) {
        Ok(t) => t,
        Err(mut errs) => {
            if let Some(meta) = &effective_meta {
                try_bridge_fallback(
                    meta,
                    errs,
                    parsed,
                    visiting,
                    visited,
                    order,
                    edges,
                    diagnostics,
                );
            } else {
                diagnostics.append(&mut errs);
                visiting.remove(path);
            }
            return;
        }
    };

    let mut module = match parser::parse(file, &default_name, tokens) {
        Ok(m) => m,
        Err(mut errs) => {
            if let Some(meta) = &effective_meta {
                try_bridge_fallback(
                    meta,
                    errs,
                    parsed,
                    visiting,
                    visited,
                    order,
                    edges,
                    diagnostics,
                );
            } else {
                diagnostics.append(&mut errs);
                visiting.remove(path);
            }
            return;
        }
    };

    let parent_dir = path.parent().unwrap_or_else(|| Path::new("."));

    // Tier 1 transitive dependency promotion: when a natively-transpiled `.ts`/`.js`/`.go`/`.rs`
    // module imports another source-available package (e.g. `import { calc } from "dep-pkg"` or
    // `use dep_crate::calc;`), promote it to a transitive `transpile from` import so the whole
    // dependency tree transpiles natively across targets!
    if is_transpiled_source {
        let mut kept_externals = Vec::with_capacity(module.externals.len());
        for ext in module.externals.drain(..) {
            // Tier 1 Node.js built-in native lowering: when a transpiled TS/JS module imports a
            // supported Node.js built-in (e.g. `node:fs`, `node:path`, `node:crypto`, `node:http`),
            // promote it to a portable virtual stdlib module backed by native TS/Go/Rust stdlib!
            if ext.target == Target::TypeScript
                && let ExternalImportKind::InferredNamed(ref items) = ext.import_kind
                && let Some(canonical) = crate::node_compat::canonical_node_builtin(&ext.package)
            {
                let promoted_items = items
                    .iter()
                    .map(|it| ImportedItem {
                        name: it.name.clone(),
                        alias: it.alias.clone(),
                        type_only: it.type_only,
                        span: it.span,
                    })
                    .collect();
                module.imports.push(ImportDecl {
                    path: canonical.to_string(),
                    items: promoted_items,
                    transpile: true,
                    allow_wasm: false,
                    allow_native: false,
                    source_target: Some(Target::TypeScript),
                    span: ext.span,
                });
                continue;
            }
            let is_stdlib = ext.package.starts_with("node:")
                || (ext.target == Target::Rust
                    && matches!(ext.package.as_str(), "std" | "core" | "alloc"))
                || (ext.target == Target::Go && !ext.package.contains('.'));
            if !is_stdlib
                && let ExternalImportKind::InferredNamed(ref items) = ext.import_kind
                && resolve_source_package(Some(ext.target), &ext.package, root_dir, parent_dir)
                    .is_ok()
            {
                let promoted_items = items
                    .iter()
                    .map(|it| ImportedItem {
                        name: it.name.clone(),
                        alias: it.alias.clone(),
                        type_only: it.type_only,
                        span: it.span,
                    })
                    .collect();
                module.imports.push(ImportDecl {
                    path: ext.package,
                    items: promoted_items,
                    transpile: true,
                    allow_wasm: false,
                    allow_native: false,
                    source_target: Some(ext.target),
                    span: ext.span,
                });
                continue;
            }
            kept_externals.push(ext);
        }
        module.externals = kept_externals;
    }

    let mut local_edges = HashMap::new();
    let mut kept_clarity_imports = Vec::with_capacity(module.imports.len());
    let mut clarity_targets: Vec<(PathBuf, Span, Option<TranspileSourceMeta>)> = Vec::new();
    let mut mod_diags: Vec<Diagnostic> = Vec::new();

    for mut imp in module.imports.drain(..) {
        if let Some(canonical) = crate::node_compat::canonical_node_builtin(&imp.path) {
            let virt_path = node_builtin_virtual_path(canonical);
            local_edges.insert(imp.path.clone(), virt_path.clone());
            clarity_targets.push((virt_path, imp.span, None));
            kept_clarity_imports.push(imp);
            continue;
        }

        if is_transpiled_source {
            imp.transpile = true;
        }

        if imp.transpile {
            let resolved_target = if is_local_native_path(&imp.path) {
                resolve_transpile_local_file(parent_dir, &imp.path, imp.source_target, overlays)
                    .ok_or_else(|| {
                        format!(
                            "Could not resolve transpiled source file '{}' from '{}'",
                            imp.path,
                            path.display()
                        )
                    })
            } else {
                resolve_source_package(imp.source_target, &imp.path, root_dir, parent_dir)
            };
            match resolved_target {
                Ok(canonical) => {
                    let src_target = imp
                        .source_target
                        .or_else(|| infer_target_from_file_ext(&canonical.to_string_lossy()))
                        .unwrap_or(Target::TypeScript);
                    let allow_wasm =
                        config.is_wasm_allowed(Some(src_target), &imp.path, imp.allow_wasm);
                    let allow_native = config.is_native_bridge_allowed(
                        Some(src_target),
                        &imp.path,
                        imp.allow_native,
                    );
                    let child_meta = TranspileSourceMeta {
                        source_target: src_target,
                        package_name: imp.path.clone(),
                        allow_wasm,
                        allow_native,
                        from_dir: parent_dir.to_path_buf(),
                    };
                    local_edges.insert(imp.path.clone(), canonical.clone());
                    clarity_targets.push((canonical, imp.span, Some(child_meta)));
                    kept_clarity_imports.push(imp);
                }
                Err(msg) => {
                    mod_diags.push(
                        Diagnostic::error("E202", msg, imp.span).with_hint(
                            "Ensure the source file or package source is available locally (node_modules, Go module cache, or Cargo workspace/registry)",
                        ),
                    );
                }
            }
            continue;
        }

        let mut candidate = parent_dir.join(&imp.path);
        if candidate.extension().is_none() {
            candidate.set_extension("clarity");
        }
        let clarity_resolved = resolve_existing_file(&candidate, overlays);
        if let Some(canonical) = clarity_resolved {
            local_edges.insert(imp.path.clone(), canonical.clone());
            clarity_targets.push((canonical, imp.span, None));
            kept_clarity_imports.push(imp);
            continue;
        }

        // If no `.clarity` file exists, fall back to a unique local `.ts`/`.go`/`.rs` file
        // so extensionless imports like `from "./pricing" use { formatPrice }` work seamlessly
        // during incremental migrations.
        if is_local_native_path(&imp.path) {
            let native_matches = probe_extensionless_native_files(parent_dir, &imp.path, overlays);
            if native_matches.len() == 1 {
                let (native_target, _) = &native_matches[0];
                let inferred_items = imp
                    .items
                    .into_iter()
                    .map(|item| InferredImportItem {
                        name: item.name,
                        alias: item.alias,
                        type_only: item.type_only,
                        span: item.span,
                    })
                    .collect();
                module.externals.push(ExternalPackageDecl {
                    target: *native_target,
                    package: imp.path,
                    go_module: None,
                    version: None,
                    ts_types_package: None,
                    side_effect: false,
                    import_kind: ExternalImportKind::InferredNamed(inferred_items),
                    features: Vec::new(),
                    ts_namespace: None,
                    rust_traits: Vec::new(),
                    items: Vec::new(),
                    span: imp.span,
                });
                continue;
            }
            if native_matches.len() > 1 {
                let found_list = native_matches
                    .iter()
                    .map(|(_, p)| {
                        p.file_name()
                            .and_then(|n| n.to_str())
                            .unwrap_or("?")
                            .to_string()
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                mod_diags.push(
                    Diagnostic::error(
                        "E202",
                        format!(
                            "Ambiguous native import '{}': found multiple files ({})",
                            imp.path, found_list
                        ),
                        imp.span,
                    )
                    .with_hint("Include the file extension (for example './pricing.ts', './pricing.go', or './pricing.rs')"),
                );
                continue;
            }
        }

        let err_msg = fs::canonicalize(&candidate)
            .err()
            .map(|e| e.to_string())
            .unwrap_or_else(|| "file not found".to_string());
        mod_diags.push(Diagnostic::error(
            "E202",
            format!(
                "Could not resolve import '{}' ({}): {}",
                imp.path,
                candidate.display(),
                err_msg
            ),
            imp.span,
        ));
    }

    // If a transpiled source file failed to resolve its own internal dependencies natively,
    // fall back to Wasm/Native Bridge when opted in (or attach the opt-in hint).
    if !mod_diags.is_empty() {
        if let Some(meta) = &effective_meta {
            try_bridge_fallback(
                meta,
                mod_diags,
                parsed,
                visiting,
                visited,
                order,
                edges,
                diagnostics,
            );
            return;
        }
        diagnostics.append(&mut mod_diags);
    }

    module.imports = kept_clarity_imports;
    parsed.insert(
        path.clone(),
        ParsedModuleEntry {
            file,
            module,
            is_transpiled_source,
            transpile_meta: effective_meta.clone(),
            wasm_artifact: None,
            native_bridge: None,
            node_builtin: None,
        },
    );

    let diag_before_children = diagnostics.len();
    for (canonical, span, child_meta) in clarity_targets {
        load_recursive(
            &canonical,
            root_dir,
            config,
            Some(span),
            child_meta,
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

    if diagnostics.len() > diag_before_children
        && let Some(meta) = &effective_meta
        && (meta.allow_wasm || meta.allow_native)
    {
        let child_errs = diagnostics.split_off(diag_before_children);
        try_bridge_fallback(
            meta,
            child_errs,
            parsed,
            visiting,
            visited,
            order,
            edges,
            diagnostics,
        );
        return;
    }

    edges.insert(path.clone(), local_edges);
    visiting.remove(path);
    visited.insert(path.clone());
    order.push(path.clone());
}

fn derive_module_name(path: &Path) -> String {
    let fname = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
    if matches!(
        fname,
        "lib.rs" | "mod.rs" | "index.ts" | "index.tsx" | "index.js" | "index.mjs" | "index.cjs" | "index.mts"
    ) {
        if let Some(parent) = path.parent() {
            let p_name = parent.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if matches!(p_name, "src" | "dist" | "lib" | "build" | "esm" | "cjs") {
                if let Some(grand) = parent.parent().and_then(|g| g.file_name()).and_then(|n| n.to_str()) {
                    return sanitize_snake(grand);
                }
            } else if !p_name.is_empty() {
                return sanitize_snake(p_name);
            }
        }
    }
    path.file_stem()
        .and_then(|s| s.to_str())
        .map(sanitize_snake)
        .unwrap_or_else(|| "main".to_string())
}

fn migrate_file_to_clarity_for_transpile(
    path: &Path,
    lang: SourceLanguage,
    raw_content: &str,
    overlays: &HashMap<PathBuf, String>,
) -> String {
    if lang == SourceLanguage::Go
        && let Some(go_pkg) = extract_go_package_name(raw_content)
        && go_pkg != "main"
        && let Some(dir) = path.parent()
        && let Ok(entries) = fs::read_dir(dir)
    {
        let mut siblings: Vec<PathBuf> = entries
            .flatten()
            .map(|e| e.path())
            .filter(|p| {
                p.is_file()
                    && p.extension().and_then(|e| e.to_str()) == Some("go")
                    && !p
                        .file_name()
                        .and_then(|n| n.to_str())
                        .is_some_and(|n| n.ends_with("_test.go"))
            })
            .collect();
        siblings.sort();
        if siblings.len() > 1 {
            let mut import_lines: Vec<String> = Vec::new();
            let mut body_parts: Vec<String> = Vec::new();
            let mut seen_imports: HashSet<String> = HashSet::new();
            for sib in siblings {
                let sib_canon = fs::canonicalize(&sib).unwrap_or(sib);
                let text = if sib_canon == path {
                    raw_content.to_string()
                } else {
                    match read_file_or_overlay(&sib_canon, overlays) {
                        Ok(s) if extract_go_package_name(&s).as_deref() == Some(go_pkg.as_str()) => s,
                        _ => continue,
                    }
                };
                let migrated = migrate_source(SourceLanguage::Go, &text).clarity_code;
                let mut body = String::new();
                for line in migrated.lines() {
                    if line.starts_with("from ") {
                        if seen_imports.insert(line.to_string()) {
                            import_lines.push(line.to_string());
                        }
                    } else {
                        body.push_str(line);
                        body.push('\n');
                    }
                }
                body_parts.push(body);
            }
            if !body_parts.is_empty() {
                let mut combined = String::new();
                for imp in import_lines {
                    combined.push_str(&imp);
                    combined.push('\n');
                }
                if !combined.is_empty() {
                    combined.push('\n');
                }
                for part in body_parts {
                    combined.push_str(&part);
                    combined.push('\n');
                }
                return combined;
            }
        }
    }
    if lang == SourceLanguage::TypeScript
        && path
            .extension()
            .and_then(|e| e.to_str())
            .is_some_and(|e| matches!(e.to_ascii_lowercase().as_str(), "js" | "mjs" | "cjs"))
    {
        let enriched = enrich_js_with_dts_types(path, raw_content);
        return migrate_source(lang, &enriched).clarity_code;
    }
    migrate_source(lang, raw_content).clarity_code
}

/// When migrating a compiled `.js`/`.mjs` npm module natively, merges parameter and return type
/// annotations from a sibling `.d.ts` (or `package.json` `types`) file so Clarity gets strong types.
fn enrich_js_with_dts_types(js_path: &Path, raw_js: &str) -> String {
    let Some(dts_source) = find_sibling_dts_source(js_path) else {
        return raw_js.to_string();
    };
    let sigs = parse_dts_function_signatures(&dts_source);
    if sigs.is_empty() {
        return raw_js.to_string();
    }
    let mut out = String::with_capacity(raw_js.len() + 256);
    for line in raw_js.lines() {
        let trimmed = line.trim_start();
        if let Some(rest) = trimmed
            .strip_prefix("export async function ")
            .or_else(|| trimmed.strip_prefix("export function "))
            .or_else(|| trimmed.strip_prefix("async function "))
            .or_else(|| trimmed.strip_prefix("function "))
            && let Some(lp) = rest.find('(')
            && let Some(rp) = rest[lp + 1..].find(')')
        {
            let fn_name = rest[..lp].trim();
            let raw_params = &rest[lp + 1..lp + 1 + rp];
            let after_rp = &rest[lp + 1 + rp + 1..];
            // Only inject when the JS declaration is untyped (no `:` in params or return).
            if !raw_params.contains(':')
                && !after_rp.trim_start().starts_with(':')
                && let Some((typed_params, ret_ty)) = sigs.get(fn_name)
            {
                let prefix_len = line.len() - rest.len();
                out.push_str(&line[..prefix_len]);
                out.push_str(fn_name);
                out.push('(');
                out.push_str(typed_params);
                out.push_str("): ");
                out.push_str(ret_ty);
                out.push_str(after_rp);
                out.push('\n');
                continue;
            }
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}

fn find_sibling_dts_source(js_path: &Path) -> Option<String> {
    let parent = js_path.parent()?;
    let stem = js_path.file_stem()?.to_str()?;
    for ext in ["d.ts", "d.mts", "d.cts"] {
        let cand = parent.join(format!("{}.{}", stem, ext));
        if let Ok(s) = fs::read_to_string(&cand) {
            return Some(s);
        }
    }
    // Walk up 1-2 levels to find package.json `types`/`typings`.
    let mut cur = Some(parent);
    for _ in 0..3 {
        let Some(dir) = cur else { break };
        let pkg_json = dir.join("package.json");
        if let Ok(raw) = fs::read_to_string(&pkg_json) {
            for field in ["types", "typings"] {
                if let Some(rel) = extract_json_top_string(&raw, field) {
                    let cand = dir.join(rel.trim_start_matches("./"));
                    if let Ok(s) = fs::read_to_string(&cand) {
                        return Some(s);
                    }
                }
            }
            break;
        }
        cur = dir.parent();
    }
    None
}

fn parse_dts_function_signatures(dts: &str) -> HashMap<String, (String, String)> {
    let mut out = HashMap::new();
    for raw_line in dts.lines() {
        let line = raw_line.trim();
        let rest = line
            .strip_prefix("export declare async function ")
            .or_else(|| line.strip_prefix("export declare function "))
            .or_else(|| line.strip_prefix("export async function "))
            .or_else(|| line.strip_prefix("export function "))
            .or_else(|| line.strip_prefix("declare function "))
            .or_else(|| line.strip_prefix("function "));
        let Some(rest) = rest else { continue };
        let Some(lp) = rest.find('(') else { continue };
        let name_part = rest[..lp].trim();
        let fn_name = name_part.split('<').next().unwrap_or(name_part).trim();
        // Find matching ')'
        let bytes = rest.as_bytes();
        let mut depth = 0usize;
        let mut rp = None;
        for (i, &b) in bytes.iter().enumerate().skip(lp) {
            match b {
                b'(' => depth += 1,
                b')' => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        rp = Some(i);
                        break;
                    }
                }
                _ => {}
            }
        }
        let Some(rp) = rp else { continue };
        let params = rest[lp + 1..rp].trim();
        let after = rest[rp + 1..].trim();
        let Some(ret_part) = after.strip_prefix(':') else {
            continue;
        };
        let ret = ret_part.trim().trim_end_matches(';').trim();
        if !fn_name.is_empty() && !ret.is_empty() {
            out.insert(fn_name.to_string(), (params.to_string(), ret.to_string()));
        }
    }
    out
}

fn resolve_transpile_local_file(
    parent_dir: &Path,
    raw: &str,
    source_target: Option<Target>,
    overlays: &HashMap<PathBuf, String>,
) -> Option<PathBuf> {
    let base = parent_dir.join(raw);
    if let Some(found) = resolve_existing_file(&base, overlays) {
        return Some(found);
    }
    let hint = source_target.or_else(|| infer_target_from_file_ext(raw));
    match hint {
        Some(Target::TypeScript) => resolve_ts_candidate(parent_dir, raw, overlays),
        Some(Target::Go) => resolve_go_candidate(parent_dir, raw, overlays).and_then(|p| {
            if p.is_dir() {
                first_go_file_in_dir(&p)
            } else {
                Some(p)
            }
        }),
        Some(Target::Rust) => resolve_rust_candidate(parent_dir, raw, overlays),
        None => {
            let mut clarity_c = base.clone();
            if clarity_c.extension().is_none() {
                clarity_c.set_extension("clarity");
            }
            if let Some(found) = resolve_existing_file(&clarity_c, overlays) {
                return Some(found);
            }
            let matches = probe_extensionless_native_files(parent_dir, raw, overlays);
            if matches.len() == 1 {
                let p = matches[0].1.clone();
                if p.is_dir() {
                    first_go_file_in_dir(&p)
                } else {
                    Some(p)
                }
            } else {
                None
            }
        }
    }
}

fn first_go_file_in_dir(dir: &Path) -> Option<PathBuf> {
    let mut go_files: Vec<PathBuf> = fs::read_dir(dir)
        .ok()?
        .flatten()
        .map(|e| e.path())
        .filter(|p| {
            p.is_file()
                && p.extension().and_then(|e| e.to_str()) == Some("go")
                && !p
                    .file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| n.ends_with("_test.go"))
        })
        .collect();
    go_files.sort();
    go_files
        .into_iter()
        .next()
        .map(|p| fs::canonicalize(&p).unwrap_or(p))
}

/// Locates the source entry file of an installed TypeScript, Go, or Rust package when source is
/// available locally (`node_modules`, Go module cache / `go list`, or Cargo workspace / registry).
pub fn resolve_source_package(
    source_target: Option<Target>,
    pkg_name: &str,
    root_dir: &Path,
    from_dir: &Path,
) -> Result<PathBuf, String> {
    match source_target {
        Some(Target::TypeScript) => resolve_ts_source_package(pkg_name, root_dir, from_dir),
        Some(Target::Go) => resolve_go_source_package(pkg_name, root_dir, from_dir),
        Some(Target::Rust) => resolve_rust_source_package(pkg_name, root_dir, from_dir),
        None => {
            for resolver in [
                resolve_ts_source_package,
                resolve_go_source_package,
                resolve_rust_source_package,
            ] {
                if let Ok(p) = resolver(pkg_name, root_dir, from_dir) {
                    return Ok(p);
                }
            }
            Err(format!(
                "Could not find source files for package '{}' in node_modules, Go module cache, or Cargo registry",
                pkg_name
            ))
        }
    }
}

fn split_npm_package_specifier(spec: &str) -> (&str, Option<&str>) {
    if let Some(after_at) = spec.strip_prefix('@') {
        if let Some(first_slash) = after_at.find('/') {
            let after_scope = &after_at[first_slash + 1..];
            if let Some(second_slash) = after_scope.find('/') {
                let split_at = 1 + first_slash + 1 + second_slash;
                return (&spec[..split_at], Some(&spec[split_at + 1..]));
            }
        }
        return (spec, None);
    }
    if let Some((pkg, sub)) = spec.split_once('/') {
        (pkg, Some(sub))
    } else {
        (spec, None)
    }
}

fn resolve_ts_source_package(
    pkg_name: &str,
    root_dir: &Path,
    from_dir: &Path,
) -> Result<PathBuf, String> {
    let (pkg_root_name, subpath) = split_npm_package_specifier(pkg_name);
    let mut search_roots = Vec::new();
    for start in [from_dir, root_dir] {
        let mut cur = fs::canonicalize(start).unwrap_or_else(|_| start.to_path_buf());
        loop {
            if !search_roots.contains(&cur) {
                search_roots.push(cur.clone());
            }
            match cur.parent() {
                Some(p) if p != cur => cur = p.to_path_buf(),
                _ => break,
            }
        }
    }

    for base in &search_roots {
        let pkg_dir = base.join("node_modules").join(pkg_root_name);
        if !pkg_dir.is_dir() {
            continue;
        }
        let pkg_json_raw = fs::read_to_string(pkg_dir.join("package.json")).ok();

        // 1. Subpath import (e.g. `my-pkg/math`) — check package.json `exports` then direct file probe
        if let Some(sub) = subpath {
            let export_key = format!("./{}", sub.trim_start_matches("./"));
            if let Some(raw) = &pkg_json_raw
                && let Some(rel) = extract_package_export_target(raw, &export_key)
            {
                let cand = pkg_dir.join(rel.trim_start_matches("./"));
                if cand.is_file() {
                    return Ok(fs::canonicalize(&cand).unwrap_or(cand));
                }
            }
            for ext in ["clarity", "ts", "tsx", "mts", "mjs", "js"] {
                let cand = pkg_dir.join(format!("{}.{}", sub, ext));
                if cand.is_file() {
                    return Ok(fs::canonicalize(&cand).unwrap_or(cand));
                }
                let src_cand = pkg_dir.join("src").join(format!("{}.{}", sub, ext));
                if src_cand.is_file() {
                    return Ok(fs::canonicalize(&src_cand).unwrap_or(src_cand));
                }
            }
            let dir_cand = pkg_dir.join(sub);
            if dir_cand.is_dir() {
                for idx in ["index.clarity", "index.ts", "index.mjs", "index.js"] {
                    let c = dir_cand.join(idx);
                    if c.is_file() {
                        return Ok(fs::canonicalize(&c).unwrap_or(c));
                    }
                }
            }
            return Err(format!(
                "Could not find subpath '{}' inside package '{}' at '{}'",
                sub,
                pkg_root_name,
                pkg_dir.display()
            ));
        }

        // 2. First priority: TypeScript or Clarity source files
        if let Some(raw) = &pkg_json_raw {
            if let Some(rel) = extract_package_export_target(raw, ".") {
                let cand = pkg_dir.join(rel.trim_start_matches("./"));
                if cand.is_file()
                    && cand
                        .extension()
                        .and_then(|e| e.to_str())
                        .is_some_and(|e| matches!(e, "clarity" | "ts" | "tsx" | "mts"))
                {
                    return Ok(fs::canonicalize(&cand).unwrap_or(cand));
                }
            }
            for field in ["clarity", "source", "main", "module"] {
                if let Some(rel) = extract_json_top_string(raw, field) {
                    let cand = pkg_dir.join(rel.trim_start_matches("./"));
                    if cand.is_file()
                        && cand
                            .extension()
                            .and_then(|e| e.to_str())
                            .is_some_and(|e| matches!(e, "clarity" | "ts" | "tsx" | "mts"))
                    {
                        return Ok(fs::canonicalize(&cand).unwrap_or(cand));
                    }
                }
            }
        }
        for rel in ["src/index.clarity", "src/index.ts", "index.ts", "src/mod.ts", "src/index.tsx"] {
            let cand = pkg_dir.join(rel);
            if cand.is_file() {
                return Ok(fs::canonicalize(&cand).unwrap_or(cand));
            }
        }

        // 3. Second priority: compiled ESM/CJS/JS entry (paired with `.d.ts` or `@types/<pkg>`)
        let types_pkg_name = pkg_root_name.trim_start_matches('@').replace('/', "__");
        let has_at_types = base
            .join("node_modules")
            .join("@types")
            .join(&types_pkg_name)
            .join("index.d.ts")
            .is_file();
        let has_typed_js = |cand: &Path| -> bool {
            has_at_types || find_sibling_dts_source(cand).is_some()
        };
        if let Some(raw) = &pkg_json_raw {
            if let Some(rel) = extract_package_export_target(raw, ".") {
                let cand = pkg_dir.join(rel.trim_start_matches("./"));
                if cand.is_file()
                    && cand
                        .extension()
                        .and_then(|e| e.to_str())
                        .is_some_and(|e| matches!(e, "mjs" | "js" | "cjs"))
                    && has_typed_js(&cand)
                {
                    return Ok(fs::canonicalize(&cand).unwrap_or(cand));
                }
            }
            for field in ["module", "main"] {
                if let Some(rel) = extract_json_top_string(raw, field) {
                    let cand = pkg_dir.join(rel.trim_start_matches("./"));
                    if cand.is_file()
                        && cand
                            .extension()
                            .and_then(|e| e.to_str())
                            .is_some_and(|e| matches!(e, "mjs" | "js" | "cjs"))
                        && has_typed_js(&cand)
                    {
                        return Ok(fs::canonicalize(&cand).unwrap_or(cand));
                    }
                }
            }
        }
        for rel in [
            "dist/index.mjs",
            "dist/index.js",
            "dist/index.cjs",
            "index.mjs",
            "index.js",
            "index.cjs",
        ] {
            let cand = pkg_dir.join(rel);
            if cand.is_file() && has_typed_js(&cand) {
                return Ok(fs::canonicalize(&cand).unwrap_or(cand));
            }
        }

        return Err(format!(
            "Package '{}' was found at '{}', but it does not ship TypeScript/Clarity source or typed (.d.ts) JS modules",
            pkg_name,
            pkg_dir.display()
        ));
    }
    Err(format!(
        "Could not find TypeScript/JavaScript package '{}' in node_modules",
        pkg_name
    ))
}

fn extract_package_export_target(raw_json: &str, export_key: &str) -> Option<String> {
    let pos = raw_json.find("\"exports\"")?;
    let after = raw_json[pos + "\"exports\"".len()..].trim_start();
    let val = after.strip_prefix(':')?.trim_start();
    if val.starts_with('"') && export_key == "." {
        return parse_json_string_prefix(val);
    }
    if !val.starts_with('{') {
        return None;
    }
    let obj = extract_balanced_braces(val)?;
    // Look for `"./foo"` or `"."` key inside exports object
    let needle = format!("\"{}\"", export_key);
    if let Some(kpos) = obj.find(&needle) {
        let kval = obj[kpos + needle.len()..].trim_start().strip_prefix(':')?.trim_start();
        if kval.starts_with('"') {
            return parse_json_string_prefix(kval);
        }
        if kval.starts_with('{')
            && let Some(sub_obj) = extract_balanced_braces(kval)
        {
            for cond in ["clarity", "source", "typescript", "import", "module", "default", "require"] {
                if let Some(s) = extract_json_top_string(sub_obj, cond) {
                    return Some(s);
                }
            }
        }
    } else if export_key == "." {
        // Direct condition map at top level of `"exports": { "import": "...", "default": "..." }`
        for cond in ["clarity", "source", "typescript", "import", "module", "default", "require"] {
            if let Some(s) = extract_json_top_string(obj, cond) {
                return Some(s);
            }
        }
    }
    None
}

fn parse_json_string_prefix(s: &str) -> Option<String> {
    let rest = s.strip_prefix('"')?;
    let mut out = String::new();
    let mut chars = rest.chars();
    while let Some(ch) = chars.next() {
        match ch {
            '"' => return Some(out),
            '\\' => {
                if let Some(esc) = chars.next() {
                    out.push(esc);
                }
            }
            c => out.push(c),
        }
    }
    None
}

fn extract_balanced_braces(s: &str) -> Option<&str> {
    let mut depth = 0usize;
    let mut in_quotes = false;
    let mut escaped = false;
    for (idx, ch) in s.char_indices() {
        if escaped {
            escaped = false;
            continue;
        }
        match ch {
            '\\' if in_quotes => escaped = true,
            '"' => in_quotes = !in_quotes,
            '{' if !in_quotes => depth += 1,
            '}' if !in_quotes => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some(&s[..=idx]);
                }
            }
            _ => {}
        }
    }
    None
}

fn extract_json_top_string(raw: &str, key: &str) -> Option<String> {
    let needle = format!("\"{}\"", key);
    let pos = raw.find(&needle)?;
    let after = raw[pos + needle.len()..].trim_start();
    let after_colon = after.strip_prefix(':')?.trim_start();
    if !after_colon.starts_with('"') {
        return None;
    }
    let rest = &after_colon[1..];
    let mut out = String::new();
    let mut chars = rest.chars();
    while let Some(ch) = chars.next() {
        match ch {
            '"' => return Some(out),
            '\\' => {
                if let Some(esc) = chars.next() {
                    out.push(esc);
                }
            }
            c => out.push(c),
        }
    }
    None
}

fn resolve_go_source_package(
    pkg_name: &str,
    root_dir: &Path,
    from_dir: &Path,
) -> Result<PathBuf, String> {
    for dir in [from_dir, root_dir] {
        if let Ok(out) = Command::new("go")
            .args(["list", "-f", "{{.Dir}}", pkg_name])
            .current_dir(dir)
            .output()
            && out.status.success()
        {
            let dir_str = String::from_utf8_lossy(&out.stdout).trim().to_string();
            let p = PathBuf::from(&dir_str);
            if p.is_dir()
                && let Some(first_go) = first_go_file_in_dir(&p)
            {
                return Ok(first_go);
            }
        }
    }

    // Fallback: inspect GOMODCACHE directly for `<pkg>@<ver>`
    let gomodcache = std::env::var("GOMODCACHE").ok().or_else(|| {
        Command::new("go")
            .args(["env", "GOMODCACHE"])
            .output()
            .ok()
            .filter(|o| o.status.success())
            .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
    });
    if let Some(cache_root) = gomodcache
        && !cache_root.is_empty()
    {
        let cache_path = PathBuf::from(&cache_root);
        let parts: Vec<&str> = pkg_name.split('/').collect();
        for split in (1..=parts.len()).rev() {
            let mod_prefix = parts[..split].join("/");
            let sub_path = if split < parts.len() {
                Some(parts[split..].join("/"))
            } else {
                None
            };
            let parent_rel = Path::new(&mod_prefix).parent();
            let leaf = Path::new(&mod_prefix)
                .file_name()
                .and_then(|n| n.to_str())
                .unwrap_or("");
            let search_dir = match parent_rel {
                Some(pr) if !pr.as_os_str().is_empty() => cache_path.join(pr),
                _ => cache_path.clone(),
            };
            if let Ok(entries) = fs::read_dir(&search_dir) {
                let mut matches: Vec<PathBuf> = entries
                    .flatten()
                    .map(|e| e.path())
                    .filter(|p| {
                        p.is_dir()
                            && p.file_name()
                                .and_then(|n| n.to_str())
                                .is_some_and(|n| n.starts_with(&format!("{}@", leaf)))
                    })
                    .collect();
                matches.sort();
                if let Some(latest) = matches.pop() {
                    let target_dir = match &sub_path {
                        Some(sp) => latest.join(sp),
                        None => latest,
                    };
                    if target_dir.is_dir()
                        && let Some(first_go) = first_go_file_in_dir(&target_dir)
                    {
                        return Ok(first_go);
                    }
                }
            }
        }
    }

    Err(format!(
        "Could not find Go source files for package '{}' via 'go list' or GOMODCACHE",
        pkg_name
    ))
}

fn resolve_rust_source_package(
    pkg_name: &str,
    root_dir: &Path,
    from_dir: &Path,
) -> Result<PathBuf, String> {
    let want_norm = pkg_name.replace('-', "_");

    // 1. Check enclosing Cargo workspace / project via `cargo metadata`
    for start in [from_dir, root_dir] {
        let mut cur = fs::canonicalize(start).unwrap_or_else(|_| start.to_path_buf());
        let mut cargo_dir = None;
        loop {
            if cur.join("Cargo.toml").is_file() {
                cargo_dir = Some(cur);
                break;
            }
            match cur.parent() {
                Some(p) if p != cur => cur = p.to_path_buf(),
                _ => break,
            }
        }
        if let Some(cdir) = cargo_dir
            && let Ok(out) = Command::new("cargo")
                .args(["metadata", "--format-version", "1"])
                .current_dir(&cdir)
                .output()
            && out.status.success()
        {
            let text = String::from_utf8_lossy(&out.stdout);
            if let Some(lib_rs) = find_crate_lib_in_cargo_metadata(&text, &want_norm) {
                return Ok(lib_rs);
            }
        }
    }

    // 2. Fallback: scan `$CARGO_HOME/registry/src/*/<crate>-*/src/lib.rs`
    let cargo_home = std::env::var("CARGO_HOME")
        .map(PathBuf::from)
        .ok()
        .or_else(|| std::env::var("HOME").ok().map(|h| PathBuf::from(h).join(".cargo")));
    if let Some(ch) = cargo_home {
        let reg_src = ch.join("registry").join("src");
        if let Ok(indices) = fs::read_dir(&reg_src) {
            let mut candidates: Vec<PathBuf> = Vec::new();
            for idx_dir in indices.flatten().map(|e| e.path()).filter(|p| p.is_dir()) {
                if let Ok(crates) = fs::read_dir(&idx_dir) {
                    for cdir in crates.flatten().map(|e| e.path()).filter(|p| p.is_dir()) {
                        let Some(dir_name) = cdir.file_name().and_then(|n| n.to_str()) else {
                            continue;
                        };
                        if let Some((cname, _ver)) = dir_name.rsplit_once('-')
                            && cname.replace('-', "_") == want_norm
                        {
                            let lib_rs = cdir.join("src").join("lib.rs");
                            if lib_rs.is_file() {
                                candidates.push(lib_rs);
                            }
                        }
                    }
                }
            }
            candidates.sort();
            if let Some(latest) = candidates.pop() {
                return Ok(fs::canonicalize(&latest).unwrap_or(latest));
            }
        }
    }

    Err(format!(
        "Could not find Rust source crate '{}' in Cargo workspace or Cargo registry cache",
        pkg_name
    ))
}

fn find_crate_lib_in_cargo_metadata(metadata_json: &str, want_norm: &str) -> Option<PathBuf> {
    let mut search_from = 0usize;
    let marker = "\"manifest_path\":\"";
    while let Some(rel) = metadata_json[search_from..].find(marker) {
        let pos = search_from + rel;
        let window_start = pos.saturating_sub(250);
        let prefix = &metadata_json[window_start..pos];
        if let Some(name_rel) = prefix.rfind("\"name\":\"") {
            let name_rest = &prefix[name_rel + "\"name\":\"".len()..];
            if let Some(end_q) = name_rest.find('"') {
                let cname = &name_rest[..end_q];
                if cname.replace('-', "_") == want_norm {
                    let path_rest = &metadata_json[pos + marker.len()..];
                    if let Some(pq) = path_rest.find('"') {
                        let manifest = path_rest[..pq].replace("\\\\", "\\");
                        let manifest_path = PathBuf::from(manifest);
                        if let Some(pkg_dir) = manifest_path.parent() {
                            let lib_rs = pkg_dir.join("src").join("lib.rs");
                            if lib_rs.is_file() {
                                return Some(fs::canonicalize(&lib_rs).unwrap_or(lib_rs));
                            }
                        }
                    }
                }
            }
        }
        search_from = pos + marker.len();
    }
    None
}

fn resolve_existing_file(candidate: &Path, overlays: &HashMap<PathBuf, String>) -> Option<PathBuf> {
    if overlays.contains_key(candidate) {
        return Some(candidate.to_path_buf());
    }
    if let Ok(canon) = fs::canonicalize(candidate) {
        if overlays.contains_key(&canon) || canon.is_file() {
            return Some(canon);
        }
    }
    None
}

fn read_file_or_overlay(
    path: &Path,
    overlays: &HashMap<PathBuf, String>,
) -> Result<String, std::io::Error> {
    if let Some(s) = overlays.get(path) {
        return Ok(s.clone());
    }
    fs::read_to_string(path)
}

fn probe_extensionless_native_files(
    parent_dir: &Path,
    raw: &str,
    overlays: &HashMap<PathBuf, String>,
) -> Vec<(Target, PathBuf)> {
    let mut matches = Vec::new();
    if let Some(ts_path) = resolve_ts_candidate(parent_dir, raw, overlays) {
        matches.push((Target::TypeScript, ts_path));
    }
    if let Some(go_path) = resolve_go_candidate(parent_dir, raw, overlays) {
        matches.push((Target::Go, go_path));
    }
    if let Some(rs_path) = resolve_rust_candidate(parent_dir, raw, overlays) {
        matches.push((Target::Rust, rs_path));
    }
    matches
}

fn resolve_ts_candidate(
    parent_dir: &Path,
    raw: &str,
    overlays: &HashMap<PathBuf, String>,
) -> Option<PathBuf> {
    let base = parent_dir.join(raw);
    if let Some(found) = resolve_existing_file(&base, overlays) {
        return Some(found);
    }
    // TypeScript NodeNext convention: `./foo.js` -> `./foo.ts` / `./foo.tsx`
    if let Some(ext) = base.extension().and_then(|e| e.to_str()) {
        let alts: &[&str] = match ext {
            "js" => &["ts", "tsx"],
            "mjs" => &["mts"],
            "cjs" => &["cts"],
            _ => &[],
        };
        for alt in alts {
            let mut c = base.clone();
            c.set_extension(alt);
            if let Some(found) = resolve_existing_file(&c, overlays) {
                return Some(found);
            }
        }
        return None;
    }
    for ext in ["ts", "tsx", "mts", "cts", "js", "mjs", "cjs"] {
        let mut c = base.clone();
        c.set_extension(ext);
        if let Some(found) = resolve_existing_file(&c, overlays) {
            return Some(found);
        }
    }
    for idx in ["index.ts", "index.tsx", "index.mts", "index.js", "index.mjs"] {
        let c = base.join(idx);
        if let Some(found) = resolve_existing_file(&c, overlays) {
            return Some(found);
        }
    }
    None
}

fn resolve_go_candidate(
    parent_dir: &Path,
    raw: &str,
    overlays: &HashMap<PathBuf, String>,
) -> Option<PathBuf> {
    let base = parent_dir.join(raw);
    if let Some(found) = resolve_existing_file(&base, overlays) {
        if found.extension().and_then(|e| e.to_str()) == Some("go") {
            return Some(found);
        }
    }
    if base.extension().is_none() {
        let mut c = base.clone();
        c.set_extension("go");
        if let Some(found) = resolve_existing_file(&c, overlays) {
            return Some(found);
        }
        // Local Go package directory containing `.go` files
        if base.is_dir()
            && let Ok(canon_dir) = fs::canonicalize(&base)
            && dir_has_go_files(&canon_dir)
        {
            return Some(canon_dir);
        }
    }
    None
}

fn dir_has_go_files(dir: &Path) -> bool {
    let Ok(entries) = fs::read_dir(dir) else {
        return false;
    };
    entries.flatten().any(|e| {
        let p = e.path();
        p.is_file()
            && p.extension().and_then(|ext| ext.to_str()) == Some("go")
            && !p
                .file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.ends_with("_test.go"))
    })
}

fn resolve_rust_candidate(
    parent_dir: &Path,
    raw: &str,
    overlays: &HashMap<PathBuf, String>,
) -> Option<PathBuf> {
    let base = parent_dir.join(raw);
    if let Some(found) = resolve_existing_file(&base, overlays) {
        if found.extension().and_then(|e| e.to_str()) == Some("rs") {
            return Some(found);
        }
    }
    if base.extension().is_none() {
        let mut c = base.clone();
        c.set_extension("rs");
        if let Some(found) = resolve_existing_file(&c, overlays) {
            return Some(found);
        }
        let mod_rs = base.join("mod.rs");
        if let Some(found) = resolve_existing_file(&mod_rs, overlays) {
            return Some(found);
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn resolve_local_native_imports(
    root_dir: &Path,
    entry_canonical: &Path,
    config: &ProjectConfig,
    overlays: &HashMap<PathBuf, String>,
    modules: &mut [LoadedModule],
    entry_module_index: usize,
    local_native_files: &mut Vec<LocalNativeFile>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let canonical_root = fs::canonicalize(root_dir).unwrap_or_else(|_| root_dir.to_path_buf());
    let src_dir = canonical_root.join("src");
    let ts_source_root = if src_dir.is_dir() && entry_canonical.starts_with(&src_dir) {
        src_dir
    } else {
        canonical_root.clone()
    };

    let has_main = modules[entry_module_index]
        .module
        .functions
        .iter()
        .any(|f| f.name == "main");

    let mut reserved_ts_paths: HashSet<PathBuf> = HashSet::new();
    reserved_ts_paths.insert(PathBuf::from("src/_clarity_runtime.ts"));
    let mut used_go_subpkgs: HashSet<String> = HashSet::new();
    used_go_subpkgs.insert("clarityrt".to_string());
    let mut used_rust_mods: HashSet<String> = HashSet::new();
    used_rust_mods.insert("clarity_runtime".to_string());
    used_rust_mods.insert("main".to_string());
    used_rust_mods.insert("lib".to_string());

    for (idx, m) in modules.iter().enumerate() {
        let is_entry = idx == entry_module_index;
        let ts_out = if is_entry && has_main {
            PathBuf::from("src/main.ts")
        } else {
            PathBuf::from(format!("src/{}.ts", m.module.name))
        };
        reserved_ts_paths.insert(ts_out);
        used_go_subpkgs.insert(m.module.name.clone());
        used_rust_mods.insert(m.module.name.clone());
    }

    let mut staged_ts: HashMap<PathBuf, PathBuf> = HashMap::new();
    let mut staged_go_dirs: HashMap<(PathBuf, String), String> = HashMap::new();
    let mut staged_rust: HashMap<PathBuf, String> = HashMap::new();
    let mut staged_dedup: HashSet<(Target, PathBuf)> = HashSet::new();

    for m_idx in 0..modules.len() {
        let mod_path = modules[m_idx].path.clone();
        let parent_dir = mod_path.parent().unwrap_or_else(|| Path::new(".")).to_path_buf();
        let exts = modules[m_idx].module.externals.clone();

        for ext in exts {
            if !is_local_native_path(&ext.package) {
                continue;
            }
            if modules[m_idx].resolved_native_imports.contains_key(&ext.package) {
                continue;
            }
            match ext.target {
                Target::TypeScript => {
                    let Some(canon) = resolve_ts_candidate(&parent_dir, &ext.package, overlays)
                    else {
                        diagnostics.push(Diagnostic::error(
                            "E202",
                            format!(
                                "Could not resolve local TypeScript file '{}' from '{}'",
                                ext.package,
                                mod_path.display()
                            ),
                            ext.span,
                        ));
                        continue;
                    };
                    let staged = stage_ts_recursive(
                        &canon,
                        ext.span,
                        &ts_source_root,
                        &canonical_root,
                        &reserved_ts_paths,
                        overlays,
                        &mut staged_ts,
                        &mut staged_dedup,
                        local_native_files,
                        diagnostics,
                    );
                    if let Some(staged_path) = staged {
                        let emitted = ts_emitted_specifier_from_src(&staged_path);
                        modules[m_idx].resolved_native_imports.insert(
                            ext.package.clone(),
                            ResolvedNativeImport {
                                target: Target::TypeScript,
                                source_path: canon,
                                emitted_specifier: emitted,
                                go_same_package_main: false,
                            },
                        );
                    }
                }
                Target::Go => {
                    let Some(canon) = resolve_go_candidate(&parent_dir, &ext.package, overlays)
                    else {
                        diagnostics.push(Diagnostic::error(
                            "E202",
                            format!(
                                "Could not resolve local Go file or package '{}' from '{}'",
                                ext.package,
                                mod_path.display()
                            ),
                            ext.span,
                        ));
                        continue;
                    };
                    let is_namespace = matches!(
                        ext.import_kind,
                        ExternalImportKind::Namespace { .. }
                    );
                    if let Some(resolved) = stage_go_local_target(
                        &canon,
                        ext.span,
                        m_idx == entry_module_index,
                        has_main,
                        is_namespace,
                        config,
                        overlays,
                        &mut staged_go_dirs,
                        &mut used_go_subpkgs,
                        &mut staged_dedup,
                        local_native_files,
                        diagnostics,
                    ) {
                        modules[m_idx]
                            .resolved_native_imports
                            .insert(ext.package.clone(), resolved);
                    }
                }
                Target::Rust => {
                    let Some(canon) = resolve_rust_candidate(&parent_dir, &ext.package, overlays)
                    else {
                        diagnostics.push(Diagnostic::error(
                            "E202",
                            format!(
                                "Could not resolve local Rust file '{}' from '{}'",
                                ext.package,
                                mod_path.display()
                            ),
                            ext.span,
                        ));
                        continue;
                    };
                    if let Some(mod_ident) = stage_rust_local_module(
                        &canon,
                        ext.span,
                        overlays,
                        &mut staged_rust,
                        &mut used_rust_mods,
                        &mut staged_dedup,
                        local_native_files,
                        diagnostics,
                    ) {
                        modules[m_idx].resolved_native_imports.insert(
                            ext.package.clone(),
                            ResolvedNativeImport {
                                target: Target::Rust,
                                source_path: canon,
                                emitted_specifier: format!("crate::{}", mod_ident),
                                go_same_package_main: false,
                            },
                        );
                    }
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn stage_ts_recursive(
    canon: &Path,
    span: Span,
    ts_source_root: &Path,
    canonical_root: &Path,
    reserved_ts_paths: &HashSet<PathBuf>,
    overlays: &HashMap<PathBuf, String>,
    staged_ts: &mut HashMap<PathBuf, PathBuf>,
    staged_dedup: &mut HashSet<(Target, PathBuf)>,
    local_native_files: &mut Vec<LocalNativeFile>,
    diagnostics: &mut Vec<Diagnostic>,
) -> Option<PathBuf> {
    if let Some(existing) = staged_ts.get(canon) {
        return Some(existing.clone());
    }
    let content = match read_file_or_overlay(canon, overlays) {
        Ok(s) => s,
        Err(err) => {
            diagnostics.push(Diagnostic::error(
                "E202",
                format!("Could not read local TypeScript file '{}': {}", canon.display(), err),
                span,
            ));
            return None;
        }
    };
    let staged_path = compute_ts_staged_path(canon, ts_source_root, canonical_root, reserved_ts_paths);
    staged_ts.insert(canon.to_path_buf(), staged_path.clone());
    if staged_dedup.insert((Target::TypeScript, staged_path.clone())) {
        local_native_files.push(LocalNativeFile {
            target: Target::TypeScript,
            source_path: canon.to_path_buf(),
            staged_path: staged_path.clone(),
            content: content.clone(),
            rust_root_mod: None,
            go_import_path: None,
        });
    }

    // Stage transitive relative imports inside the real TypeScript/JS file so tsc/node find them.
    let parent = canon.parent().unwrap_or_else(|| Path::new("."));
    for rel_spec in extract_ts_relative_imports(&content) {
        if let Some(dep_canon) = resolve_ts_candidate(parent, &rel_spec, overlays) {
            let _ = stage_ts_recursive(
                &dep_canon,
                span,
                ts_source_root,
                canonical_root,
                reserved_ts_paths,
                overlays,
                staged_ts,
                staged_dedup,
                local_native_files,
                diagnostics,
            );
        }
    }
    Some(staged_path)
}

fn compute_ts_staged_path(
    canon: &Path,
    ts_source_root: &Path,
    canonical_root: &Path,
    reserved_ts_paths: &HashSet<PathBuf>,
) -> PathBuf {
    if let Ok(rel) = canon.strip_prefix(ts_source_root) {
        let candidate = PathBuf::from("src").join(rel);
        if !reserved_ts_paths.contains(&candidate) {
            return candidate;
        }
        return PathBuf::from("src/_native").join(rel);
    }
    if let Ok(rel) = canon.strip_prefix(canonical_root) {
        return PathBuf::from("src/_native").join(rel);
    }
    let fname = canon
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("native.ts");
    let hash = fnv1a_short(&canon.to_string_lossy());
    PathBuf::from("src/_native").join(hash).join(fname)
}

fn ts_emitted_specifier_from_src(staged_path: &Path) -> String {
    let rel = staged_path.strip_prefix("src").unwrap_or(staged_path);
    let mut s = rel.to_string_lossy().replace('\\', "/");
    if let Some(stem) = s.strip_suffix(".tsx") {
        s = format!("{}.js", stem);
    } else if let Some(stem) = s.strip_suffix(".ts") {
        s = format!("{}.js", stem);
    } else if let Some(stem) = s.strip_suffix(".mts") {
        s = format!("{}.mjs", stem);
    } else if let Some(stem) = s.strip_suffix(".cts") {
        s = format!("{}.cjs", stem);
    }
    if s.starts_with("./") || s.starts_with("../") {
        s
    } else {
        format!("./{}", s)
    }
}

fn extract_ts_relative_imports(source: &str) -> Vec<String> {
    let mut out = Vec::new();
    let bytes = source.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'/') {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'*') {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(bytes.len());
            continue;
        }
        let rest = &source[i..];
        let matched_kw = if rest.starts_with("from")
            && (i == 0 || !bytes[i - 1].is_ascii_alphanumeric())
            && bytes.get(i + 4).is_some_and(|b| b.is_ascii_whitespace())
        {
            Some(4usize)
        } else if rest.starts_with("import")
            && (i == 0 || !bytes[i - 1].is_ascii_alphanumeric())
            && bytes.get(i + 6).is_some_and(|b| b.is_ascii_whitespace())
        {
            Some(6usize)
        } else {
            None
        };
        if let Some(kw_len) = matched_kw {
            let mut j = i + kw_len;
            while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            if let Some(&q) = bytes.get(j)
                && (q == b'"' || q == b'\'')
            {
                let start = j + 1;
                let mut k = start;
                while k < bytes.len() && bytes[k] != q {
                    if bytes[k] == b'\\' && k + 1 < bytes.len() {
                        k += 2;
                        continue;
                    }
                    k += 1;
                }
                if k < bytes.len() {
                    let spec = &source[start..k];
                    if spec.starts_with("./") || spec.starts_with("../") {
                        out.push(spec.to_string());
                    }
                    i = k + 1;
                    continue;
                }
            }
        }
        i += 1;
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn stage_go_local_target(
    canon: &Path,
    span: Span,
    is_entry_module: bool,
    project_has_main: bool,
    is_namespace_import: bool,
    config: &ProjectConfig,
    overlays: &HashMap<PathBuf, String>,
    staged_go_dirs: &mut HashMap<(PathBuf, String), String>,
    used_go_subpkgs: &mut HashSet<String>,
    staged_dedup: &mut HashSet<(Target, PathBuf)>,
    local_native_files: &mut Vec<LocalNativeFile>,
    diagnostics: &mut Vec<Diagnostic>,
) -> Option<ResolvedNativeImport> {
    let (pkg_dir, primary_file) = if canon.is_dir() {
        let mut first_go = None;
        if let Ok(entries) = fs::read_dir(canon) {
            let mut go_files: Vec<PathBuf> = entries
                .flatten()
                .map(|e| e.path())
                .filter(|p| {
                    p.is_file()
                        && p.extension().and_then(|e| e.to_str()) == Some("go")
                        && !p
                            .file_name()
                            .and_then(|n| n.to_str())
                            .is_some_and(|n| n.ends_with("_test.go"))
                })
                .collect();
            go_files.sort();
            first_go = go_files.into_iter().next();
        }
        let Some(first) = first_go else {
            diagnostics.push(Diagnostic::error(
                "E202",
                format!("No non-test .go files found in '{}'", canon.display()),
                span,
            ));
            return None;
        };
        (canon.to_path_buf(), first)
    } else {
        let dir = canon.parent().unwrap_or_else(|| Path::new(".")).to_path_buf();
        (dir, canon.to_path_buf())
    };

    let primary_content = match read_file_or_overlay(&primary_file, overlays) {
        Ok(s) => s,
        Err(err) => {
            diagnostics.push(Diagnostic::error(
                "E202",
                format!("Could not read local Go file '{}': {}", primary_file.display(), err),
                span,
            ));
            return None;
        }
    };
    let Some(go_pkg) = extract_go_package_name(&primary_content) else {
        diagnostics.push(Diagnostic::error(
            "E202",
            format!("Could not find a `package <name>` declaration in '{}'", primary_file.display()),
            span,
        ));
        return None;
    };

    if go_pkg == "main" {
        if !is_entry_module || !project_has_main || is_namespace_import {
            diagnostics.push(
                Diagnostic::error(
                    "E202",
                    format!(
                        "Go file '{}' declares `package main`, which cannot be imported as a namespace or from a non-main module",
                        primary_file.display()
                    ),
                    span,
                )
                .with_hint("Change `package main` in the Go file to a library package name (for example `package helper`)"),
            );
            return None;
        }
        let orig_fname = primary_file
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("native_helper.go");
        let staged_fname = if orig_fname == "main.go" {
            "native_main.go".to_string()
        } else {
            orig_fname.to_string()
        };
        let staged_path = PathBuf::from(staged_fname);
        if staged_dedup.insert((Target::Go, staged_path.clone())) {
            local_native_files.push(LocalNativeFile {
                target: Target::Go,
                source_path: primary_file.clone(),
                staged_path,
                content: primary_content,
                rust_root_mod: None,
                go_import_path: None,
            });
        }
        return Some(ResolvedNativeImport {
            target: Target::Go,
            source_path: primary_file,
            emitted_specifier: String::new(),
            go_same_package_main: true,
        });
    }

    let dir_key = (pkg_dir.clone(), go_pkg.clone());
    if let Some(existing_import) = staged_go_dirs.get(&dir_key) {
        return Some(ResolvedNativeImport {
            target: Target::Go,
            source_path: primary_file,
            emitted_specifier: existing_import.clone(),
            go_same_package_main: false,
        });
    }

    let base_subpkg = sanitize_snake(&go_pkg);
    let subpkg = pick_unique_ident(&base_subpkg, "native", used_go_subpkgs);
    let go_import_path = format!("{}/{}", config.go_module, subpkg);
    staged_go_dirs.insert(dir_key, go_import_path.clone());

    // Stage the imported Go file plus any sibling non-test `.go` files in the same directory
    // that belong to the same Go package.
    let mut pkg_files: Vec<(PathBuf, String)> = vec![(primary_file.clone(), primary_content)];
    if let Ok(entries) = fs::read_dir(&pkg_dir) {
        let mut siblings: Vec<PathBuf> = entries
            .flatten()
            .map(|e| e.path())
            .filter(|p| {
                p.is_file()
                    && p.extension().and_then(|e| e.to_str()) == Some("go")
                    && !p
                        .file_name()
                        .and_then(|n| n.to_str())
                        .is_some_and(|n| n.ends_with("_test.go"))
            })
            .collect();
        siblings.sort();
        for sib in siblings {
            let sib_canon = fs::canonicalize(&sib).unwrap_or(sib);
            if sib_canon == primary_file {
                continue;
            }
            if let Ok(text) = read_file_or_overlay(&sib_canon, overlays)
                && extract_go_package_name(&text).as_deref() == Some(go_pkg.as_str())
            {
                pkg_files.push((sib_canon, text));
            }
        }
    }

    for (src_path, text) in pkg_files {
        let fname = src_path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("native.go");
        let staged_path = PathBuf::from(&subpkg).join(fname);
        if staged_dedup.insert((Target::Go, staged_path.clone())) {
            local_native_files.push(LocalNativeFile {
                target: Target::Go,
                source_path: src_path,
                staged_path,
                content: text,
                rust_root_mod: None,
                go_import_path: Some(go_import_path.clone()),
            });
        }
    }

    Some(ResolvedNativeImport {
        target: Target::Go,
        source_path: primary_file,
        emitted_specifier: go_import_path,
        go_same_package_main: false,
    })
}

fn extract_go_package_name(source: &str) -> Option<String> {
    let bytes = source.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if bytes.get(i) == Some(&b'/') && bytes.get(i + 1) == Some(&b'/') {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if bytes.get(i) == Some(&b'/') && bytes.get(i + 1) == Some(&b'*') {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(bytes.len());
            continue;
        }
        let rest = &source[i..];
        if let Some(after_pkg) = rest.strip_prefix("package")
            && after_pkg.chars().next().is_some_and(|c| c.is_whitespace())
        {
            let name: String = after_pkg
                .trim_start()
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                .collect();
            if !name.is_empty() {
                return Some(name);
            }
        }
        // Skip to next line
        while i < bytes.len() && bytes[i] != b'\n' {
            i += 1;
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn stage_rust_local_module(
    canon: &Path,
    span: Span,
    overlays: &HashMap<PathBuf, String>,
    staged_rust: &mut HashMap<PathBuf, String>,
    used_rust_mods: &mut HashSet<String>,
    staged_dedup: &mut HashSet<(Target, PathBuf)>,
    local_native_files: &mut Vec<LocalNativeFile>,
    diagnostics: &mut Vec<Diagnostic>,
) -> Option<String> {
    if let Some(existing) = staged_rust.get(canon) {
        return Some(existing.clone());
    }
    let content = match read_file_or_overlay(canon, overlays) {
        Ok(s) => s,
        Err(err) => {
            diagnostics.push(Diagnostic::error(
                "E202",
                format!("Could not read local Rust file '{}': {}", canon.display(), err),
                span,
            ));
            return None;
        }
    };
    let stem = if canon.file_name().and_then(|n| n.to_str()) == Some("mod.rs") {
        canon
            .parent()
            .and_then(|p| p.file_name())
            .and_then(|n| n.to_str())
            .unwrap_or("native_mod")
    } else {
        canon
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("native_mod")
    };
    let base_ident = sanitize_snake(stem);
    let mod_ident = pick_unique_ident(&base_ident, "native", used_rust_mods);
    let staged_path = PathBuf::from(format!("src/{}.rs", mod_ident));
    staged_rust.insert(canon.to_path_buf(), mod_ident.clone());
    if staged_dedup.insert((Target::Rust, staged_path.clone())) {
        local_native_files.push(LocalNativeFile {
            target: Target::Rust,
            source_path: canon.to_path_buf(),
            staged_path,
            content: content.clone(),
            rust_root_mod: Some(mod_ident.clone()),
            go_import_path: None,
        });
    }

    // Recursively stage any child `mod <name>;` files declared inside this Rust module.
    let mut visited_children = HashSet::new();
    visited_children.insert(canon.to_path_buf());
    stage_rust_child_mods(
        canon,
        &content,
        &PathBuf::from("src").join(&mod_ident),
        span,
        overlays,
        &mut visited_children,
        staged_dedup,
        local_native_files,
        diagnostics,
    );

    Some(mod_ident)
}

#[allow(clippy::too_many_arguments)]
fn stage_rust_child_mods(
    parent_file: &Path,
    parent_content: &str,
    staged_child_dir: &Path,
    span: Span,
    overlays: &HashMap<PathBuf, String>,
    visited: &mut HashSet<PathBuf>,
    staged_dedup: &mut HashSet<(Target, PathBuf)>,
    local_native_files: &mut Vec<LocalNativeFile>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let parent_dir = parent_file.parent().unwrap_or_else(|| Path::new("."));
    let is_mod_rs = parent_file.file_name().and_then(|n| n.to_str()) == Some("mod.rs");
    let stem_dir = parent_file
        .file_stem()
        .and_then(|s| s.to_str())
        .map(|s| parent_dir.join(s));

    for child in extract_rust_child_mods(parent_content) {
        let mut search_bases = Vec::new();
        if is_mod_rs {
            search_bases.push(parent_dir.to_path_buf());
        } else {
            if let Some(ref sd) = stem_dir {
                search_bases.push(sd.clone());
            }
            search_bases.push(parent_dir.to_path_buf());
        }

        let mut found = None;
        for base in &search_bases {
            let direct = base.join(format!("{}.rs", child));
            if let Some(c) = resolve_existing_file(&direct, overlays) {
                found = Some(c);
                break;
            }
            let nested = base.join(&child).join("mod.rs");
            if let Some(c) = resolve_existing_file(&nested, overlays) {
                found = Some(c);
                break;
            }
        }

        let Some(child_canon) = found else {
            continue;
        };
        if !visited.insert(child_canon.clone()) {
            continue;
        }
        let Ok(child_content) = read_file_or_overlay(&child_canon, overlays) else {
            continue;
        };
        let child_staged = staged_child_dir.join(format!("{}.rs", child));
        if staged_dedup.insert((Target::Rust, child_staged.clone())) {
            local_native_files.push(LocalNativeFile {
                target: Target::Rust,
                source_path: child_canon.clone(),
                staged_path: child_staged,
                content: child_content.clone(),
                rust_root_mod: None,
                go_import_path: None,
            });
        }
        stage_rust_child_mods(
            &child_canon,
            &child_content,
            &staged_child_dir.join(&child),
            span,
            overlays,
            visited,
            staged_dedup,
            local_native_files,
            diagnostics,
        );
    }
}

fn extract_rust_child_mods(source: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut brace_depth = 0usize;
    let mut in_block_comment = false;
    for raw_line in source.lines() {
        let mut line = raw_line;
        if in_block_comment {
            if let Some(end) = line.find("*/") {
                line = &line[end + 2..];
                in_block_comment = false;
            } else {
                continue;
            }
        }
        if let Some(start) = line.find("/*") {
            if let Some(end) = line[start + 2..].find("*/") {
                let before = &line[..start];
                let after = &line[start + 2 + end + 2..];
                if brace_depth == 0 {
                    if let Some(name) = parse_rust_mod_decl_line(&format!("{}{}", before, after)) {
                        out.push(name);
                    }
                }
                for ch in before.chars().chain(after.chars()) {
                    if ch == '{' {
                        brace_depth += 1;
                    } else if ch == '}' {
                        brace_depth = brace_depth.saturating_sub(1);
                    }
                }
                continue;
            } else {
                line = &line[..start];
                in_block_comment = true;
            }
        }
        let code = line.split("//").next().unwrap_or("").trim();
        if brace_depth == 0
            && let Some(name) = parse_rust_mod_decl_line(code)
        {
            out.push(name);
        }
        for ch in code.chars() {
            if ch == '{' {
                brace_depth += 1;
            } else if ch == '}' {
                brace_depth = brace_depth.saturating_sub(1);
            }
        }
    }
    out
}

fn parse_rust_mod_decl_line(code: &str) -> Option<String> {
    let mut rest = code.trim();
    if let Some(after_pub) = rest.strip_prefix("pub") {
        let next = after_pub.trim_start();
        if let Some(after_lp) = next.strip_prefix('(') {
            let rp = after_lp.find(')')?;
            rest = after_lp[rp + 1..].trim_start();
        } else if after_pub.chars().next().is_some_and(|c| c.is_whitespace()) {
            rest = next;
        }
    }
    let after_mod = rest.strip_prefix("mod ")?.trim_start();
    let semi_trimmed = after_mod.strip_suffix(';')?.trim();
    if !semi_trimmed.is_empty()
        && semi_trimmed
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        Some(semi_trimmed.to_string())
    } else {
        None
    }
}

fn pick_unique_ident(base: &str, prefix: &str, used: &mut HashSet<String>) -> String {
    if used.insert(base.to_string()) {
        return base.to_string();
    }
    let prefixed = format!("{}_{}", prefix, base);
    if used.insert(prefixed.clone()) {
        return prefixed;
    }
    let mut n = 2usize;
    loop {
        let candidate = format!("{}_{}_{}", prefix, base, n);
        if used.insert(candidate.clone()) {
            return candidate;
        }
        n += 1;
    }
}

fn fnv1a_short(input: &str) -> String {
    let mut hash: u64 = 0xcbf29ce484222325;
    for b in input.as_bytes() {
        hash ^= *b as u64;
        hash = hash.wrapping_mul(0x100000001b3);
    }
    format!("{:08x}", (hash as u32))
}

fn resolve_config(input_path: &Path) -> Result<(PathBuf, ProjectConfig), Diagnostic> {
    if input_path.is_dir() {
        let manifest_path = input_path.join("clarity.toml");
        if manifest_path.exists() {
            return parse_manifest(&manifest_path);
        }
        let default_entry = PathBuf::from("src/main.clarity");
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
        ProjectConfig::default_for_name(name, PathBuf::from(input_path.file_name().unwrap_or_default())),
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
            "transpile" | "transpile.wasm" | "wasm" if matches!(key.as_str(), "wasm" | "packages") => {
                let items = parse_toml_string_array(raw_val).ok_or_else(|| {
                    Diagnostic::global(
                        "E200",
                        format!(
                            "Expected string array (e.g. [\"go:github.com/gosimple/slug\"]) for '{}' on line {} in '{}'",
                            key,
                            idx + 1,
                            manifest_path.display()
                        ),
                    )
                })?;
                for item in items {
                    if !cfg.wasm_packages.contains(&item) {
                        cfg.wasm_packages.push(item);
                    }
                }
            }
            "transpile" | "transpile.native" | "native" if matches!(key.as_str(), "native" | "packages") => {
                let items = parse_toml_string_array(raw_val).ok_or_else(|| {
                    Diagnostic::global(
                        "E200",
                        format!(
                            "Expected string array (e.g. [\"rust:slug\", \"ts:my-crypto\"]) for '{}' on line {} in '{}'",
                            key,
                            idx + 1,
                            manifest_path.display()
                        ),
                    )
                })?;
                for item in items {
                    if !cfg.native_packages.contains(&item) {
                        cfg.native_packages.push(item);
                    }
                }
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

fn parse_toml_string_array(raw: &str) -> Option<Vec<String>> {
    let t = raw.trim();
    if !t.starts_with('[') || !t.ends_with(']') {
        return None;
    }
    let inner = t[1..t.len() - 1].trim();
    if inner.is_empty() {
        return Some(Vec::new());
    }
    let mut out = Vec::new();
    for part in split_top_level(inner, ',') {
        let p = part.trim();
        if p.is_empty() {
            continue;
        }
        out.push(parse_toml_string(p)?);
    }
    Some(out)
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
