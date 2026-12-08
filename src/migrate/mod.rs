//! Migrate existing TypeScript, Go, and Rust codebases to Clarity.

pub mod common;
pub mod go;
pub mod naming;
pub mod rust;
pub mod typescript;

use std::collections::BTreeMap;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use crate::ast::Target;
use crate::project::{RustDepSpec, sanitize_kebab, sanitize_snake};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SourceLanguage {
    TypeScript,
    Go,
    Rust,
}

impl SourceLanguage {
    pub fn parse_name(raw: &str) -> Option<Self> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "ts" | "typescript" => Some(Self::TypeScript),
            "go" | "golang" => Some(Self::Go),
            "rs" | "rust" => Some(Self::Rust),
            _ => None,
        }
    }

    pub fn as_str(&self) -> &'static str {
        match self {
            Self::TypeScript => "typescript",
            Self::Go => "go",
            Self::Rust => "rust",
        }
    }

    pub fn target(&self) -> Target {
        match self {
            Self::TypeScript => Target::TypeScript,
            Self::Go => Target::Go,
            Self::Rust => Target::Rust,
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct MigrateOptions {
    /// Source language override (`None` = auto-detect from manifest/files).
    pub from: Option<SourceLanguage>,
    /// Optional entry file relative to source root (or absolute path).
    pub entry: Option<PathBuf>,
    /// Do not write files to disk.
    pub dry_run: bool,
    /// Run Clarity's type checker on the migrated project.
    pub verify: bool,
    /// Write `MIGRATION_REPORT.md` into the output directory.
    pub write_report: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MigrationWarning {
    pub source_path: PathBuf,
    pub line: usize,
    pub message: String,
}

#[derive(Debug, Clone)]
pub struct MigratedSource {
    pub clarity_code: String,
    pub warnings: Vec<(usize, String)>,
    pub has_main: bool,
    pub exported_symbols: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct MigratedFile {
    pub source_path: PathBuf,
    pub target_path: PathBuf,
    pub content: String,
    pub warnings: Vec<MigrationWarning>,
    pub has_main: bool,
}

#[derive(Debug, Clone)]
pub struct MigrationResult {
    pub language: SourceLanguage,
    pub project_name: String,
    pub version: String,
    pub entry_clarity_path: PathBuf,
    pub manifest: String,
    pub files: Vec<MigratedFile>,
    pub skipped_files: Vec<(PathBuf, String)>,
    pub warnings: Vec<MigrationWarning>,
}

impl MigrationResult {
    pub fn write_to_dir(&self, out_dir: &Path, write_report: bool) -> io::Result<()> {
        fs::create_dir_all(out_dir)?;
        fs::write(out_dir.join("clarity.toml"), &self.manifest)?;
        for file in &self.files {
            let full = out_dir.join(&file.target_path);
            if let Some(parent) = full.parent() {
                fs::create_dir_all(parent)?;
            }
            fs::write(full, &file.content)?;
        }
        if write_report {
            fs::write(out_dir.join("MIGRATION_REPORT.md"), self.render_report())?;
        }
        Ok(())
    }

    pub fn render_report(&self) -> String {
        let mut out = String::new();
        out.push_str(&format!("# Clarity Migration Report: `{}`\n\n", self.project_name));
        out.push_str(&format!("- **Source language**: {}\n", self.language.as_str()));
        out.push_str(&format!(
            "- **Entry module**: `{}`\n",
            self.entry_clarity_path.display()
        ));
        out.push_str(&format!("- **Migrated files**: {}\n", self.files.len()));
        out.push_str(&format!("- **Warnings / TODOs**: {}\n\n", self.warnings.len()));

        out.push_str("## Files Converted\n\n");
        out.push_str("| Source | Clarity Target | Warnings |\n");
        out.push_str("|---|---|---|\n");
        for f in &self.files {
            out.push_str(&format!(
                "| `{}` | `{}` | {} |\n",
                f.source_path.display(),
                f.target_path.display(),
                f.warnings.len()
            ));
        }

        if !self.skipped_files.is_empty() {
            out.push_str("\n## Skipped Files\n\n");
            for (path, reason) in &self.skipped_files {
                out.push_str(&format!("- `{}` — {}\n", path.display(), reason));
            }
        }

        if !self.warnings.is_empty() {
            out.push_str("\n## Items Needing Manual Review\n\n");
            for w in &self.warnings {
                out.push_str(&format!(
                    "- `{}:{}` — {}\n",
                    w.source_path.display(),
                    w.line,
                    w.message
                ));
            }
        }

        out.push_str("\n## Next Steps\n\n");
        out.push_str(&format!(
            "1. Review any `TODO(clarity-migrate)` comments in the generated `.clarity` files.\n\
             2. Run `clarity check . --target {}` to verify Clarity and host compiler types.\n\
             3. Run `clarity build . --target all --out ./build` to compile to TypeScript, Go, and Rust.\n",
            self.language.target().as_str()
        ));
        out
    }
}

/// Migrates a single source string of `language` into Clarity source code.
pub fn migrate_source(language: SourceLanguage, source: &str) -> MigratedSource {
    let mut res = match language {
        SourceLanguage::TypeScript => typescript::migrate_typescript_source(source),
        SourceLanguage::Go => go::migrate_go_source(source, None),
        SourceLanguage::Rust => rust::migrate_rust_source(source),
    };
    res.clarity_code = common::format_clarity_code(&res.clarity_code);
    res
}

/// Detects the primary source language of a file or project directory.
pub fn detect_language(path: &Path) -> Result<SourceLanguage, String> {
    if !path.exists() {
        return Err(format!("Source path '{}' does not exist.", path.display()));
    }
    if path.is_file() {
        return language_from_extension(path).ok_or_else(|| {
            format!(
                "Could not detect source language for '{}'. Expected a .ts, .go, or .rs file (or pass --from ts|go|rust).",
                path.display()
            )
        });
    }

    // Check native manifests first.
    let has_ts_manifest = path.join("package.json").exists() || path.join("tsconfig.json").exists();
    let has_go_manifest = path.join("go.mod").exists();
    let has_rust_manifest = path.join("Cargo.toml").exists();

    let manifest_count = [has_ts_manifest, has_go_manifest, has_rust_manifest]
        .into_iter()
        .filter(|&b| b)
        .count();
    if manifest_count == 1 {
        if has_ts_manifest {
            return Ok(SourceLanguage::TypeScript);
        }
        if has_go_manifest {
            return Ok(SourceLanguage::Go);
        }
        if has_rust_manifest {
            return Ok(SourceLanguage::Rust);
        }
    }

    // Fall back to counting source files in the directory tree.
    let mut ts_count = 0usize;
    let mut go_count = 0usize;
    let mut rs_count = 0usize;
    count_source_files(path, &mut ts_count, &mut go_count, &mut rs_count);

    let max = ts_count.max(go_count).max(rs_count);
    if max == 0 {
        return Err(format!(
            "No TypeScript (.ts), Go (.go), or Rust (.rs) source files found in '{}'.",
            path.display()
        ));
    }
    if ts_count == max {
        Ok(SourceLanguage::TypeScript)
    } else if go_count == max {
        Ok(SourceLanguage::Go)
    } else {
        Ok(SourceLanguage::Rust)
    }
}

/// Migrates a single source file or an entire codebase directory into a Clarity project.
pub fn migrate_path(input: &Path, options: &MigrateOptions) -> Result<MigrationResult, String> {
    if !input.exists() {
        return Err(format!("Source path '{}' does not exist.", input.display()));
    }

    let language = match options.from {
        Some(lang) => lang,
        None => detect_language(input)?,
    };

    if input.is_file() {
        return migrate_single_file(input, language);
    }

    migrate_directory(input, language, options)
}

fn migrate_single_file(file: &Path, language: SourceLanguage) -> Result<MigrationResult, String> {
    let raw = fs::read_to_string(file)
        .map_err(|e| format!("Failed to read '{}': {}", file.display(), e))?;
    let stem = file
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("main");
    let project_name = sanitize_kebab(stem);
    let migrated = migrate_source(language, &raw);
    let target_rel = PathBuf::from("src").join(format!("{}.clarity", sanitize_snake(stem)));
    let warnings: Vec<MigrationWarning> = migrated
        .warnings
        .into_iter()
        .map(|(line, message)| MigrationWarning {
            source_path: file.to_path_buf(),
            line,
            message,
        })
        .collect();

    let meta = ExtractedManifest {
        name: project_name.clone(),
        version: "0.1.0".to_string(),
        go_module: format!("example.com/{}", project_name),
        ts_package_name: project_name.clone(),
        rust_crate_name: sanitize_snake(&project_name),
        ts_dependencies: BTreeMap::new(),
        ts_dev_dependencies: BTreeMap::new(),
        go_dependencies: BTreeMap::new(),
        rust_dependencies: BTreeMap::new(),
    };
    let manifest = render_clarity_toml(&meta, &target_rel);

    Ok(MigrationResult {
        language,
        project_name,
        version: meta.version,
        entry_clarity_path: target_rel.clone(),
        manifest,
        files: vec![MigratedFile {
            source_path: file.to_path_buf(),
            target_path: target_rel,
            content: migrated.clarity_code,
            warnings: warnings.clone(),
            has_main: migrated.has_main,
        }],
        skipped_files: Vec::new(),
        warnings,
    })
}

fn migrate_directory(
    root: &Path,
    language: SourceLanguage,
    options: &MigrateOptions,
) -> Result<MigrationResult, String> {
    let meta = extract_manifest_metadata(root, language);
    let mut discovered = Vec::new();
    let mut skipped = Vec::new();
    collect_language_files(root, root, language, &mut discovered, &mut skipped);
    discovered.sort();
    skipped.sort_by(|a, b| a.0.cmp(&b.0));

    if discovered.is_empty() {
        return Err(format!(
            "No {} source files found under '{}'.",
            language.as_str(),
            root.display()
        ));
    }

    let go_module_opt = if language == SourceLanguage::Go {
        Some(meta.go_module.as_str())
    } else {
        None
    };

    let mut migrated_files = Vec::with_capacity(discovered.len());
    let mut all_warnings = Vec::new();

    for rel_path in &discovered {
        let full_path = root.join(rel_path);
        let raw = fs::read_to_string(&full_path)
            .map_err(|e| format!("Failed to read '{}': {}", full_path.display(), e))?;
        let mut res = match language {
            SourceLanguage::TypeScript => typescript::migrate_typescript_source(&raw),
            SourceLanguage::Go => go::migrate_go_source(&raw, go_module_opt),
            SourceLanguage::Rust => rust::migrate_rust_source(&raw),
        };
        res.clarity_code = common::format_clarity_code(&res.clarity_code);
        let target_path = map_source_rel_to_clarity(rel_path);
        let file_warnings: Vec<MigrationWarning> = res
            .warnings
            .into_iter()
            .map(|(line, message)| MigrationWarning {
                source_path: rel_path.clone(),
                line,
                message,
            })
            .collect();
        all_warnings.extend(file_warnings.clone());
        migrated_files.push(MigratedFile {
            source_path: rel_path.clone(),
            target_path,
            content: res.clarity_code,
            warnings: file_warnings,
            has_main: res.has_main,
        });
    }

    let entry_clarity_path = choose_entry_file(&migrated_files, options.entry.as_deref(), root)?;
    let manifest = render_clarity_toml(&meta, &entry_clarity_path);

    Ok(MigrationResult {
        language,
        project_name: meta.name,
        version: meta.version,
        entry_clarity_path,
        manifest,
        files: migrated_files,
        skipped_files: skipped,
        warnings: all_warnings,
    })
}

fn choose_entry_file(
    files: &[MigratedFile],
    explicit_entry: Option<&Path>,
    root: &Path,
) -> Result<PathBuf, String> {
    if let Some(explicit) = explicit_entry {
        let rel = explicit.strip_prefix(root).unwrap_or(explicit);
        let rel_norm = rel.to_string_lossy().replace('\\', "/");
        if let Some(found) = files.iter().find(|f| {
            f.source_path.to_string_lossy().replace('\\', "/") == rel_norm
                || f.target_path.to_string_lossy().replace('\\', "/") == rel_norm
        }) {
            return Ok(found.target_path.clone());
        }
        return Err(format!(
            "Specified --entry '{}' was not found among migrated files.",
            explicit.display()
        ));
    }

    // 1. Prefer files with an explicit `main` function
    if let Some(f) = files.iter().find(|f| f.has_main) {
        return Ok(f.target_path.clone());
    }
    // 2. Prefer conventional entry filenames
    for candidate in [
        "src/main.clarity",
        "src/index.clarity",
        "src/lib.clarity",
        "src/app.clarity",
    ] {
        if let Some(f) = files
            .iter()
            .find(|f| f.target_path.to_string_lossy().replace('\\', "/") == candidate)
        {
            return Ok(f.target_path.clone());
        }
    }
    // 3. Fallback to first file
    Ok(files[0].target_path.clone())
}

fn map_source_rel_to_clarity(rel: &Path) -> PathBuf {
    let norm = rel.to_string_lossy().replace('\\', "/");
    let stripped = norm.strip_prefix("src/").unwrap_or(&norm);
    let mut p = PathBuf::from("src");
    let stripped_path = Path::new(stripped);
    if let Some(parent) = stripped_path.parent()
        && !parent.as_os_str().is_empty()
    {
        p.push(parent);
    }
    let stem = stripped_path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("module");
    p.push(format!("{}.clarity", sanitize_snake(stem)));
    p
}

fn language_from_extension(path: &Path) -> Option<SourceLanguage> {
    let ext = path.extension()?.to_str()?.to_ascii_lowercase();
    match ext.as_str() {
        "ts" | "tsx" | "mts" | "cts" => Some(SourceLanguage::TypeScript),
        "go" => Some(SourceLanguage::Go),
        "rs" => Some(SourceLanguage::Rust),
        _ => None,
    }
}

fn should_skip_dir(name: &str) -> bool {
    matches!(
        name,
        "node_modules"
            | "target"
            | "dist"
            | "build"
            | ".git"
            | "vendor"
            | "generated"
            | ".next"
            | ".turbo"
            | "coverage"
    )
}

fn count_source_files(dir: &Path, ts: &mut usize, go: &mut usize, rs: &mut usize) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        let name = entry.file_name();
        let name_str = name.to_string_lossy();
        if path.is_dir() {
            if !should_skip_dir(&name_str) {
                count_source_files(&path, ts, go, rs);
            }
            continue;
        }
        if name_str.ends_with(".d.ts")
            || name_str.ends_with(".test.ts")
            || name_str.ends_with(".spec.ts")
            || name_str.ends_with("_test.go")
        {
            continue;
        }
        match language_from_extension(&path) {
            Some(SourceLanguage::TypeScript) => *ts += 1,
            Some(SourceLanguage::Go) => *go += 1,
            Some(SourceLanguage::Rust) => *rs += 1,
            None => {}
        }
    }
}

fn collect_language_files(
    root: &Path,
    current: &Path,
    language: SourceLanguage,
    out: &mut Vec<PathBuf>,
    skipped: &mut Vec<(PathBuf, String)>,
) {
    let Ok(entries) = fs::read_dir(current) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    paths.sort();

    for path in paths {
        let name_str = path
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("")
            .to_string();
        if path.is_dir() {
            if !should_skip_dir(&name_str) {
                collect_language_files(root, &path, language, out, skipped);
            }
            continue;
        }
        let rel = path.strip_prefix(root).unwrap_or(&path).to_path_buf();
        match language {
            SourceLanguage::TypeScript => {
                if name_str.ends_with(".d.ts") {
                    skipped.push((rel, "TypeScript declaration file (.d.ts)".to_string()));
                    continue;
                }
                if name_str.ends_with(".test.ts")
                    || name_str.ends_with(".spec.ts")
                    || name_str.ends_with(".test.tsx")
                    || name_str.ends_with(".spec.tsx")
                {
                    skipped.push((rel, "Test file (migrate tests separately)".to_string()));
                    continue;
                }
                if matches!(language_from_extension(&path), Some(SourceLanguage::TypeScript)) {
                    out.push(rel);
                }
            }
            SourceLanguage::Go => {
                if name_str.ends_with("_test.go") {
                    skipped.push((rel, "Go test file (_test.go)".to_string()));
                    continue;
                }
                if matches!(language_from_extension(&path), Some(SourceLanguage::Go)) {
                    out.push(rel);
                }
            }
            SourceLanguage::Rust => {
                if matches!(language_from_extension(&path), Some(SourceLanguage::Rust)) {
                    out.push(rel);
                }
            }
        }
    }
}

#[derive(Debug, Clone)]
struct ExtractedManifest {
    name: String,
    version: String,
    go_module: String,
    ts_package_name: String,
    rust_crate_name: String,
    ts_dependencies: BTreeMap<String, String>,
    ts_dev_dependencies: BTreeMap<String, String>,
    go_dependencies: BTreeMap<String, String>,
    rust_dependencies: BTreeMap<String, RustDepSpec>,
}

fn extract_manifest_metadata(root: &Path, language: SourceLanguage) -> ExtractedManifest {
    let dir_name = root
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("migrated-app");
    let default_kebab = sanitize_kebab(dir_name);
    let mut meta = ExtractedManifest {
        name: default_kebab.clone(),
        version: "0.1.0".to_string(),
        go_module: format!("example.com/{}", default_kebab),
        ts_package_name: default_kebab.clone(),
        rust_crate_name: sanitize_snake(dir_name),
        ts_dependencies: BTreeMap::new(),
        ts_dev_dependencies: BTreeMap::new(),
        go_dependencies: BTreeMap::new(),
        rust_dependencies: BTreeMap::new(),
    };

    // package.json
    if let Ok(raw) = fs::read_to_string(root.join("package.json")) {
        if let Some(pkg_name) = extract_json_top_string(&raw, "name") {
            let slug = sanitize_kebab(&pkg_name);
            meta.ts_package_name = pkg_name;
            if language == SourceLanguage::TypeScript {
                meta.name = slug.clone();
                meta.go_module = format!("example.com/{}", slug);
                meta.rust_crate_name = sanitize_snake(&slug);
            }
        }
        if let Some(ver) = extract_json_top_string(&raw, "version")
            && language == SourceLanguage::TypeScript
        {
            meta.version = ver;
        }
        for (k, v) in extract_json_map(&raw, "dependencies") {
            meta.ts_dependencies.insert(k, v);
        }
        for (k, v) in extract_json_map(&raw, "devDependencies") {
            if k != "typescript" && k != "@types/node" {
                meta.ts_dev_dependencies.insert(k, v);
            }
        }
    }

    // go.mod
    if let Ok(raw) = fs::read_to_string(root.join("go.mod")) {
        let mut in_require = false;
        for line in raw.lines() {
            let trimmed = line.split("//").next().unwrap_or("").trim();
            if trimmed.is_empty() {
                continue;
            }
            if let Some(rest) = trimmed.strip_prefix("module ") {
                let mod_path = rest.trim().to_string();
                meta.go_module = mod_path.clone();
                if language == SourceLanguage::Go {
                    let last = mod_path.rsplit('/').next().unwrap_or(&mod_path);
                    let slug = sanitize_kebab(last);
                    meta.name = slug.clone();
                    meta.ts_package_name = slug;
                    meta.rust_crate_name = sanitize_snake(last);
                }
                continue;
            }
            if trimmed == ")" {
                in_require = false;
                continue;
            }
            if trimmed.starts_with("require (") || trimmed == "require(" {
                in_require = true;
                continue;
            }
            if let Some(rest) = trimmed.strip_prefix("require ") {
                let parts: Vec<&str> = rest.split_whitespace().collect();
                if parts.len() >= 2 {
                    meta.go_dependencies
                        .insert(parts[0].to_string(), parts[1].to_string());
                }
                continue;
            }
            if in_require {
                let parts: Vec<&str> = trimmed.split_whitespace().collect();
                if parts.len() >= 2 {
                    meta.go_dependencies
                        .insert(parts[0].to_string(), parts[1].to_string());
                }
            }
        }
    }

    // Cargo.toml
    if let Ok(raw) = fs::read_to_string(root.join("Cargo.toml")) {
        let mut section = String::new();
        for raw_line in raw.lines() {
            let line = raw_line.split('#').next().unwrap_or("").trim();
            if line.is_empty() {
                continue;
            }
            if line.starts_with('[') && line.ends_with(']') {
                section = line[1..line.len() - 1].trim().to_string();
                continue;
            }
            let Some((k, v)) = line.split_once('=') else {
                continue;
            };
            let key = k.trim().trim_matches('"');
            let val = v.trim();
            if section == "package" {
                if key == "name"
                    && let Some(name) = unquote_str(val)
                {
                    meta.rust_crate_name = sanitize_snake(&name);
                    if language == SourceLanguage::Rust {
                        let slug = sanitize_kebab(&name);
                        meta.name = slug.clone();
                        meta.ts_package_name = slug.clone();
                        meta.go_module = format!("example.com/{}", slug);
                    }
                } else if key == "version"
                    && let Some(ver) = unquote_str(val)
                    && language == SourceLanguage::Rust
                {
                    meta.version = ver;
                }
            } else if section == "dependencies" {
                if let Some(spec) = parse_cargo_dep(val) {
                    meta.rust_dependencies.insert(key.to_string(), spec);
                }
            }
        }
    }

    meta
}

fn render_clarity_toml(meta: &ExtractedManifest, entry_rel: &Path) -> String {
    let entry_str = entry_rel.to_string_lossy().replace('\\', "/");
    let mut out = format!(
        "[project]\nname = \"{}\"\nversion = \"{}\"\nentry = \"{}\"\n\n\
         [targets.go]\nmodule = \"{}\"\n\n\
         [targets.typescript]\npackage_name = \"{}\"\n\n\
         [targets.rust]\ncrate_name = \"{}\"\n",
        meta.name,
        meta.version,
        entry_str,
        meta.go_module,
        meta.ts_package_name,
        meta.rust_crate_name
    );

    if !meta.ts_dependencies.is_empty() {
        out.push_str("\n[dependencies.typescript]\n");
        for (k, v) in &meta.ts_dependencies {
            out.push_str(&format!("{} = \"{}\"\n", format_toml_key(k), v));
        }
    }
    if !meta.ts_dev_dependencies.is_empty() {
        out.push_str("\n[dev-dependencies.typescript]\n");
        for (k, v) in &meta.ts_dev_dependencies {
            out.push_str(&format!("{} = \"{}\"\n", format_toml_key(k), v));
        }
    }
    if !meta.go_dependencies.is_empty() {
        out.push_str("\n[dependencies.go]\n");
        for (k, v) in &meta.go_dependencies {
            out.push_str(&format!("{} = \"{}\"\n", format_toml_key(k), v));
        }
    }
    if !meta.rust_dependencies.is_empty() {
        out.push_str("\n[dependencies.rust]\n");
        for (k, spec) in &meta.rust_dependencies {
            if spec.features.is_empty() {
                out.push_str(&format!("{} = \"{}\"\n", format_toml_key(k), spec.version));
            } else {
                let feats: Vec<String> =
                    spec.features.iter().map(|f| format!("\"{}\"", f)).collect();
                out.push_str(&format!(
                    "{} = {{ version = \"{}\", features = [{}] }}\n",
                    format_toml_key(k),
                    spec.version,
                    feats.join(", ")
                ));
            }
        }
    }

    out
}

fn format_toml_key(k: &str) -> String {
    if k.chars()
        .all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_')
    {
        k.to_string()
    } else {
        format!("\"{}\"", k)
    }
}

fn unquote_str(s: &str) -> Option<String> {
    if s.len() >= 2 && s.starts_with('"') && s.ends_with('"') {
        Some(s[1..s.len() - 1].to_string())
    } else {
        None
    }
}

fn parse_cargo_dep(raw: &str) -> Option<RustDepSpec> {
    if let Some(ver) = unquote_str(raw) {
        return Some(RustDepSpec {
            version: ver,
            features: Vec::new(),
        });
    }
    if raw.starts_with('{') && raw.ends_with('}') {
        let inner = &raw[1..raw.len() - 1];
        let mut version = None;
        let mut features = Vec::new();
        for part in common::split_top_level(inner, ',', false) {
            let Some((k, v)) = part.split_once('=') else {
                continue;
            };
            match k.trim() {
                "version" => version = unquote_str(v.trim()),
                "features" => {
                    let vt = v.trim();
                    if vt.starts_with('[') && vt.ends_with(']') {
                        for item in common::split_top_level(&vt[1..vt.len() - 1], ',', false) {
                            if let Some(f) = unquote_str(item.trim()) {
                                features.push(f);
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

fn extract_json_top_string(raw: &str, key: &str) -> Option<String> {
    let needle = format!("\"{}\"", key);
    let pos = raw.find(&needle)?;
    let after = &raw[pos + needle.len()..];
    let colon = after.find(':')?;
    let val_start = after[colon + 1..].trim_start();
    if !val_start.starts_with('"') {
        return None;
    }
    let rest = &val_start[1..];
    let end = rest.find('"')?;
    Some(rest[..end].to_string())
}

fn extract_json_map(raw: &str, section: &str) -> BTreeMap<String, String> {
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
    let Some(close) = common::find_matching_delim(after_colon, open, b'{', b'}') else {
        return out;
    };
    let inner = &after_colon[open + 1..close];
    for pair in common::split_top_level(inner, ',', false) {
        let Some((k, v)) = pair.split_once(':') else {
            continue;
        };
        if let (Some(ks), Some(vs)) = (unquote_str(k.trim()), unquote_str(v.trim())) {
            out.insert(ks, vs);
        }
    }
    out
}
