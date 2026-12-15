#![forbid(unsafe_code)]

//! Cargo `build.rs` integration for Clarity.
//!
//! Compiles `.clarity` files — plus cross-language `.ts` / `.go` files and source-available
//! packages — into `$OUT_DIR/clarity/` during `cargo build`, `cargo test`, and `cargo run`,
//! leaving zero generated files in `src/`.
//!
//! # Quick start
//!
//! In `Cargo.toml`:
//! ```toml
//! [build-dependencies]
//! clarity-build = { path = "../clarity/rust/clarity-build" }
//! ```
//!
//! In `build.rs`:
//! ```no_run
//! fn main() {
//!     clarity_build::compile_dir("src");
//! }
//! ```
//!
//! In `src/main.rs` or `src/lib.rs`:
//! ```ignore
//! include!(concat!(env!("OUT_DIR"), "/clarity/mod.rs"));
//! ```

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Includes the generated Clarity modules at the crate root.
///
/// Use this when `clarity-build` is also listed under `[dependencies]`, or write
/// `include!(concat!(env!("OUT_DIR"), "/clarity/mod.rs"));` directly when using
/// `clarity-build` purely as a `[build-dependencies]` crate.
#[macro_export]
macro_rules! include_modules {
    () => {
        include!(concat!(env!("OUT_DIR"), "/clarity/mod.rs"));
    };
}

/// Compile every `*.clarity` file under `dir` (relative to `CARGO_MANIFEST_DIR`).
pub fn compile_dir(dir: impl AsRef<Path>) {
    Builder::new().add_dir(dir).compile();
}

/// Compile a single `.clarity`, `.ts`, or `.go` file (relative to `CARGO_MANIFEST_DIR`).
pub fn compile_file(file: impl AsRef<Path>) {
    Builder::new().add_file(file).compile();
}

/// Compile a source-available package from another ecosystem (`"typescript"`, `"go"`, or `"rust"`)
/// using native transpiling only (fails loudly if not opted into Wasm).
pub fn compile_package(lang: impl AsRef<str>, package: impl AsRef<str>) {
    Builder::new().add_package(lang, package).compile();
}

/// Compile a package from another ecosystem with native transpiling first and per-package
/// WebAssembly fallback enabled if native transpiling fails.
pub fn compile_wasm_package(lang: impl AsRef<str>, package: impl AsRef<str>) {
    Builder::new().add_wasm_package(lang, package).compile();
}

/// Compile a package from another ecosystem with native transpiling first and per-package
/// persistent Native Runtime Bridge fallback enabled (supports C/C++ addons, CGO, OS, network,
/// async npm packages — zero extra dependencies required in host `Cargo.toml`!).
pub fn compile_native_package(lang: impl AsRef<str>, package: impl AsRef<str>) {
    Builder::new().add_native_package(lang, package).compile();
}

/// Fluent builder for combining multiple Clarity directories, files, and cross-language packages
/// in a single `build.rs` run.
#[derive(Debug, Default, Clone)]
pub struct Builder {
    dirs: Vec<PathBuf>,
    files: Vec<(PathBuf, bool, bool)>,
    packages: Vec<(String, String, bool, bool)>,
    clarity_bin: Option<PathBuf>,
    include_main: bool,
}

impl Builder {
    pub fn new() -> Self {
        Self::default()
    }

    /// Recursively discover and compile all `*.clarity` files under `dir`.
    pub fn add_dir(mut self, dir: impl AsRef<Path>) -> Self {
        self.dirs.push(dir.as_ref().to_path_buf());
        self
    }

    /// Compile a single `.clarity`, `.ts`, or `.go` file (and all of its transitive imports).
    pub fn add_file(mut self, file: impl AsRef<Path>) -> Self {
        self.files.push((file.as_ref().to_path_buf(), false, false));
        self
    }

    /// Compile a single `.ts` or `.go` file with native transpiling first and Wasm fallback opted in.
    pub fn add_wasm_file(mut self, file: impl AsRef<Path>) -> Self {
        self.files.push((file.as_ref().to_path_buf(), true, false));
        self
    }

    /// Compile a single `.ts` or `.go` file with native transpiling first and Native Bridge fallback opted in.
    pub fn add_native_file(mut self, file: impl AsRef<Path>) -> Self {
        self.files.push((file.as_ref().to_path_buf(), false, true));
        self
    }

    /// Transpile a source-available package from `lang` (`"typescript"`, `"ts"`, `"go"`, `"rust"`)
    /// using native transpiling first (only uses Wasm/Native Bridge if also opted in via `clarity.toml`).
    pub fn add_package(mut self, lang: impl AsRef<str>, package: impl AsRef<str>) -> Self {
        self.packages.push((
            lang.as_ref().to_string(),
            package.as_ref().to_string(),
            false,
            false,
        ));
        self
    }

    /// Transpile a package from `lang` using native transpiling first and opting this specific
    /// package into WebAssembly fallback if native transpiling fails.
    pub fn add_wasm_package(mut self, lang: impl AsRef<str>, package: impl AsRef<str>) -> Self {
        self.packages.push((
            lang.as_ref().to_string(),
            package.as_ref().to_string(),
            true,
            false,
        ));
        self
    }

    /// Transpile a package from `lang` using native transpiling first and opting this specific
    /// package into persistent Native Runtime Bridge fallback (supports native dependencies,
    /// C/C++ `.node` addons, CGO, OS/network/DB, and async npm packages with ZERO extra crates).
    pub fn add_native_package(mut self, lang: impl AsRef<str>, package: impl AsRef<str>) -> Self {
        self.packages.push((
            lang.as_ref().to_string(),
            package.as_ref().to_string(),
            false,
            true,
        ));
        self
    }

    /// Explicitly set the `clarity` compiler binary path (otherwise auto-discovered).
    pub fn clarity_bin(mut self, bin: impl AsRef<Path>) -> Self {
        self.clarity_bin = Some(bin.as_ref().to_path_buf());
        self
    }

    /// Keep `fn main()` inside generated Clarity modules (skipped by default because Rust crates
    /// normally provide their own `src/main.rs`).
    pub fn include_main(mut self, keep: bool) -> Self {
        self.include_main = keep;
        self
    }

    /// Run transpilation and emit `$OUT_DIR/clarity/mod.rs` plus all generated Rust submodules.
    pub fn compile(self) {
        if let Err(err) = self.try_compile() {
            panic!("clarity-build failed: {}", err);
        }
    }

    /// Fallible version of [`Self::compile`].
    pub fn try_compile(self) -> Result<(), String> {
        let out_dir = PathBuf::from(
            env::var("OUT_DIR").map_err(|_| "OUT_DIR is not set (call from build.rs)")?,
        );
        let manifest_dir = PathBuf::from(
            env::var("CARGO_MANIFEST_DIR")
                .map_err(|_| "CARGO_MANIFEST_DIR is not set (call from build.rs)")?,
        );

        println!("cargo:rerun-if-env-changed=CLARITY_BIN");

        let clarity_bin = self
            .clarity_bin
            .clone()
            .unwrap_or_else(|| resolve_clarity_bin(&manifest_dir));

        let mut input_files: Vec<(PathBuf, bool, bool)> = Vec::new();
        for dir in &self.dirs {
            let abs_dir = resolve_rel(&manifest_dir, dir);
            println!("cargo:rerun-if-changed={}", abs_dir.display());
            let mut found = Vec::new();
            collect_clarity_files(&abs_dir, &mut found);
            for f in found {
                input_files.push((f, false, false));
            }
        }
        for (file, allow_wasm, allow_native) in &self.files {
            let abs_file = resolve_rel(&manifest_dir, file);
            println!("cargo:rerun-if-changed={}", abs_file.display());
            input_files.push((abs_file, *allow_wasm, *allow_native));
        }

        // Deduplicate canonical entry files while keeping deterministic order.
        let mut seen_entries = BTreeSet::new();
        let mut deduped_files = Vec::new();
        for (f, allow_wasm, allow_native) in input_files {
            let canon = fs::canonicalize(&f).unwrap_or(f);
            if seen_entries.insert(canon.clone()) {
                deduped_files.push((canon, allow_wasm, allow_native));
            }
        }

        let mut runtime_rs: Option<String> = None;
        let mut wasm_runtime_rs: Option<String> = None;
        let mut native_bridge_runtime_rs: Option<String> = None;
        let mut modules_by_ident: BTreeMap<String, (PathBuf, String)> = BTreeMap::new();
        let mut native_mods: BTreeMap<String, PathBuf> = BTreeMap::new();
        let mut watched_paths: BTreeSet<PathBuf> = BTreeSet::new();

        for (file, allow_wasm, allow_native) in &deduped_files {
            if watched_paths.insert(file.clone()) {
                println!("cargo:rerun-if-changed={}", file.display());
            }
            let payload = run_clarity_transpile_file(
                &clarity_bin,
                file,
                &manifest_dir,
                !self.include_main,
                *allow_wasm,
                *allow_native,
            )?;
            merge_payload(
                payload,
                &mut runtime_rs,
                &mut wasm_runtime_rs,
                &mut native_bridge_runtime_rs,
                &mut modules_by_ident,
                &mut native_mods,
                &mut watched_paths,
            )?;
        }

        for (lang, pkg, allow_wasm, allow_native) in &self.packages {
            let payload = run_clarity_transpile_package(
                &clarity_bin,
                lang,
                pkg,
                &manifest_dir,
                !self.include_main,
                *allow_wasm,
                *allow_native,
            )?;
            merge_payload(
                payload,
                &mut runtime_rs,
                &mut wasm_runtime_rs,
                &mut native_bridge_runtime_rs,
                &mut modules_by_ident,
                &mut native_mods,
                &mut watched_paths,
            )?;
        }

        let runtime_source = match runtime_rs {
            Some(rt) => rt,
            None => fetch_runtime_rs(&clarity_bin)?,
        };

        let clarity_out = out_dir.join("clarity");
        let _ = fs::remove_dir_all(&clarity_out);
        fs::create_dir_all(&clarity_out).map_err(|e| {
            format!(
                "Failed to create output directory '{}': {}",
                clarity_out.display(),
                e
            )
        })?;

        let runtime_path = clarity_out.join("clarity_runtime.rs");
        fs::write(&runtime_path, &runtime_source)
            .map_err(|e| format!("Failed to write clarity_runtime.rs: {}", e))?;

        let existing_crate_mods = detect_declared_crate_mods(&manifest_dir);

        let mut mod_rs = String::from("// @generated by clarity-build — do not edit manually.\n\n");
        mod_rs.push_str(&format!(
            "#[allow(dead_code, unused_imports, unused_variables, unused_parens, unused_mut, non_camel_case_types)]\n#[path = {}]\npub mod clarity_runtime;\n\n",
            rust_string_literal(&runtime_path.to_string_lossy())
        ));

        if let Some(wasm_rt) = &wasm_runtime_rs {
            let wasm_rt_path = clarity_out.join("clarity_wasm.rs");
            fs::write(&wasm_rt_path, wasm_rt)
                .map_err(|e| format!("Failed to write clarity_wasm.rs: {}", e))?;
            mod_rs.push_str(&format!(
                "#[allow(dead_code, unused_imports, unused_variables, unused_parens, unused_mut, non_camel_case_types)]\n#[path = {}]\npub mod clarity_wasm;\n\n",
                rust_string_literal(&wasm_rt_path.to_string_lossy())
            ));
        }

        if let Some(native_rt) = &native_bridge_runtime_rs {
            let native_rt_path = clarity_out.join("clarity_native_bridge.rs");
            fs::write(&native_rt_path, native_rt)
                .map_err(|e| format!("Failed to write clarity_native_bridge.rs: {}", e))?;
            mod_rs.push_str(&format!(
                "#[allow(dead_code, unused_imports, unused_variables, unused_parens, unused_mut, non_camel_case_types)]\n#[path = {}]\npub mod clarity_native_bridge;\n\n",
                rust_string_literal(&native_rt_path.to_string_lossy())
            ));
        }

        for (mod_ident, (_src_path, content)) in &modules_by_ident {
            let mod_file = clarity_out.join(format!("{}.rs", mod_ident));
            fs::write(&mod_file, content)
                .map_err(|e| format!("Failed to write '{}.rs': {}", mod_ident, e))?;
            mod_rs.push_str(&format!(
                "#[allow(dead_code, unused_imports, unused_variables, unused_parens, unused_mut, non_camel_case_types)]\n#[path = {}]\npub mod {};\n\n",
                rust_string_literal(&mod_file.to_string_lossy()),
                mod_ident
            ));
        }

        for (mod_ident, src_path) in &native_mods {
            if existing_crate_mods.contains(mod_ident) || modules_by_ident.contains_key(mod_ident) {
                continue;
            }
            mod_rs.push_str(&format!(
                "#[allow(dead_code)]\n#[path = {}]\npub mod {};\n\n",
                rust_string_literal(&src_path.to_string_lossy()),
                mod_ident
            ));
        }

        fs::write(clarity_out.join("mod.rs"), mod_rs)
            .map_err(|e| format!("Failed to write mod.rs: {}", e))?;

        Ok(())
    }
}

fn resolve_rel(manifest_dir: &Path, path: &Path) -> PathBuf {
    if path.is_absolute() {
        path.to_path_buf()
    } else {
        manifest_dir.join(path)
    }
}

fn resolve_clarity_bin(manifest_dir: &Path) -> PathBuf {
    if let Ok(explicit) = env::var("CLARITY_BIN")
        && !explicit.trim().is_empty()
    {
        return PathBuf::from(explicit);
    }
    let bin_name = if cfg!(windows) {
        "clarity.exe"
    } else {
        "clarity"
    };
    let mut cur = Some(manifest_dir);
    while let Some(dir) = cur {
        for profile in ["release", "debug"] {
            let candidate = dir.join("target").join(profile).join(bin_name);
            if candidate.is_file() {
                return candidate;
            }
        }
        cur = dir.parent();
    }
    PathBuf::from(bin_name)
}

fn collect_clarity_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    paths.sort();
    for p in paths {
        let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if p.is_dir() {
            if name.starts_with('.')
                || matches!(name, "target" | "node_modules" | "dist" | "vendor")
            {
                continue;
            }
            collect_clarity_files(&p, out);
        } else if p.extension().and_then(|e| e.to_str()) == Some("clarity") {
            out.push(p);
        }
    }
}

/// Scans `src/main.rs` and `src/lib.rs` for top-level `mod foo;` declarations so `clarity-build`
/// never emits a duplicate `pub mod foo;` for a local native `.rs` file the crate already includes.
fn detect_declared_crate_mods(manifest_dir: &Path) -> BTreeSet<String> {
    let mut mods = BTreeSet::new();
    for rel in ["src/main.rs", "src/lib.rs"] {
        let Ok(source) = fs::read_to_string(manifest_dir.join(rel)) else {
            continue;
        };
        for line in source.lines() {
            let trimmed = line.trim();
            let rest = trimmed
                .strip_prefix("pub(crate) mod ")
                .or_else(|| trimmed.strip_prefix("pub mod "))
                .or_else(|| trimmed.strip_prefix("mod "));
            if let Some(after) = rest {
                let ident: String = after
                    .trim_start()
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                    .collect();
                if !ident.is_empty() {
                    mods.insert(ident);
                }
            }
        }
    }
    mods
}

struct TranspilePayload {
    runtime: String,
    wasm_runtime: Option<String>,
    native_bridge_runtime: Option<String>,
    modules: Vec<(String, PathBuf, String)>,
    native_mods: Vec<(String, PathBuf)>,
}

fn merge_payload(
    payload: TranspilePayload,
    runtime_rs: &mut Option<String>,
    wasm_runtime_rs: &mut Option<String>,
    native_bridge_runtime_rs: &mut Option<String>,
    modules_by_ident: &mut BTreeMap<String, (PathBuf, String)>,
    native_mods: &mut BTreeMap<String, PathBuf>,
    watched_paths: &mut BTreeSet<PathBuf>,
) -> Result<(), String> {
    if runtime_rs.is_none() {
        *runtime_rs = Some(payload.runtime);
    }
    if wasm_runtime_rs.is_none() && payload.wasm_runtime.is_some() {
        *wasm_runtime_rs = payload.wasm_runtime;
    }
    if native_bridge_runtime_rs.is_none() && payload.native_bridge_runtime.is_some() {
        *native_bridge_runtime_rs = payload.native_bridge_runtime;
    }
    for (mod_ident, src_path, content) in payload.modules {
        if !src_path.to_string_lossy().starts_with("clarity-node-builtin://")
            && watched_paths.insert(src_path.clone())
        {
            println!("cargo:rerun-if-changed={}", src_path.display());
        }
        if let Some((existing_src, _)) = modules_by_ident.get(&mod_ident)
            && existing_src != &src_path
        {
            return Err(format!(
                "Two Clarity modules produced the same Rust module name '{}': '{}' and '{}'",
                mod_ident,
                existing_src.display(),
                src_path.display()
            ));
        }
        modules_by_ident
            .entry(mod_ident)
            .or_insert((src_path, content));
    }
    for (mod_ident, src_path) in payload.native_mods {
        if watched_paths.insert(src_path.clone()) {
            println!("cargo:rerun-if-changed={}", src_path.display());
        }
        native_mods.entry(mod_ident).or_insert(src_path);
    }
    Ok(())
}

fn run_clarity_transpile_file(
    clarity_bin: &Path,
    file: &Path,
    manifest_dir: &Path,
    no_main: bool,
    allow_wasm: bool,
    allow_native: bool,
) -> Result<TranspilePayload, String> {
    let mut cmd = Command::new(clarity_bin);
    cmd.arg("transpile")
        .arg(file)
        .args(["--target", "rust", "--in-place", "--json"])
        .current_dir(manifest_dir);
    if no_main {
        cmd.arg("--no-main");
    }
    if allow_wasm {
        cmd.arg("--allow-wasm");
    }
    if allow_native {
        cmd.arg("--allow-native");
    }
    run_and_parse_payload(cmd, clarity_bin)
}

fn run_clarity_transpile_package(
    clarity_bin: &Path,
    lang: &str,
    pkg: &str,
    manifest_dir: &Path,
    no_main: bool,
    allow_wasm: bool,
    allow_native: bool,
) -> Result<TranspilePayload, String> {
    let spec = if lang.is_empty() {
        pkg.to_string()
    } else {
        format!("{}:{}", lang, pkg)
    };
    let mut cmd = Command::new(clarity_bin);
    cmd.arg("transpile")
        .args(["--package", &spec])
        .arg("--from-dir")
        .arg(manifest_dir)
        .args(["--target", "rust", "--in-place", "--json"])
        .current_dir(manifest_dir);
    if no_main {
        cmd.arg("--no-main");
    }
    if allow_wasm {
        cmd.arg("--allow-wasm");
    }
    if allow_native {
        cmd.arg("--allow-native");
    }
    run_and_parse_payload(cmd, clarity_bin)
}

fn run_and_parse_payload(mut cmd: Command, clarity_bin: &Path) -> Result<TranspilePayload, String> {
    let out = cmd.output().map_err(|e| {
        format!(
            "Failed to run Clarity compiler '{}': {} (set CLARITY_BIN if clarity is not on PATH)",
            clarity_bin.display(),
            e
        )
    })?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        let stdout = String::from_utf8_lossy(&out.stdout);
        return Err(format!("{}{}", stderr.trim(), stdout.trim()));
    }
    let stdout = String::from_utf8(out.stdout)
        .map_err(|e| format!("Clarity emitted invalid UTF-8 JSON: {}", e))?;
    parse_transpile_json(&stdout)
}

fn fetch_runtime_rs(clarity_bin: &Path) -> Result<String, String> {
    let out = Command::new(clarity_bin)
        .args(["transpile", "--runtime-rs"])
        .output()
        .map_err(|e| {
            format!(
                "Failed to run Clarity compiler '{}': {}",
                clarity_bin.display(),
                e
            )
        })?;
    if !out.status.success() {
        return Err(String::from_utf8_lossy(&out.stderr).trim().to_string());
    }
    String::from_utf8(out.stdout).map_err(|e| format!("Invalid UTF-8 runtime source: {}", e))
}

fn rust_string_literal(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

// ---------------------------------------------------------------------------
// Minimal zero-dependency JSON parser for `clarity transpile --json` payloads
// ---------------------------------------------------------------------------

#[derive(Debug)]
enum JsonVal {
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(Vec<(String, JsonVal)>),
    Other,
}

impl JsonVal {
    fn as_str(&self) -> Option<&str> {
        match self {
            JsonVal::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    fn as_arr(&self) -> Option<&[JsonVal]> {
        match self {
            JsonVal::Arr(a) => Some(a.as_slice()),
            _ => None,
        }
    }

    fn field(&self, key: &str) -> Option<&JsonVal> {
        match self {
            JsonVal::Obj(entries) => entries.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
}

fn parse_transpile_json(raw: &str) -> Result<TranspilePayload, String> {
    let mut parser = JsonParser {
        bytes: raw.as_bytes(),
        pos: 0,
    };
    let root = parser.parse_value()?;
    let runtime = root
        .field("runtime")
        .and_then(JsonVal::as_str)
        .ok_or_else(|| "Missing 'runtime' field in clarity transpile JSON".to_string())?
        .to_string();
    let wasm_runtime = root
        .field("wasm_runtime")
        .and_then(JsonVal::as_str)
        .map(ToString::to_string);
    let native_bridge_runtime = root
        .field("native_bridge_runtime")
        .and_then(JsonVal::as_str)
        .map(ToString::to_string);

    let mut modules = Vec::new();
    if let Some(arr) = root.field("modules").and_then(JsonVal::as_arr) {
        for item in arr {
            let mod_ident = item
                .field("mod_ident")
                .and_then(JsonVal::as_str)
                .ok_or_else(|| "Missing 'mod_ident' in module entry".to_string())?
                .to_string();
            let source_path = item
                .field("source_path")
                .and_then(JsonVal::as_str)
                .ok_or_else(|| "Missing 'source_path' in module entry".to_string())?;
            let content = item
                .field("content")
                .and_then(JsonVal::as_str)
                .ok_or_else(|| "Missing 'content' in module entry".to_string())?
                .to_string();
            modules.push((mod_ident, PathBuf::from(source_path), content));
        }
    }

    let mut native_mods = Vec::new();
    if let Some(arr) = root.field("native_mods").and_then(JsonVal::as_arr) {
        for item in arr {
            let mod_ident = item
                .field("mod_ident")
                .and_then(JsonVal::as_str)
                .ok_or_else(|| "Missing 'mod_ident' in native_mods entry".to_string())?
                .to_string();
            let source_path = item
                .field("source_path")
                .and_then(JsonVal::as_str)
                .ok_or_else(|| "Missing 'source_path' in native_mods entry".to_string())?;
            native_mods.push((mod_ident, PathBuf::from(source_path)));
        }
    }

    Ok(TranspilePayload {
        runtime,
        wasm_runtime,
        native_bridge_runtime,
        modules,
        native_mods,
    })
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn parse_value(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        match self.peek() {
            Some(b'"') => self.parse_string().map(JsonVal::Str),
            Some(b'[') => self.parse_array(),
            Some(b'{') => self.parse_object(),
            Some(_) => self.parse_primitive(),
            None => Err("Unexpected end of JSON".to_string()),
        }
    }

    fn parse_string(&mut self) -> Result<String, String> {
        if self.peek() != Some(b'"') {
            return Err(format!("Expected '\"' at byte {}", self.pos));
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b == b'\\' {
                self.pos += 1;
                let esc = *self
                    .bytes
                    .get(self.pos)
                    .ok_or_else(|| "Unterminated escape in JSON string".to_string())?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000C}'),
                    b'u' => {
                        if self.pos + 4 > self.bytes.len() {
                            return Err("Truncated \\u escape in JSON".to_string());
                        }
                        let hex = std::str::from_utf8(&self.bytes[self.pos..self.pos + 4])
                            .map_err(|_| "Invalid UTF-8 in \\u escape".to_string())?;
                        self.pos += 4;
                        let code = u32::from_str_radix(hex, 16)
                            .map_err(|_| format!("Invalid hex in \\u escape: {}", hex))?;
                        if let Some(ch) = char::from_u32(code) {
                            out.push(ch);
                        }
                    }
                    other => out.push(other as char),
                }
            } else {
                // Consume a complete UTF-8 scalar value.
                let rest = std::str::from_utf8(&self.bytes[self.pos..])
                    .map_err(|_| "Invalid UTF-8 inside JSON string".to_string())?;
                let ch = rest.chars().next().unwrap();
                out.push(ch);
                self.pos += ch.len_utf8();
            }
        }
        Err("Unterminated JSON string".to_string())
    }

    fn parse_array(&mut self) -> Result<JsonVal, String> {
        self.pos += 1; // '['
        let mut items = Vec::new();
        loop {
            self.skip_ws();
            if self.peek() == Some(b']') {
                self.pos += 1;
                return Ok(JsonVal::Arr(items));
            }
            items.push(self.parse_value()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonVal::Arr(items));
                }
                _ => return Err(format!("Expected ',' or ']' at byte {}", self.pos)),
            }
        }
    }

    fn parse_object(&mut self) -> Result<JsonVal, String> {
        self.pos += 1; // '{'
        let mut entries = Vec::new();
        loop {
            self.skip_ws();
            if self.peek() == Some(b'}') {
                self.pos += 1;
                return Ok(JsonVal::Obj(entries));
            }
            let key = self.parse_string()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(format!("Expected ':' at byte {}", self.pos));
            }
            self.pos += 1;
            let val = self.parse_value()?;
            entries.push((key, val));
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonVal::Obj(entries));
                }
                _ => return Err(format!("Expected ',' or '}}' at byte {}", self.pos)),
            }
        }
    }

    fn parse_primitive(&mut self) -> Result<JsonVal, String> {
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if matches!(b, b',' | b']' | b'}' | b' ' | b'\t' | b'\r' | b'\n') {
                break;
            }
            self.pos += 1;
        }
        Ok(JsonVal::Other)
    }
}
