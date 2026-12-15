use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::ast::Target;
use crate::codegen::{escape_string_literal, to_camel_case, to_pascal_case, to_snake_case};
use crate::migrate::naming::to_clarity_value_name;
use crate::project::sanitize_snake;
use crate::types::Type;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WasmValType {
    Text,
    Whole,
    Decimal,
    Flag,
    Nothing,
    List(Box<WasmValType>),
    Map(Box<WasmValType>, Box<WasmValType>),
    Optional(Box<WasmValType>),
    Result(Box<WasmValType>),
}

impl WasmValType {
    pub fn to_clarity_type(&self) -> Type {
        match self {
            WasmValType::Text => Type::Text,
            WasmValType::Whole => Type::Whole,
            WasmValType::Decimal => Type::Decimal,
            WasmValType::Flag => Type::Flag,
            WasmValType::Nothing => Type::Nothing,
            WasmValType::List(inner) => Type::List(Box::new(inner.to_clarity_type())),
            WasmValType::Map(k, v) => {
                Type::Map(Box::new(k.to_clarity_type()), Box::new(v.to_clarity_type()))
            }
            WasmValType::Optional(inner) => Type::Optional(Box::new(inner.to_clarity_type())),
            WasmValType::Result(ok) => {
                Type::Result(Box::new(ok.to_clarity_type()), Box::new(Type::Text))
            }
        }
    }
}

#[derive(Debug, Clone)]
pub struct WasmExportedFunc {
    /// Clarity camelCase function name (e.g. `make`, `makeLang`, `slugify`).
    pub clarity_name: String,
    /// Original symbol in the source package (e.g. `Make`, `MakeLang`, `slugify`).
    pub original_name: String,
    /// Exported Wasm ABI function name (e.g. `clarity_call_make`).
    pub wasm_export: String,
    pub params: Vec<(String, WasmValType)>,
    pub return_type: WasmValType,
    /// Optional raw native parameter types (used when generating Go/Rust wrapper casts).
    pub raw_param_types: Vec<String>,
    /// True if the native Go/Rust function returns an error/Result.
    pub native_fallible: bool,
    /// Optional raw native return type (used for int64/float64 casts).
    pub raw_return_type: String,
}

#[derive(Debug, Clone)]
pub struct WasmModuleArtifact {
    pub module_name: String,
    pub source_target: Target,
    pub package_name: String,
    pub source_path: PathBuf,
    pub wasm_path: PathBuf,
    pub uses_wasi: bool,
    pub functions: Vec<WasmExportedFunc>,
}

/// Compiles an opted-in source package (Go or Rust) using its own native compiler into a cached
/// WebAssembly binary exposing Clarity's JSON-over-linear-memory ABI.
pub fn compile_wasm_package(
    source_target: Target,
    pkg_name: &str,
    resolved_source: &Path,
    root_dir: &Path,
    from_dir: &Path,
) -> Result<WasmModuleArtifact, String> {
    match source_target {
        Target::Go => compile_go_package_to_wasm(pkg_name, resolved_source, root_dir, from_dir),
        Target::Rust => compile_rust_package_to_wasm(pkg_name, resolved_source),
        Target::TypeScript => Err(format!(
            "Package '{}' could not be natively transpiled, and TypeScript/JS -> WebAssembly compilation requires 'javy' (not installed). Use TypeScript/Clarity source or typed (.d.ts) JS modules for native transpiling.",
            pkg_name
        )),
    }
}

fn wasm_cache_root() -> PathBuf {
    if let Ok(custom) = env::var("CLARITY_WASM_CACHE")
        && !custom.trim().is_empty()
    {
        return PathBuf::from(custom);
    }
    env::temp_dir().join("clarity-wasm-cache")
}

pub(crate) fn stable_hash(input: &str) -> String {
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    input.hash(&mut hasher);
    format!("{:016x}", hasher.finish())
}

// ===========================================================================
// 1. Go Package -> WebAssembly (Go 1.24+ `//go:wasmexport` + `wasip1/wasm`)
// ===========================================================================

fn compile_go_package_to_wasm(
    pkg_name: &str,
    resolved_go_file: &Path,
    root_dir: &Path,
    from_dir: &Path,
) -> Result<WasmModuleArtifact, String> {
    let pkg_dir = resolved_go_file
        .parent()
        .ok_or_else(|| format!("Invalid Go source path '{}'", resolved_go_file.display()))?;
    let pkg_dir_canon = fs::canonicalize(pkg_dir).unwrap_or_else(|_| pkg_dir.to_path_buf());

    let (go_pkg_ident, functions, content_sig) = inspect_go_dir_exported_funcs(&pkg_dir_canon)?;
    if functions.is_empty() {
        return Err(format!(
            "Go package '{}' at '{}' has no exported top-level functions with Wasm-compatible signatures",
            pkg_name,
            pkg_dir_canon.display()
        ));
    }

    let module_name = sanitize_snake(&go_pkg_ident);
    let cache_key = stable_hash(&format!("go-v1|{}|{}|{}", pkg_name, pkg_dir_canon.display(), content_sig));
    let build_dir = wasm_cache_root().join(format!("go_{}_{}", module_name, &cache_key[..12]));
    let wasm_path = build_dir.join("module.wasm");

    if !wasm_path.is_file() {
        fs::create_dir_all(&build_dir)
            .map_err(|e| format!("Failed to create Wasm cache dir '{}': {}", build_dir.display(), e))?;

        let (import_path, mod_root, mod_path, extra_replaces) =
            resolve_go_module_for_dir(&pkg_dir_canon, pkg_name, root_dir, from_dir)?;

        let mut go_mod = String::from("module clarity.local/wasmwrapper\n\ngo 1.24\n\n");
        if let Some((mroot, mpath)) = mod_root.as_ref().zip(mod_path.as_ref()) {
            go_mod.push_str(&format!("require {} v0.0.0\n", mpath));
            go_mod.push_str(&format!("replace {} => {}\n", mpath, mroot.display()));
            // Propagate any `require` and `replace` lines from the package's own `go.mod`
            // so transitive deps (like `gosimple/unidecode`) resolve cleanly!
            if let Ok(pkg_mod_raw) = fs::read_to_string(mroot.join("go.mod")) {
                for line in pkg_mod_raw.lines() {
                    let t = line.trim();
                    if t.starts_with("replace ") {
                        go_mod.push_str(t);
                        go_mod.push('\n');
                    }
                }
            }
        } else {
            // Standalone `.go` files without a `go.mod`: copy sibling `.go` files into `<build_dir>/targetpkg/`
            let staged_dir = build_dir.join("targetpkg");
            fs::create_dir_all(&staged_dir)
                .map_err(|e| format!("Failed to create staged Go pkg dir: {}", e))?;
            copy_go_package_files(&pkg_dir_canon, &go_pkg_ident, &staged_dir)?;
        }
        for rep in extra_replaces {
            go_mod.push_str(&rep);
            go_mod.push('\n');
        }

        let main_go = generate_go_wasm_wrapper(&import_path, &functions);
        fs::write(build_dir.join("go.mod"), &go_mod)
            .map_err(|e| format!("Failed to write Wasm wrapper go.mod: {}", e))?;
        fs::write(build_dir.join("main.go"), &main_go)
            .map_err(|e| format!("Failed to write Wasm wrapper main.go: {}", e))?;

        let tidy = Command::new("go")
            .args(["mod", "tidy"])
            .current_dir(&build_dir)
            .output()
            .map_err(|e| format!("Failed to run 'go mod tidy' for Wasm package '{}': {}", pkg_name, e))?;
        if !tidy.status.success() {
            return Err(format!(
                "Failed to resolve dependencies for Go Wasm package '{}':\n{}",
                pkg_name,
                String::from_utf8_lossy(&tidy.stderr)
            ));
        }

        let build = Command::new("go")
            .args(["build", "-buildmode=c-shared", "-o", "module.wasm", "."])
            .env("GOOS", "wasip1")
            .env("GOARCH", "wasm")
            .current_dir(&build_dir)
            .output()
            .map_err(|e| format!("Failed to compile Go package '{}' to Wasm: {}", pkg_name, e))?;
        if !build.status.success() {
            return Err(format!(
                "Go Wasm compilation failed for '{}':\n{}",
                pkg_name,
                String::from_utf8_lossy(&build.stderr)
            ));
        }
    }

    Ok(WasmModuleArtifact {
        module_name,
        source_target: Target::Go,
        package_name: pkg_name.to_string(),
        source_path: fs::canonicalize(resolved_go_file)
            .unwrap_or_else(|_| resolved_go_file.to_path_buf()),
        wasm_path,
        uses_wasi: true,
        functions,
    })
}

pub(crate) fn resolve_go_module_for_dir(
    pkg_dir: &Path,
    _pkg_name: &str,
    root_dir: &Path,
    from_dir: &Path,
) -> Result<(String, Option<PathBuf>, Option<String>, Vec<String>), String> {
    // Collect any `replace` directives from enclosing project's `go.mod` (with relative paths resolved to absolute).
    let mut extra_replaces = Vec::new();
    for start in [from_dir, root_dir] {
        let mut cur = fs::canonicalize(start).unwrap_or_else(|_| start.to_path_buf());
        loop {
            let gm = cur.join("go.mod");
            if gm.is_file() {
                if let Ok(raw) = fs::read_to_string(&gm) {
                    for line in raw.lines() {
                        let t = line.split("//").next().unwrap_or("").trim();
                        if let Some(rest) = t.strip_prefix("replace ")
                            && let Some((lhs, rhs)) = rest.split_once("=>")
                        {
                            let rhs_trim = rhs.trim();
                            if rhs_trim.starts_with("./") || rhs_trim.starts_with("../") {
                                let abs = fs::canonicalize(cur.join(rhs_trim))
                                    .unwrap_or_else(|_| cur.join(rhs_trim));
                                extra_replaces.push(format!(
                                    "replace {} => {}",
                                    lhs.trim(),
                                    abs.display()
                                ));
                            } else {
                                extra_replaces.push(t.to_string());
                            }
                        }
                    }
                }
                break;
            }
            match cur.parent() {
                Some(p) if p != cur => cur = p.to_path_buf(),
                _ => break,
            }
        }
    }

    // Walk up from `pkg_dir` to locate the Go module containing the target package.
    let mut cur = pkg_dir.to_path_buf();
    loop {
        let gm = cur.join("go.mod");
        if gm.is_file()
            && let Ok(raw) = fs::read_to_string(&gm)
            && let Some(mod_path) = parse_go_mod_name(&raw)
        {
            let rel = pkg_dir.strip_prefix(&cur).unwrap_or_else(|_| Path::new(""));
            let import_path = if rel.as_os_str().is_empty() {
                mod_path.clone()
            } else {
                let rel_s = rel
                    .components()
                    .map(|c| c.as_os_str().to_string_lossy().into_owned())
                    .collect::<Vec<_>>()
                    .join("/");
                format!("{}/{}", mod_path.trim_end_matches('/'), rel_s)
            };
            return Ok((import_path, Some(cur), Some(mod_path), extra_replaces));
        }
        match cur.parent() {
            Some(p) if p != cur => cur = p.to_path_buf(),
            _ => break,
        }
    }

    Ok((
        "clarity.local/wasmwrapper/targetpkg".to_string(),
        None,
        None,
        extra_replaces,
    ))
}

pub(crate) fn copy_go_package_files(src_dir: &Path, pkg_name: &str, dest_dir: &Path) -> Result<(), String> {
    let entries = fs::read_dir(src_dir)
        .map_err(|e| format!("Failed to read Go directory '{}': {}", src_dir.display(), e))?;
    for entry in entries.flatten() {
        let p = entry.path();
        if !p.is_file()
            || p.extension().and_then(|e| e.to_str()) != Some("go")
            || p.file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.ends_with("_test.go"))
        {
            continue;
        }
        if let Ok(text) = fs::read_to_string(&p)
            && parse_go_file_package(&text).as_deref() == Some(pkg_name)
        {
            let fname = p.file_name().unwrap();
            fs::write(dest_dir.join(fname), text)
                .map_err(|e| format!("Failed to stage Go file '{}': {}", p.display(), e))?;
        }
    }
    Ok(())
}

fn parse_go_mod_name(raw: &str) -> Option<String> {
    for line in raw.lines() {
        let trimmed = line.split("//").next().unwrap_or("").trim();
        if let Some(rest) = trimmed.strip_prefix("module")
            && rest.chars().next().is_some_and(|c| c.is_whitespace())
        {
            let name = rest.trim().trim_matches('"').trim();
            if !name.is_empty() {
                return Some(name.to_string());
            }
        }
    }
    None
}

fn parse_go_file_package(source: &str) -> Option<String> {
    let mut in_block = false;
    for line in source.lines() {
        let mut s = line.trim();
        if in_block {
            if let Some(end) = s.find("*/") {
                in_block = false;
                s = s[end + 2..].trim();
            } else {
                continue;
            }
        }
        if s.starts_with("/*") {
            if let Some(end) = s[2..].find("*/") {
                s = s[end + 4..].trim();
            } else {
                in_block = true;
                continue;
            }
        }
        if s.is_empty() || s.starts_with("//") {
            continue;
        }
        if let Some(rest) = s.strip_prefix("package")
            && rest.chars().next().is_some_and(|c| c.is_whitespace())
        {
            let name: String = rest
                .trim_start()
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                .collect();
            if !name.is_empty() {
                return Some(name);
            }
        }
    }
    None
}

pub(crate) fn inspect_go_dir_exported_funcs(
    pkg_dir: &Path,
) -> Result<(String, Vec<WasmExportedFunc>, String), String> {
    let mut go_files: Vec<PathBuf> = fs::read_dir(pkg_dir)
        .map_err(|e| format!("Failed to read Go package dir '{}': {}", pkg_dir.display(), e))?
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

    let mut pkg_name: Option<String> = None;
    let mut funcs = Vec::new();
    let mut seen_names = BTreeSet::new();
    let mut content_sig = String::new();

    for file in go_files {
        let Ok(text) = fs::read_to_string(&file) else {
            continue;
        };
        let Some(fp) = parse_go_file_package(&text) else {
            continue;
        };
        if fp.ends_with("_test") {
            continue;
        }
        if let Some(existing) = &pkg_name {
            if existing != &fp {
                continue;
            }
        } else {
            pkg_name = Some(fp);
        }
        content_sig.push_str(&file.file_name().unwrap_or_default().to_string_lossy());
        content_sig.push(':');
        content_sig.push_str(&stable_hash(&text));
        content_sig.push(';');

        for line in text.lines() {
            let trimmed = line.trim();
            // Top-level exported function: `func Foo(...) ...` (skip methods `func (r ...)`)
            let Some(rest) = trimmed.strip_prefix("func ") else {
                continue;
            };
            let rest = rest.trim_start();
            if rest.starts_with('(') {
                continue;
            }
            let Some(lp) = rest.find('(') else {
                continue;
            };
            let raw_name = rest[..lp].trim();
            // Skip generic functions (`func Foo[T any](...)`) and unexported functions.
            if raw_name.contains('[')
                || !raw_name.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                || !raw_name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
            {
                continue;
            }
            let Some(rp) = find_matching_paren(rest, lp) else {
                continue;
            };
            let params_raw = rest[lp + 1..rp].trim();
            let after_rp = rest[rp + 1..].trim();
            let ret_raw = after_rp.split('{').next().unwrap_or("").trim();

            let Some(parsed_params) = parse_go_wasm_params(params_raw) else {
                continue;
            };
            let Some((ret_ty, native_fallible, raw_ret)) = parse_go_wasm_return(ret_raw) else {
                continue;
            };

            if !seen_names.insert(raw_name.to_string()) {
                continue;
            }
            let clarity_name = to_clarity_value_name(raw_name);
            let wasm_export = format!("clarity_call_{}", to_snake_case(raw_name));
            let params = parsed_params
                .iter()
                .map(|(n, ty, _)| (n.clone(), ty.clone()))
                .collect();
            let raw_param_types = parsed_params.into_iter().map(|(_, _, raw)| raw).collect();
            funcs.push(WasmExportedFunc {
                clarity_name,
                original_name: raw_name.to_string(),
                wasm_export,
                params,
                return_type: ret_ty,
                raw_param_types,
                native_fallible,
                raw_return_type: raw_ret,
            });
        }
    }

    let final_pkg = pkg_name.ok_or_else(|| {
        format!(
            "No Go package declaration found in '{}'",
            pkg_dir.display()
        )
    })?;
    Ok((final_pkg, funcs, content_sig))
}

fn parse_go_wasm_params(raw: &str) -> Option<Vec<(String, WasmValType, String)>> {
    if raw.is_empty() {
        return Some(Vec::new());
    }
    let parts = split_commas_top_level(raw);
    // Go supports grouped params: `a, b string`
    let mut parsed_groups: Vec<(Vec<String>, Option<String>)> = Vec::new();
    for part in parts {
        let p = part.trim();
        if p.is_empty() {
            continue;
        }
        if p.contains("...") {
            return None; // Variadic functions not supported in fixed-arity ABI
        }
        if let Some((first, rest)) = split_first_ws(p) {
            parsed_groups.push((vec![first.to_string()], Some(rest.trim().to_string())));
        } else {
            // Bare identifier sharing type with a following param, or unnamed single type
            parsed_groups.push((vec![p.to_string()], None));
        }
    }
    // Backfill shared Go parameter types (`a, b string` -> both `string`)
    let mut last_ty: Option<String> = None;
    for (_, ty_opt) in parsed_groups.iter_mut().rev() {
        if let Some(t) = ty_opt {
            last_ty = Some(t.clone());
        } else if let Some(lt) = &last_ty {
            *ty_opt = Some(lt.clone());
        } else {
            return None;
        }
    }
    let mut out = Vec::new();
    for (idx, (names, ty_opt)) in parsed_groups.into_iter().enumerate() {
        let raw_ty = ty_opt?;
        let wty = map_go_type_to_wasm(&raw_ty)?;
        for name in names {
            let pname = if name == "_" || name.is_empty() {
                format!("arg{}", idx)
            } else {
                to_clarity_value_name(&name)
            };
            out.push((pname, wty.clone(), raw_ty.clone()));
        }
    }
    Some(out)
}

fn parse_go_wasm_return(raw: &str) -> Option<(WasmValType, bool, String)> {
    let r = raw.trim();
    if r.is_empty() {
        return Some((WasmValType::Nothing, false, String::new()));
    }
    if r == "error" {
        return Some((
            WasmValType::Result(Box::new(WasmValType::Nothing)),
            true,
            String::new(),
        ));
    }
    if r.starts_with('(') && r.ends_with(')') {
        let inner = &r[1..r.len() - 1];
        let parts = split_commas_top_level(inner);
        let types: Vec<String> = parts
            .into_iter()
            .map(|p| {
                let pt = p.trim();
                if let Some((_, ty_rest)) = split_first_ws(pt)
                    && !pt.starts_with("map[")
                    && !pt.starts_with("[]")
                {
                    ty_rest.trim().to_string()
                } else {
                    pt.to_string()
                }
            })
            .collect();
        if types.len() == 1 {
            let wty = map_go_type_to_wasm(&types[0])?;
            return Some((wty, false, types[0].clone()));
        }
        if types.len() == 2 && types[1] == "error" {
            let wty = map_go_type_to_wasm(&types[0])?;
            return Some((WasmValType::Result(Box::new(wty)), true, types[0].clone()));
        }
        return None;
    }
    let wty = map_go_type_to_wasm(r)?;
    Some((wty, false, r.to_string()))
}

fn map_go_type_to_wasm(raw: &str) -> Option<WasmValType> {
    let t = raw.trim();
    match t {
        "string" => Some(WasmValType::Text),
        "int" | "int64" | "int32" | "int16" | "int8" | "uint" | "uint64" | "uint32" | "uint16"
        | "uint8" | "byte" | "rune" => Some(WasmValType::Whole),
        "float64" | "float32" => Some(WasmValType::Decimal),
        "bool" => Some(WasmValType::Flag),
        _ if t.starts_with("[]") => {
            let inner_raw = t[2..].trim();
            let inner = map_go_exact_container_elem(inner_raw)?;
            Some(WasmValType::List(Box::new(inner)))
        }
        _ if t.starts_with("map[") => {
            let close = t.find(']')?;
            let k_raw = t[4..close].trim();
            let v_raw = t[close + 1..].trim();
            let k = match k_raw {
                "string" => WasmValType::Text,
                "int64" => WasmValType::Whole,
                "bool" => WasmValType::Flag,
                _ => return None,
            };
            let v = map_go_exact_container_elem(v_raw)?;
            Some(WasmValType::Map(Box::new(k), Box::new(v)))
        }
        _ => None,
    }
}

/// Only accepts Go container element types whose native Go type matches the JSON wrapper's Go type
/// directly (so `[]string`, `[]int64`, `map[string]string` pass through without slice/map conversion).
fn map_go_exact_container_elem(raw: &str) -> Option<WasmValType> {
    match raw.trim() {
        "string" => Some(WasmValType::Text),
        "int64" => Some(WasmValType::Whole),
        "float64" => Some(WasmValType::Decimal),
        "bool" => Some(WasmValType::Flag),
        _ if raw.starts_with("[]") => Some(WasmValType::List(Box::new(
            map_go_exact_container_elem(&raw[2..])?,
        ))),
        _ => None,
    }
}

pub(crate) fn go_json_type(ty: &WasmValType) -> String {
    match ty {
        WasmValType::Text => "string".to_string(),
        WasmValType::Whole => "int64".to_string(),
        WasmValType::Decimal => "float64".to_string(),
        WasmValType::Flag => "bool".to_string(),
        WasmValType::Nothing => "struct{}".to_string(),
        WasmValType::List(inner) => format!("[]{}", go_json_type(inner)),
        WasmValType::Map(k, v) => format!("map[{}]{}", go_json_type(k), go_json_type(v)),
        WasmValType::Optional(inner) => format!("*{}", go_json_type(inner)),
        WasmValType::Result(ok) => go_json_type(ok),
    }
}

fn generate_go_wasm_wrapper(import_path: &str, funcs: &[WasmExportedFunc]) -> String {
    let mut out = format!(
        r#"package main

import (
	"encoding/json"
	"unsafe"
	targetpkg {}
)

var inBuf []byte
var outBuf []byte

func packOut(b []byte) uint64 {{
	outBuf = b
	if len(outBuf) == 0 {{
		return 0
	}}
	ptr := uint32(uintptr(unsafe.Pointer(&outBuf[0])))
	return (uint64(ptr) << 32) | uint64(len(outBuf))
}}

func packErr(msg string) uint64 {{
	b, _ := json.Marshal(struct {{
		Err string `json:"err"`
	}}{{Err: msg}})
	return packOut(b)
}}

//go:wasmexport clarity_alloc
func clarityAlloc(size uint32) uint32 {{
	inBuf = make([]byte, size)
	if len(inBuf) == 0 {{
		return 0
	}}
	return uint32(uintptr(unsafe.Pointer(&inBuf[0])))
}}
"#,
        escape_string_literal(import_path)
    );

    for func in funcs {
        out.push_str(&format!(
            "\n//go:wasmexport {}\nfunc {}(ptr uint32, length uint32) uint64 {{\n",
            func.wasm_export,
            to_camel_case(&func.wasm_export)
        ));
        out.push_str("\tin := unsafe.Slice((*byte)(unsafe.Pointer(uintptr(ptr))), length)\n");
        out.push_str("\tvar args struct {\n");
        for (idx, (_, pty)) in func.params.iter().enumerate() {
            out.push_str(&format!(
                "\t\tA{} {} `json:\"a{}\"`\n",
                idx,
                go_json_type(pty),
                idx
            ));
        }
        out.push_str("\t}\n");
        out.push_str("\tif len(in) > 0 {\n\t\tif err := json.Unmarshal(in, &args); err != nil {\n\t\t\treturn packErr(err.Error())\n\t\t}\n\t}\n");

        let mut call_args = Vec::new();
        for (idx, (_, pty)) in func.params.iter().enumerate() {
            let raw_ty = func.raw_param_types.get(idx).map(String::as_str).unwrap_or("");
            let field = format!("args.A{}", idx);
            let expr = if *pty == WasmValType::Whole && !raw_ty.is_empty() && raw_ty != "int64" {
                format!("{}({})", raw_ty, field)
            } else if *pty == WasmValType::Decimal && raw_ty == "float32" {
                format!("float32({})", field)
            } else {
                field
            };
            call_args.push(expr);
        }

        let call_expr = format!("targetpkg.{}({})", func.original_name, call_args.join(", "));
        if func.native_fallible {
            if matches!(&func.return_type, WasmValType::Result(inner) if **inner == WasmValType::Nothing) {
                out.push_str(&format!("\tif err := {}; err != nil {{\n\t\treturn packErr(err.Error())\n\t}}\n", call_expr));
                out.push_str("\treturn packOut([]byte(`{\"ok\":null}`))\n");
            } else {
                out.push_str(&format!("\tres, err := {}\n", call_expr));
                out.push_str("\tif err != nil {\n\t\treturn packErr(err.Error())\n\t}\n");
                let ok_expr = if matches!(&func.return_type, WasmValType::Result(inner) if **inner == WasmValType::Whole)
                    && func.raw_return_type != "int64"
                {
                    "int64(res)"
                } else if matches!(&func.return_type, WasmValType::Result(inner) if **inner == WasmValType::Decimal)
                    && func.raw_return_type == "float32"
                {
                    "float64(res)"
                } else {
                    "res"
                };
                out.push_str(&format!(
                    "\tb, _ := json.Marshal(struct {{ Ok any `json:\"ok\"` }}{{Ok: {}}})\n\treturn packOut(b)\n",
                    ok_expr
                ));
            }
        } else if func.return_type == WasmValType::Nothing {
            out.push_str(&format!("\t{}\n\treturn packOut([]byte(`{{\"ok\":null}}`))\n", call_expr));
        } else {
            out.push_str(&format!("\tres := {}\n", call_expr));
            let ok_expr = if func.return_type == WasmValType::Whole && func.raw_return_type != "int64" {
                "int64(res)"
            } else if func.return_type == WasmValType::Decimal && func.raw_return_type == "float32" {
                "float64(res)"
            } else {
                "res"
            };
            out.push_str(&format!(
                "\tb, _ := json.Marshal(struct {{ Ok any `json:\"ok\"` }}{{Ok: {}}})\n\treturn packOut(b)\n",
                ok_expr
            ));
        }
        out.push_str("}\n");
    }

    out.push_str("\nfunc main() {}\n");
    out
}

// ===========================================================================
// 2. Rust Crate -> WebAssembly (`cdylib` + `wasm32-unknown-unknown` / `wasm32-wasip1`)
// ===========================================================================

fn compile_rust_package_to_wasm(
    pkg_name: &str,
    resolved_rs_file: &Path,
) -> Result<WasmModuleArtifact, String> {
    let rs_canon = fs::canonicalize(resolved_rs_file)
        .unwrap_or_else(|_| resolved_rs_file.to_path_buf());
    let crate_root = find_enclosing_cargo_dir(&rs_canon);
    let crate_name = crate_root
        .as_ref()
        .and_then(|d| read_cargo_package_name(&d.join("Cargo.toml")))
        .unwrap_or_else(|| sanitize_snake(pkg_name));
    let crate_ident = crate_name.replace('-', "_");

    let source = fs::read_to_string(&rs_canon)
        .map_err(|e| format!("Failed to read Rust source '{}': {}", rs_canon.display(), e))?;
    let functions = inspect_rust_exported_funcs(&source);
    if functions.is_empty() {
        return Err(format!(
            "Rust crate '{}' at '{}' has no public top-level functions with Wasm-compatible signatures",
            pkg_name,
            rs_canon.display()
        ));
    }

    // Detect an installed Rust WebAssembly target.
    let (wasm_target, uses_wasi) = detect_installed_rust_wasm_target().ok_or_else(|| {
        format!(
            "Cannot compile Rust crate '{}' to WebAssembly because no Rust wasm32 target is installed. Run `rustup target add wasm32-unknown-unknown` (or `wasm32-wasip1`) and retry.",
            pkg_name
        )
    })?;

    let module_name = sanitize_snake(&crate_ident);
    let cache_key = stable_hash(&format!(
        "rust-v1|{}|{}|{}|{}",
        crate_name,
        wasm_target,
        rs_canon.display(),
        stable_hash(&source)
    ));
    let build_dir = wasm_cache_root().join(format!("rs_{}_{}", module_name, &cache_key[..12]));
    let wasm_path = build_dir.join("module.wasm");

    if !wasm_path.is_file() {
        fs::create_dir_all(build_dir.join("src"))
            .map_err(|e| format!("Failed to create Rust Wasm cache dir: {}", e))?;

        let cargo_toml = if let Some(croot) = &crate_root {
            format!(
                "[package]\nname = \"clarity_wasm_wrapper\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[lib]\ncrate-type = [\"cdylib\"]\n\n[dependencies]\n{} = {{ package = {}, path = {} }}\n",
                crate_ident,
                escape_string_literal(&crate_name),
                escape_string_literal(&croot.to_string_lossy())
            )
        } else {
            fs::write(build_dir.join("src/target_mod.rs"), &source)
                .map_err(|e| format!("Failed to stage Rust file for Wasm: {}", e))?;
            "[package]\nname = \"clarity_wasm_wrapper\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[lib]\ncrate-type = [\"cdylib\"]\n".to_string()
        };

        let target_prefix = if crate_root.is_some() {
            crate_ident.clone()
        } else {
            "target_mod".to_string()
        };
        let lib_rs = generate_rust_wasm_wrapper(&target_prefix, crate_root.is_none(), &functions);

        fs::write(build_dir.join("Cargo.toml"), cargo_toml)
            .map_err(|e| format!("Failed to write Rust Wasm Cargo.toml: {}", e))?;
        fs::write(build_dir.join("src/lib.rs"), lib_rs)
            .map_err(|e| format!("Failed to write Rust Wasm src/lib.rs: {}", e))?;

        let build = Command::new("cargo")
            .args(["build", "--release", "--target", wasm_target])
            .current_dir(&build_dir)
            .output()
            .map_err(|e| format!("Failed to launch cargo for Rust Wasm '{}': {}", pkg_name, e))?;
        if !build.status.success() {
            return Err(format!(
                "Rust Wasm compilation failed for '{}':\n{}",
                pkg_name,
                String::from_utf8_lossy(&build.stderr)
            ));
        }
        let produced = build_dir
            .join("target")
            .join(wasm_target)
            .join("release")
            .join("clarity_wasm_wrapper.wasm");
        fs::copy(&produced, &wasm_path).map_err(|e| {
            format!(
                "Failed to copy compiled Rust Wasm '{}' -> '{}': {}",
                produced.display(),
                wasm_path.display(),
                e
            )
        })?;
    }

    Ok(WasmModuleArtifact {
        module_name,
        source_target: Target::Rust,
        package_name: pkg_name.to_string(),
        source_path: rs_canon,
        wasm_path,
        uses_wasi,
        functions,
    })
}

fn detect_installed_rust_wasm_target() -> Option<(&'static str, bool)> {
    let out = Command::new("rustup")
        .args(["target", "list", "--installed"])
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let text = String::from_utf8_lossy(&out.stdout);
    if text.lines().any(|l| l.trim() == "wasm32-unknown-unknown") {
        return Some(("wasm32-unknown-unknown", false));
    }
    if text.lines().any(|l| l.trim() == "wasm32-wasip1") {
        return Some(("wasm32-wasip1", true));
    }
    None
}

pub(crate) fn find_enclosing_cargo_dir(rs_file: &Path) -> Option<PathBuf> {
    let mut cur = rs_file.parent()?.to_path_buf();
    for _ in 0..4 {
        if cur.join("Cargo.toml").is_file() {
            return Some(cur);
        }
        cur = cur.parent()?.to_path_buf();
    }
    None
}

pub(crate) fn read_cargo_package_name(cargo_toml: &Path) -> Option<String> {
    let raw = fs::read_to_string(cargo_toml).ok()?;
    let mut in_pkg = false;
    for line in raw.lines() {
        let t = line.trim();
        if t.starts_with('[') && t.ends_with(']') {
            in_pkg = t == "[package]";
            continue;
        }
        if in_pkg
            && let Some((k, v)) = t.split_once('=')
            && k.trim() == "name"
        {
            let vt = v.trim();
            if vt.starts_with('"') && vt.ends_with('"') && vt.len() >= 2 {
                return Some(vt[1..vt.len() - 1].to_string());
            }
        }
    }
    None
}

pub fn inspect_rust_exported_funcs(source: &str) -> Vec<WasmExportedFunc> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    let mut skip_cfg_wasm_or_test = false;

    for line in source.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("#[cfg(") {
            if trimmed.contains("test") || trimmed.contains("wasm") {
                skip_cfg_wasm_or_test = true;
            }
            continue;
        }
        if trimmed.starts_with("#[") {
            continue;
        }
        if trimmed.is_empty() || trimmed.starts_with("//") {
            continue;
        }
        if skip_cfg_wasm_or_test {
            skip_cfg_wasm_or_test = false;
            continue;
        }
        let Some(rest) = trimmed.strip_prefix("pub fn ") else {
            continue;
        };
        let Some(lp) = rest.find('(') else {
            continue;
        };
        let name_and_gen = rest[..lp].trim();
        let (raw_name, generics) = if let Some(lt) = name_and_gen.find('<') {
            (name_and_gen[..lt].trim(), &name_and_gen[lt..])
        } else {
            (name_and_gen, "")
        };
        if raw_name.is_empty()
            || !raw_name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        {
            continue;
        }
        let Some(rp) = find_matching_paren(rest, lp) else {
            continue;
        };
        let params_raw = rest[lp + 1..rp].trim();
        let after_rp = rest[rp + 1..].trim();
        let ret_raw = if let Some(arrow) = after_rp.strip_prefix("->") {
            arrow.split('{').next().unwrap_or("").trim()
        } else {
            ""
        };

        let Some(parsed_params) = parse_rust_wasm_params(params_raw, generics) else {
            continue;
        };
        let Some((ret_ty, native_fallible, raw_ret)) = parse_rust_wasm_return(ret_raw) else {
            continue;
        };
        if !seen.insert(raw_name.to_string()) {
            continue;
        }
        let clarity_name = to_clarity_value_name(raw_name);
        let wasm_export = format!("clarity_call_{}", to_snake_case(raw_name));
        out.push(WasmExportedFunc {
            clarity_name,
            original_name: raw_name.to_string(),
            wasm_export,
            params: parsed_params
                .iter()
                .map(|(n, ty, _)| (n.clone(), ty.clone()))
                .collect(),
            return_type: ret_ty,
            raw_param_types: parsed_params.into_iter().map(|(_, _, raw)| raw).collect(),
            native_fallible,
            raw_return_type: raw_ret,
        });
    }
    out
}

fn parse_rust_wasm_params(
    raw: &str,
    generics: &str,
) -> Option<Vec<(String, WasmValType, String)>> {
    if raw.is_empty() {
        return Some(Vec::new());
    }
    let mut str_generic_params = BTreeSet::new();
    if generics.contains("AsRef<str>") {
        // e.g. `<S: AsRef<str>>`
        let inner = generics
            .strip_prefix('<')
            .and_then(|s| s.strip_suffix('>'))
            .unwrap_or(generics);
        for part in split_commas_top_level(inner) {
            if let Some((gname, bound)) = part.split_once(':')
                && bound.contains("AsRef<str>")
            {
                str_generic_params.insert(gname.trim().to_string());
            }
        }
    }
    let mut out = Vec::new();
    for part in split_commas_top_level(raw) {
        let p = part.trim();
        if p.is_empty() {
            continue;
        }
        if p.contains("self") {
            return None;
        }
        let (pname, pty_raw) = p.split_once(':')?;
        let pname = pname.trim().trim_start_matches("mut ").trim();
        let pty = pty_raw.trim();
        let wty = if str_generic_params.contains(pty) || pty.contains("impl AsRef<str>") {
            WasmValType::Text
        } else {
            map_rust_type_to_wasm(pty)?
        };
        out.push((to_clarity_value_name(pname), wty, pty.to_string()));
    }
    Some(out)
}

fn parse_rust_wasm_return(raw: &str) -> Option<(WasmValType, bool, String)> {
    let r = raw.trim();
    if r.is_empty() || r == "()" {
        return Some((WasmValType::Nothing, false, "()".to_string()));
    }
    if let Some(inner) = r.strip_prefix("Result<").and_then(|s| s.strip_suffix('>')) {
        let parts = split_commas_top_level(inner);
        let ok_raw = parts.first()?.trim();
        let ok_ty = if ok_raw == "()" {
            WasmValType::Nothing
        } else {
            map_rust_type_to_wasm(ok_raw)?
        };
        return Some((
            WasmValType::Result(Box::new(ok_ty)),
            true,
            ok_raw.to_string(),
        ));
    }
    let wty = map_rust_type_to_wasm(r)?;
    Some((wty, false, r.to_string()))
}

fn map_rust_type_to_wasm(raw: &str) -> Option<WasmValType> {
    let t = raw.trim();
    match t {
        "String" | "&str" | "&'static str" => Some(WasmValType::Text),
        "i64" | "i32" | "i16" | "i8" | "isize" | "u64" | "u32" | "u16" | "u8" | "usize" => {
            Some(WasmValType::Whole)
        }
        "f64" | "f32" => Some(WasmValType::Decimal),
        "bool" => Some(WasmValType::Flag),
        _ if t.starts_with("Vec<") && t.ends_with('>') => {
            let inner = map_rust_type_to_wasm(&t[4..t.len() - 1])?;
            Some(WasmValType::List(Box::new(inner)))
        }
        _ if t.starts_with("Option<") && t.ends_with('>') => {
            let inner = map_rust_type_to_wasm(&t[7..t.len() - 1])?;
            Some(WasmValType::Optional(Box::new(inner)))
        }
        _ => None,
    }
}

fn generate_rust_wasm_wrapper(
    target_prefix: &str,
    include_local_mod: bool,
    funcs: &[WasmExportedFunc],
) -> String {
    let mut out = String::new();
    if include_local_mod {
        out.push_str("mod target_mod;\n\n");
    }
    out.push_str(RUST_WASM_WRAPPER_PRELUDE);
    for func in funcs {
        out.push_str(&format!(
            "\n#[unsafe(no_mangle)]\npub extern \"C\" fn {}(ptr: u32, len: u32) -> u64 {{\n",
            func.wasm_export
        ));
        out.push_str("    let input = unsafe { read_input(ptr, len) };\n");
        out.push_str("    let obj = match parse_json_obj(input) {\n        Ok(o) => o,\n        Err(e) => return pack_err(&e),\n    };\n");
        let mut call_args = Vec::new();
        for (idx, (_, pty)) in func.params.iter().enumerate() {
            let key = format!("a{}", idx);
            let raw_ty = func.raw_param_types.get(idx).map(String::as_str).unwrap_or("");
            match pty {
                WasmValType::Text => {
                    out.push_str(&format!(
                        "    let a{idx} = match get_str(&obj, \"{key}\") {{ Ok(v) => v, Err(e) => return pack_err(&e) }};\n"
                    ));
                    if raw_ty.starts_with('&') {
                        call_args.push(format!("a{}.as_str()", idx));
                    } else {
                        call_args.push(format!("a{}", idx));
                    }
                }
                WasmValType::Whole => {
                    out.push_str(&format!(
                        "    let a{idx} = match get_i64(&obj, \"{key}\") {{ Ok(v) => v, Err(e) => return pack_err(&e) }};\n"
                    ));
                    if !raw_ty.is_empty() && raw_ty != "i64" {
                        call_args.push(format!("a{} as {}", idx, raw_ty));
                    } else {
                        call_args.push(format!("a{}", idx));
                    }
                }
                WasmValType::Decimal => {
                    out.push_str(&format!(
                        "    let a{idx} = match get_f64(&obj, \"{key}\") {{ Ok(v) => v, Err(e) => return pack_err(&e) }};\n"
                    ));
                    if raw_ty == "f32" {
                        call_args.push(format!("a{} as f32", idx));
                    } else {
                        call_args.push(format!("a{}", idx));
                    }
                }
                WasmValType::Flag => {
                    out.push_str(&format!(
                        "    let a{idx} = match get_bool(&obj, \"{key}\") {{ Ok(v) => v, Err(e) => return pack_err(&e) }};\n"
                    ));
                    call_args.push(format!("a{}", idx));
                }
                _ => {
                    out.push_str("    return pack_err(\"Unsupported Wasm argument type\");\n");
                }
            }
        }
        let call = format!(
            "{}::{}({})",
            target_prefix,
            func.original_name,
            call_args.join(", ")
        );
        if func.native_fallible {
            out.push_str(&format!(
                "    match {} {{\n        Ok(v) => pack_ok_json(&encode_val(&v)),\n        Err(e) => pack_err(&format!(\"{{}}\", e)),\n    }}\n",
                call
            ));
        } else if func.return_type == WasmValType::Nothing {
            out.push_str(&format!("    {};\n    pack_ok_json(\"null\")\n", call));
        } else {
            out.push_str(&format!("    let res = {};\n", call));
            out.push_str("    pack_ok_json(&encode_val(&res))\n");
        }
        out.push_str("}\n");
    }
    out
}

const RUST_WASM_WRAPPER_PRELUDE: &str = r#"use std::cell::RefCell;

thread_local! {
    static IN_BUF: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
    static OUT_BUF: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

#[unsafe(no_mangle)]
pub extern "C" fn clarity_alloc(size: u32) -> u32 {
    IN_BUF.with(|cell| {
        let mut buf = cell.borrow_mut();
        buf.clear();
        buf.resize(size as usize, 0);
        if buf.is_empty() { 0 } else { buf.as_mut_ptr() as u32 }
    })
}

unsafe fn read_input<'a>(ptr: u32, len: u32) -> &'a str {
    if len == 0 {
        return "{}";
    }
    let slice = unsafe { std::slice::from_raw_parts(ptr as *const u8, len as usize) };
    std::str::from_utf8(slice).unwrap_or("{}")
}

fn pack_bytes(bytes: Vec<u8>) -> u64 {
    OUT_BUF.with(|cell| {
        let mut buf = cell.borrow_mut();
        *buf = bytes;
        if buf.is_empty() {
            0
        } else {
            let ptr = buf.as_ptr() as u32;
            ((ptr as u64) << 32) | (buf.len() as u64)
        }
    })
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn pack_ok_json(val_json: &str) -> u64 {
    pack_bytes(format!("{{\"ok\":{}}}", val_json).into_bytes())
}

fn pack_err(msg: &str) -> u64 {
    pack_bytes(format!("{{\"err\":{}}}", json_escape(msg)).into_bytes())
}

trait EncodeJson {
    fn encode_json(&self) -> String;
}
impl EncodeJson for String { fn encode_json(&self) -> String { json_escape(self) } }
impl EncodeJson for &str { fn encode_json(&self) -> String { json_escape(self) } }
impl EncodeJson for i64 { fn encode_json(&self) -> String { self.to_string() } }
impl EncodeJson for i32 { fn encode_json(&self) -> String { self.to_string() } }
impl EncodeJson for usize { fn encode_json(&self) -> String { self.to_string() } }
impl EncodeJson for u64 { fn encode_json(&self) -> String { self.to_string() } }
impl EncodeJson for u32 { fn encode_json(&self) -> String { self.to_string() } }
impl EncodeJson for f64 { fn encode_json(&self) -> String { self.to_string() } }
impl EncodeJson for f32 { fn encode_json(&self) -> String { (*self as f64).to_string() } }
impl EncodeJson for bool { fn encode_json(&self) -> String { if *self { "true" } else { "false" }.to_string() } }
impl EncodeJson for () { fn encode_json(&self) -> String { "null".to_string() } }
impl<T: EncodeJson> EncodeJson for Option<T> {
    fn encode_json(&self) -> String {
        match self { Some(v) => v.encode_json(), None => "null".to_string() }
    }
}
impl<T: EncodeJson> EncodeJson for Vec<T> {
    fn encode_json(&self) -> String {
        let items: Vec<String> = self.iter().map(|v| v.encode_json()).collect();
        format!("[{}]", items.join(","))
    }
}
fn encode_val<T: EncodeJson>(v: &T) -> String { v.encode_json() }

enum JVal { Str(String), Prim(String) }

fn parse_json_obj(s: &str) -> Result<Vec<(String, JVal)>, String> {
    let bytes = s.as_bytes();
    let mut pos = 0usize;
    let skip = |p: &mut usize| {
        while *p < bytes.len() && bytes[*p].is_ascii_whitespace() { *p += 1; }
    };
    let parse_str = |p: &mut usize| -> Result<String, String> {
        if bytes.get(*p) != Some(&b'"') { return Err("expected string".into()); }
        *p += 1;
        let mut out = String::new();
        while *p < bytes.len() {
            let b = bytes[*p];
            if b == b'"' { *p += 1; return Ok(out); }
            if b == b'\\' {
                *p += 1;
                let esc = *bytes.get(*p).ok_or("eof")?;
                *p += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    other => out.push(other as char),
                }
            } else {
                let ch = s[*p..].chars().next().unwrap();
                out.push(ch);
                *p += ch.len_utf8();
            }
        }
        Err("unterminated string".into())
    };
    skip(&mut pos);
    if bytes.get(pos) != Some(&b'{') { return Ok(Vec::new()); }
    pos += 1;
    let mut entries = Vec::new();
    loop {
        skip(&mut pos);
        if bytes.get(pos) == Some(&b'}') || pos >= bytes.len() { break; }
        let k = parse_str(&mut pos)?;
        skip(&mut pos);
        if bytes.get(pos) != Some(&b':') { return Err("expected ':'".into()); }
        pos += 1;
        skip(&mut pos);
        let val = if bytes.get(pos) == Some(&b'"') {
            JVal::Str(parse_str(&mut pos)?)
        } else {
            let start = pos;
            while pos < bytes.len() && !matches!(bytes[pos], b',' | b'}' | b' ' | b'\n' | b'\r' | b'\t') {
                pos += 1;
            }
            JVal::Prim(s[start..pos].to_string())
        };
        entries.push((k, val));
        skip(&mut pos);
        if bytes.get(pos) == Some(&b',') { pos += 1; }
    }
    Ok(entries)
}

fn get_str(obj: &[(String, JVal)], key: &str) -> Result<String, String> {
    match obj.iter().find(|(k, _)| k == key) {
        Some((_, JVal::Str(s))) => Ok(s.clone()),
        _ => Err(format!("missing string arg '{}'", key)),
    }
}
fn get_i64(obj: &[(String, JVal)], key: &str) -> Result<i64, String> {
    match obj.iter().find(|(k, _)| k == key) {
        Some((_, JVal::Prim(p))) => p.parse::<i64>().map_err(|e| e.to_string()),
        _ => Err(format!("missing integer arg '{}'", key)),
    }
}
fn get_f64(obj: &[(String, JVal)], key: &str) -> Result<f64, String> {
    match obj.iter().find(|(k, _)| k == key) {
        Some((_, JVal::Prim(p))) => p.parse::<f64>().map_err(|e| e.to_string()),
        _ => Err(format!("missing decimal arg '{}'", key)),
    }
}
fn get_bool(obj: &[(String, JVal)], key: &str) -> Result<bool, String> {
    match obj.iter().find(|(k, _)| k == key) {
        Some((_, JVal::Prim(p))) => Ok(p == "true"),
        _ => Err(format!("missing bool arg '{}'", key)),
    }
}
"#;

// ===========================================================================
// 3. Target-Language Host Runtimes & Module Wrappers (TS, Go, Rust)
// ===========================================================================

pub(crate) fn ts_type_for_wasm(ty: &WasmValType) -> String {
    match ty {
        WasmValType::Text => "string".to_string(),
        WasmValType::Whole | WasmValType::Decimal => "number".to_string(),
        WasmValType::Flag => "boolean".to_string(),
        WasmValType::Nothing => "void".to_string(),
        WasmValType::List(inner) => format!("Array<{}>", ts_type_for_wasm(inner)),
        WasmValType::Map(k, v) => {
            format!("Map<{}, {}>", ts_type_for_wasm(k), ts_type_for_wasm(v))
        }
        WasmValType::Optional(inner) => {
            format!("ClarityOption<{}>", ts_type_for_wasm(inner))
        }
        WasmValType::Result(ok) => format!("Result<{}, string>", ts_type_for_wasm(ok)),
    }
}

/// Emits a self-contained TypeScript module that loads `artifact.wasm_path` synchronously via
/// Node's built-in `WebAssembly` (and `node:wasi` when required) with zero external packages.
pub fn emit_ts_wasm_module(artifact: &WasmModuleArtifact, in_place: bool) -> String {
    let runtime_spec = if in_place {
        "clarity:runtime"
    } else {
        "./_clarity_runtime.js"
    };
    let mut out = format!(
        "// @generated by clarity (Wasm opt-in bridge for {}: {})\n",
        artifact.source_target.as_str(),
        artifact.package_name
    );
    out.push_str("import * as __fs from \"node:fs\";\n");
    if artifact.uses_wasi {
        out.push_str("import { WASI as __ClarityWASI } from \"node:wasi\";\n");
    }
    out.push_str(&format!(
        "import {{ ok, err, Result, type ClarityOption, claritySome, clarityNone }} from {};\n\n",
        escape_string_literal(runtime_spec)
    ));
    out.push_str(&format!(
        "const __WASM_PATH = {};\n",
        escape_string_literal(&artifact.wasm_path.to_string_lossy())
    ));
    out.push_str("let __wasmExports: Record<string, any> | null = null;\n");
    out.push_str("function __getWasm(): Record<string, any> {\n");
    out.push_str("  if (__wasmExports !== null) return __wasmExports;\n");
    out.push_str("  const bytes = __fs.readFileSync(__WASM_PATH);\n");
    out.push_str("  const mod = new WebAssembly.Module(bytes);\n");
    if artifact.uses_wasi {
        out.push_str("  const wasi = new __ClarityWASI({ version: \"preview1\" });\n");
        out.push_str("  const inst = new WebAssembly.Instance(mod, wasi.getImportObject() as WebAssembly.Imports);\n");
        out.push_str("  wasi.initialize(inst);\n");
    } else {
        out.push_str("  const inst = new WebAssembly.Instance(mod, {});\n");
    }
    out.push_str("  __wasmExports = inst.exports as Record<string, any>;\n");
    out.push_str("  return __wasmExports;\n");
    out.push_str("}\n\n");

    out.push_str(
        r#"function __callWasmRaw(exportName: string, argsObj: Record<string, unknown>): { ok?: unknown; err?: string } {
  const exp = __getWasm();
  const payload = Buffer.from(JSON.stringify(argsObj), "utf8");
  const ptr = Number(exp.clarity_alloc(payload.length)) >>> 0;
  const mem = exp.memory as WebAssembly.Memory;
  new Uint8Array(mem.buffer, ptr, payload.length).set(payload);
  const packed = BigInt(exp[exportName](ptr, payload.length));
  const outPtr = Number((packed >> 32n) & 0xffffffffn) >>> 0;
  const outLen = Number(packed & 0xffffffffn) >>> 0;
  if (outLen === 0) return { ok: undefined };
  const text = Buffer.from(new Uint8Array(mem.buffer, outPtr, outLen)).toString("utf8");
  return JSON.parse(text);
}
"#,
    );

    for func in &artifact.functions {
        let params: Vec<String> = func
            .params
            .iter()
            .map(|(n, ty)| format!("{}: {}", n, ts_type_for_wasm(ty)))
            .collect();
        let ret_ts = ts_type_for_wasm(&func.return_type);
        let arg_entries: Vec<String> = func
            .params
            .iter()
            .enumerate()
            .map(|(idx, (n, ty))| {
                if matches!(ty, WasmValType::Map(_, _)) {
                    format!("a{}: Object.fromEntries({})", idx, n)
                } else {
                    format!("a{}: {}", idx, n)
                }
            })
            .collect();

        out.push_str(&format!(
            "\nexport function {}({}): {} {{\n",
            func.clarity_name,
            params.join(", "),
            ret_ts
        ));
        out.push_str(&format!(
            "  const __res = __callWasmRaw({}, {{ {} }});\n",
            escape_string_literal(&func.wasm_export),
            arg_entries.join(", ")
        ));
        match &func.return_type {
            WasmValType::Result(_) => {
                out.push_str("  if (typeof __res.err === \"string\") return err(__res.err);\n");
                out.push_str(&format!("  return ok(__res.ok as any);\n"));
            }
            WasmValType::Optional(_) => {
                out.push_str("  if (typeof __res.err === \"string\") throw new Error(__res.err);\n");
                out.push_str("  return __res.ok === null || __res.ok === undefined ? clarityNone() : claritySome(__res.ok as any);\n");
            }
            WasmValType::Nothing => {
                out.push_str("  if (typeof __res.err === \"string\") throw new Error(__res.err);\n");
            }
            WasmValType::Map(_, _) => {
                out.push_str("  if (typeof __res.err === \"string\") throw new Error(__res.err);\n");
                out.push_str(&format!(
                    "  return new Map(Object.entries((__res.ok ?? {{}}) as Record<string, any>)) as {};\n",
                    ret_ts
                ));
            }
            _ => {
                out.push_str("  if (typeof __res.err === \"string\") throw new Error(__res.err);\n");
                out.push_str(&format!("  return __res.ok as {};\n", ret_ts));
            }
        }
        out.push_str("}\n");
        if func.original_name != func.clarity_name {
            out.push_str(&format!(
                "export {{ {} as {} }};\n",
                func.clarity_name, func.original_name
            ));
        }
    }

    out
}

pub const WAZERO_GO_MODULE: &str = "github.com/tetratelabs/wazero";
pub const WAZERO_GO_VERSION: &str = "v1.9.0";

pub fn runtime_go_wasm_source() -> &'static str {
    RUNTIME_GO_WASM
}

const RUNTIME_GO_WASM: &str = r#"package clarityrt

import (
	"context"
	"encoding/json"
	"fmt"
	"os"
	"sync"

	"github.com/tetratelabs/wazero"
	"github.com/tetratelabs/wazero/api"
	"github.com/tetratelabs/wazero/imports/wasi_snapshot_preview1"
)

type WasmModule struct {
	mu  sync.Mutex
	ctx context.Context
	rt  wazero.Runtime
	mod api.Module
}

func LoadWasmModule(wasmPath string, usesWasi bool) *WasmModule {
	ctx := context.Background()
	rt := wazero.NewRuntime(ctx)
	if usesWasi {
		wasi_snapshot_preview1.MustInstantiate(ctx, rt)
	}
	bytes, err := os.ReadFile(wasmPath)
	if err != nil {
		panic(fmt.Sprintf("clarity wasm: failed to read %s: %v", wasmPath, err))
	}
	cfg := wazero.NewModuleConfig().WithStartFunctions("_initialize")
	if !usesWasi {
		cfg = wazero.NewModuleConfig()
	}
	mod, err := rt.InstantiateWithConfig(ctx, bytes, cfg)
	if err != nil {
		panic(fmt.Sprintf("clarity wasm: failed to instantiate %s: %v", wasmPath, err))
	}
	return &WasmModule{ctx: ctx, rt: rt, mod: mod}
}

func (w *WasmModule) callRaw(exportName string, args map[string]any) ([]byte, error) {
	w.mu.Lock()
	defer w.mu.Unlock()
	payload, err := json.Marshal(args)
	if err != nil {
		return nil, err
	}
	allocFn := w.mod.ExportedFunction("clarity_alloc")
	if allocFn == nil {
		return nil, fmt.Errorf("clarity wasm: missing clarity_alloc export")
	}
	resPtr, err := allocFn.Call(w.ctx, uint64(len(payload)))
	if err != nil {
		return nil, err
	}
	inPtr := uint32(resPtr[0])
	if len(payload) > 0 && !w.mod.Memory().Write(inPtr, payload) {
		return nil, fmt.Errorf("clarity wasm: failed to write input buffer")
	}
	callFn := w.mod.ExportedFunction(exportName)
	if callFn == nil {
		return nil, fmt.Errorf("clarity wasm: missing export %s", exportName)
	}
	packedRes, err := callFn.Call(w.ctx, uint64(inPtr), uint64(len(payload)))
	if err != nil {
		return nil, err
	}
	packed := packedRes[0]
	outPtr := uint32(packed >> 32)
	outLen := uint32(packed & 0xffffffff)
	if outLen == 0 {
		return []byte(`{"ok":null}`), nil
	}
	outBytes, ok := w.mod.Memory().Read(outPtr, outLen)
	if !ok {
		return nil, fmt.Errorf("clarity wasm: failed to read output buffer")
	}
	cp := make([]byte, len(outBytes))
	copy(cp, outBytes)
	return cp, nil
}

func CallWasm[T any](w *WasmModule, exportName string, args map[string]any) T {
	raw, err := w.callRaw(exportName, args)
	if err != nil {
		panic(err)
	}
	var env struct {
		Ok  T       `json:"ok"`
		Err *string `json:"err"`
	}
	if err := json.Unmarshal(raw, &env); err != nil {
		panic(err)
	}
	if env.Err != nil {
		panic(*env.Err)
	}
	return env.Ok
}

func CallWasmResult[T any](w *WasmModule, exportName string, args map[string]any) Result[T, string] {
	raw, err := w.callRaw(exportName, args)
	if err != nil {
		return Err[T, string](err.Error())
	}
	var env struct {
		Ok  T       `json:"ok"`
		Err *string `json:"err"`
	}
	if err := json.Unmarshal(raw, &env); err != nil {
		return Err[T, string](err.Error())
	}
	if env.Err != nil {
		return Err[T, string](*env.Err)
	}
	return Ok[T, string](env.Ok)
}

func CallWasmVoid(w *WasmModule, exportName string, args map[string]any) {
	raw, err := w.callRaw(exportName, args)
	if err != nil {
		panic(err)
	}
	var env struct {
		Err *string `json:"err"`
	}
	if err := json.Unmarshal(raw, &env); err == nil && env.Err != nil {
		panic(*env.Err)
	}
}
"#;

pub(crate) fn go_type_for_wasm(ty: &WasmValType) -> String {
    match ty {
        WasmValType::Text => "string".to_string(),
        WasmValType::Whole => "int64".to_string(),
        WasmValType::Decimal => "float64".to_string(),
        WasmValType::Flag => "bool".to_string(),
        WasmValType::Nothing => "".to_string(),
        WasmValType::List(inner) => format!("[]{}", go_type_for_wasm(inner)),
        WasmValType::Map(k, v) => format!("map[{}]{}", go_type_for_wasm(k), go_type_for_wasm(v)),
        WasmValType::Optional(inner) => format!("clarityrt.Option[{}]", go_type_for_wasm(inner)),
        WasmValType::Result(ok) => {
            let ok_s = if **ok == WasmValType::Nothing {
                "struct{}".to_string()
            } else {
                go_type_for_wasm(ok)
            };
            format!("clarityrt.Result[{}, string]", ok_s)
        }
    }
}

pub fn emit_go_wasm_module(
    artifact: &WasmModuleArtifact,
    pkg_name: &str,
    runtime_import: &str,
) -> String {
    let mut out = format!(
        "// @generated by clarity (Wasm opt-in bridge for {}: {})\npackage {}\n\nimport (\n\t\"sync\"\n\t{}\n)\n\n",
        artifact.source_target.as_str(),
        artifact.package_name,
        pkg_name,
        escape_string_literal(runtime_import)
    );
    out.push_str("var (\n\t__wasmOnce sync.Once\n\t__wasmInst *clarityrt.WasmModule\n)\n\n");
    out.push_str(&format!(
        "func __getWasm() *clarityrt.WasmModule {{\n\t__wasmOnce.Do(func() {{\n\t\t__wasmInst = clarityrt.LoadWasmModule({}, {})\n\t}})\n\treturn __wasmInst\n}}\n",
        escape_string_literal(&artifact.wasm_path.to_string_lossy()),
        if artifact.uses_wasi { "true" } else { "false" }
    ));

    for func in &artifact.functions {
        let fn_ident = to_pascal_case(&func.clarity_name);
        let params: Vec<String> = func
            .params
            .iter()
            .enumerate()
            .map(|(i, (_, ty))| format!("p{} {}", i, go_type_for_wasm(ty)))
            .collect();
        let ret_sig = if func.return_type == WasmValType::Nothing {
            String::new()
        } else {
            format!(" {}", go_type_for_wasm(&func.return_type))
        };
        let arg_entries: Vec<String> = func
            .params
            .iter()
            .enumerate()
            .map(|(i, _)| format!("\"a{}\": p{}", i, i))
            .collect();
        out.push_str(&format!(
            "\nfunc {}({}){} {{\n",
            fn_ident,
            params.join(", "),
            ret_sig
        ));
        let args_map = format!("map[string]any{{{}}}", arg_entries.join(", "));
        match &func.return_type {
            WasmValType::Nothing => {
                out.push_str(&format!(
                    "\tclarityrt.CallWasmVoid(__getWasm(), {}, {})\n",
                    escape_string_literal(&func.wasm_export),
                    args_map
                ));
            }
            WasmValType::Result(ok) => {
                let ok_s = if **ok == WasmValType::Nothing {
                    "struct{}".to_string()
                } else {
                    go_type_for_wasm(ok)
                };
                out.push_str(&format!(
                    "\treturn clarityrt.CallWasmResult[{}](__getWasm(), {}, {})\n",
                    ok_s,
                    escape_string_literal(&func.wasm_export),
                    args_map
                ));
            }
            WasmValType::Optional(inner) => {
                let inner_s = go_type_for_wasm(inner);
                out.push_str(&format!(
                    "\tv := clarityrt.CallWasm[*{}](__getWasm(), {}, {})\n\tif v == nil {{\n\t\treturn clarityrt.None[{}] ()\n\t}}\n\treturn clarityrt.Some(*v)\n",
                    inner_s,
                    escape_string_literal(&func.wasm_export),
                    args_map,
                    inner_s
                ));
            }
            _ => {
                out.push_str(&format!(
                    "\treturn clarityrt.CallWasm[{}](__getWasm(), {}, {})\n",
                    go_type_for_wasm(&func.return_type),
                    escape_string_literal(&func.wasm_export),
                    args_map
                ));
            }
        }
        out.push_str("}\n");
    }

    out
}

pub fn runtime_rs_wasm_source() -> &'static str {
    RUNTIME_RS_WASM
}

const RUNTIME_RS_WASM: &str = r#"use std::sync::Mutex;
use serde::de::DeserializeOwned;
use serde_json::Value;
use wasmi::{Caller, Engine, Instance, Linker, Module, Store};

pub struct ClarityWasmModule {
    inner: Mutex<(Store<()>, Instance)>,
}

impl ClarityWasmModule {
    pub fn load(wasm_path: &str, uses_wasi: bool) -> Self {
        let engine = Engine::default();
        let bytes = std::fs::read(wasm_path)
            .unwrap_or_else(|e| panic!("clarity wasm: failed to read '{}': {}", wasm_path, e));
        let module = Module::new(&engine, &bytes[..])
            .unwrap_or_else(|e| panic!("clarity wasm: failed to compile '{}': {}", wasm_path, e));
        let mut store = Store::new(&engine, ());
        let mut linker = <Linker<()>>::new(&engine);
        if uses_wasi {
            register_minimal_wasi(&mut linker);
        }
        let instance = linker
            .instantiate_and_start(&mut store, &module)
            .unwrap_or_else(|e| panic!("clarity wasm: failed to instantiate '{}': {}", wasm_path, e));
        if uses_wasi {
            if let Ok(init_fn) = instance.get_typed_func::<(), ()>(&store, "_initialize") {
                init_fn
                    .call(&mut store, ())
                    .unwrap_or_else(|e| panic!("clarity wasm: _initialize failed: {}", e));
            }
        }
        Self {
            inner: Mutex::new((store, instance)),
        }
    }

    fn call_raw(&self, export_name: &str, args: &Value) -> Result<Value, String> {
        let mut guard = self.inner.lock().map_err(|_| "wasm mutex poisoned".to_string())?;
        let (store, instance) = &mut *guard;
        let payload = serde_json::to_vec(args).map_err(|e| e.to_string())?;
        let alloc_fn = instance
            .get_typed_func::<u32, u32>(&*store, "clarity_alloc")
            .map_err(|e| format!("missing clarity_alloc: {}", e))?;
        let in_ptr = alloc_fn
            .call(&mut *store, payload.len() as u32)
            .map_err(|e| e.to_string())?;
        let memory = instance
            .get_memory(&*store, "memory")
            .ok_or_else(|| "missing wasm memory export".to_string())?;
        if !payload.is_empty() {
            memory
                .write(&mut *store, in_ptr as usize, &payload)
                .map_err(|e| e.to_string())?;
        }
        let call_fn = instance
            .get_typed_func::<(u32, u32), u64>(&*store, export_name)
            .map_err(|e| format!("missing export '{}': {}", export_name, e))?;
        let packed = call_fn
            .call(&mut *store, (in_ptr, payload.len() as u32))
            .map_err(|e| e.to_string())?;
        let out_ptr = ((packed >> 32) & 0xffff_ffff) as usize;
        let out_len = (packed & 0xffff_ffff) as usize;
        if out_len == 0 {
            return Ok(serde_json::json!({"ok": null}));
        }
        let mut out_buf = vec![0u8; out_len];
        memory
            .read(&*store, out_ptr, &mut out_buf)
            .map_err(|e| e.to_string())?;
        serde_json::from_slice(&out_buf).map_err(|e| e.to_string())
    }

    pub fn call<T: DeserializeOwned>(&self, export_name: &str, args: &Value) -> T {
        let env = self
            .call_raw(export_name, args)
            .unwrap_or_else(|e| panic!("clarity wasm call '{}' failed: {}", export_name, e));
        if let Some(err) = env.get("err").and_then(|v| v.as_str()) {
            panic!("clarity wasm '{}' returned error: {}", export_name, err);
        }
        let ok_val = env.get("ok").cloned().unwrap_or(Value::Null);
        serde_json::from_value(ok_val)
            .unwrap_or_else(|e| panic!("clarity wasm '{}' decode error: {}", export_name, e))
    }

    pub fn call_result<T: DeserializeOwned>(
        &self,
        export_name: &str,
        args: &Value,
    ) -> Result<T, String> {
        let env = self.call_raw(export_name, args)?;
        if let Some(err) = env.get("err").and_then(|v| v.as_str()) {
            return Err(err.to_string());
        }
        let ok_val = env.get("ok").cloned().unwrap_or(Value::Null);
        serde_json::from_value(ok_val).map_err(|e| e.to_string())
    }

    pub fn call_void(&self, export_name: &str, args: &Value) {
        let env = self
            .call_raw(export_name, args)
            .unwrap_or_else(|e| panic!("clarity wasm call '{}' failed: {}", export_name, e));
        if let Some(err) = env.get("err").and_then(|v| v.as_str()) {
            panic!("clarity wasm '{}' returned error: {}", export_name, err);
        }
    }
}

fn register_minimal_wasi(linker: &mut Linker<()>) {
    let _ = linker.func_wrap(
        "wasi_snapshot_preview1",
        "args_sizes_get",
        |mut caller: Caller<'_, ()>, argc_ptr: i32, argv_buf_size_ptr: i32| -> i32 {
            if let Some(mem) = caller.get_export("memory").and_then(|e| e.into_memory()) {
                let _ = mem.write(&mut caller, argc_ptr as usize, &0u32.to_le_bytes());
                let _ = mem.write(&mut caller, argv_buf_size_ptr as usize, &0u32.to_le_bytes());
            }
            0
        },
    );
    let _ = linker.func_wrap(
        "wasi_snapshot_preview1",
        "args_get",
        |_caller: Caller<'_, ()>, _argv: i32, _argv_buf: i32| -> i32 { 0 },
    );
    let _ = linker.func_wrap(
        "wasi_snapshot_preview1",
        "environ_sizes_get",
        |mut caller: Caller<'_, ()>, count_ptr: i32, size_ptr: i32| -> i32 {
            if let Some(mem) = caller.get_export("memory").and_then(|e| e.into_memory()) {
                let _ = mem.write(&mut caller, count_ptr as usize, &0u32.to_le_bytes());
                let _ = mem.write(&mut caller, size_ptr as usize, &0u32.to_le_bytes());
            }
            0
        },
    );
    let _ = linker.func_wrap(
        "wasi_snapshot_preview1",
        "environ_get",
        |_caller: Caller<'_, ()>, _env: i32, _env_buf: i32| -> i32 { 0 },
    );
    let _ = linker.func_wrap(
        "wasi_snapshot_preview1",
        "clock_time_get",
        |mut caller: Caller<'_, ()>, _id: i32, _prec: i64, out_ptr: i32| -> i32 {
            if let Some(mem) = caller.get_export("memory").and_then(|e| e.into_memory()) {
                let now = std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .map(|d| d.as_nanos() as u64)
                    .unwrap_or(0);
                let _ = mem.write(&mut caller, out_ptr as usize, &now.to_le_bytes());
            }
            0
        },
    );
    let _ = linker.func_wrap(
        "wasi_snapshot_preview1",
        "random_get",
        |mut caller: Caller<'_, ()>, ptr: i32, len: i32| -> i32 {
            if let Some(mem) = caller.get_export("memory").and_then(|e| e.into_memory()) {
                let mut state: u64 = 0x9e37_79b9_7f4a_7c15;
                let mut buf = vec![0u8; len.max(0) as usize];
                for b in &mut buf {
                    state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
                    *b = (state >> 56) as u8;
                }
                let _ = mem.write(&mut caller, ptr as usize, &buf);
            }
            0
        },
    );
    let _ = linker.func_wrap(
        "wasi_snapshot_preview1",
        "fd_write",
        |mut caller: Caller<'_, ()>, _fd: i32, iovs_ptr: i32, iovs_len: i32, nwritten_ptr: i32| -> i32 {
            let mut total: u32 = 0;
            if let Some(mem) = caller.get_export("memory").and_then(|e| e.into_memory()) {
                for i in 0..iovs_len.max(0) as usize {
                    let mut len_bytes = [0u8; 4];
                    if mem.read(&caller, iovs_ptr as usize + i * 8 + 4, &mut len_bytes).is_ok() {
                        total = total.wrapping_add(u32::from_le_bytes(len_bytes));
                    }
                }
                let _ = mem.write(&mut caller, nwritten_ptr as usize, &total.to_le_bytes());
            }
            0
        },
    );
    let _ = linker.func_wrap(
        "wasi_snapshot_preview1",
        "fd_read",
        |mut caller: Caller<'_, ()>, _fd: i32, _iovs: i32, _iovs_len: i32, nread_ptr: i32| -> i32 {
            if let Some(mem) = caller.get_export("memory").and_then(|e| e.into_memory()) {
                let _ = mem.write(&mut caller, nread_ptr as usize, &0u32.to_le_bytes());
            }
            0
        },
    );
    let _ = linker.func_wrap(
        "wasi_snapshot_preview1",
        "fd_close",
        |_caller: Caller<'_, ()>, _fd: i32| -> i32 { 0 },
    );
    let _ = linker.func_wrap(
        "wasi_snapshot_preview1",
        "fd_fdstat_get",
        |mut caller: Caller<'_, ()>, _fd: i32, stat_ptr: i32| -> i32 {
            if let Some(mem) = caller.get_export("memory").and_then(|e| e.into_memory()) {
                let _ = mem.write(&mut caller, stat_ptr as usize, &[0u8; 24]);
            }
            0
        },
    );
    let _ = linker.func_wrap(
        "wasi_snapshot_preview1",
        "fd_fdstat_set_flags",
        |_caller: Caller<'_, ()>, _fd: i32, _flags: i32| -> i32 { 0 },
    );
    let _ = linker.func_wrap(
        "wasi_snapshot_preview1",
        "fd_filestat_get",
        |mut caller: Caller<'_, ()>, _fd: i32, buf_ptr: i32| -> i32 {
            if let Some(mem) = caller.get_export("memory").and_then(|e| e.into_memory()) {
                let _ = mem.write(&mut caller, buf_ptr as usize, &[0u8; 64]);
            }
            0
        },
    );
    let _ = linker.func_wrap(
        "wasi_snapshot_preview1",
        "fd_tell",
        |mut caller: Caller<'_, ()>, _fd: i32, out_ptr: i32| -> i32 {
            if let Some(mem) = caller.get_export("memory").and_then(|e| e.into_memory()) {
                let _ = mem.write(&mut caller, out_ptr as usize, &0u64.to_le_bytes());
            }
            0
        },
    );
    let _ = linker.func_wrap(
        "wasi_snapshot_preview1",
        "clock_res_get",
        |mut caller: Caller<'_, ()>, _id: i32, out_ptr: i32| -> i32 {
            if let Some(mem) = caller.get_export("memory").and_then(|e| e.into_memory()) {
                let _ = mem.write(&mut caller, out_ptr as usize, &1u64.to_le_bytes());
            }
            0
        },
    );
    let _ = linker.func_wrap(
        "wasi_snapshot_preview1",
        "fd_prestat_get",
        |_caller: Caller<'_, ()>, _fd: i32, _ptr: i32| -> i32 { 8 }, // EBADF
    );
    let _ = linker.func_wrap(
        "wasi_snapshot_preview1",
        "fd_prestat_dir_name",
        |_caller: Caller<'_, ()>, _fd: i32, _path: i32, _len: i32| -> i32 { 8 },
    );
    let _ = linker.func_wrap(
        "wasi_snapshot_preview1",
        "fd_seek",
        |_caller: Caller<'_, ()>, _fd: i32, _offset: i64, _whence: i32, _out: i32| -> i32 { 29 },
    );
    let _ = linker.func_wrap(
        "wasi_snapshot_preview1",
        "poll_oneoff",
        |mut caller: Caller<'_, ()>, _in_ptr: i32, _out_ptr: i32, _nsub: i32, nevents_ptr: i32| -> i32 {
            if let Some(mem) = caller.get_export("memory").and_then(|e| e.into_memory()) {
                let _ = mem.write(&mut caller, nevents_ptr as usize, &0u32.to_le_bytes());
            }
            0
        },
    );
    let _ = linker.func_wrap(
        "wasi_snapshot_preview1",
        "sched_yield",
        |_caller: Caller<'_, ()>| -> i32 { 0 },
    );
    let _ = linker.func_wrap(
        "wasi_snapshot_preview1",
        "proc_exit",
        |_caller: Caller<'_, ()>, code: i32| {
            if code != 0 {
                panic!("clarity wasm module exited with code {}", code);
            }
        },
    );
}
"#;

pub(crate) fn rs_type_for_wasm(ty: &WasmValType) -> String {
    match ty {
        WasmValType::Text => "String".to_string(),
        WasmValType::Whole => "i64".to_string(),
        WasmValType::Decimal => "f64".to_string(),
        WasmValType::Flag => "bool".to_string(),
        WasmValType::Nothing => "()".to_string(),
        WasmValType::List(inner) => format!("Vec<{}>", rs_type_for_wasm(inner)),
        WasmValType::Map(k, v) => {
            format!("std::collections::BTreeMap<{}, {}>", rs_type_for_wasm(k), rs_type_for_wasm(v))
        }
        WasmValType::Optional(inner) => format!("Option<{}>", rs_type_for_wasm(inner)),
        WasmValType::Result(ok) => format!("Result<{}, String>", rs_type_for_wasm(ok)),
    }
}

pub fn emit_rs_wasm_module(artifact: &WasmModuleArtifact) -> String {
    let mut out = format!(
        "// @generated by clarity (Wasm opt-in bridge for {}: {})\nuse std::sync::OnceLock;\n\n",
        artifact.source_target.as_str(),
        artifact.package_name
    );
    out.push_str("static __WASM_INST: OnceLock<crate::clarity_wasm::ClarityWasmModule> = OnceLock::new();\n\n");
    out.push_str(&format!(
        "fn __get_wasm() -> &'static crate::clarity_wasm::ClarityWasmModule {{\n    __WASM_INST.get_or_init(|| crate::clarity_wasm::ClarityWasmModule::load({}, {}))\n}}\n",
        escape_string_literal(&artifact.wasm_path.to_string_lossy()),
        if artifact.uses_wasi { "true" } else { "false" }
    ));

    for func in &artifact.functions {
        let fn_ident = to_snake_case(&func.clarity_name);
        let params: Vec<String> = func
            .params
            .iter()
            .enumerate()
            .map(|(i, (_, ty))| format!("p{}: {}", i, rs_type_for_wasm(ty)))
            .collect();
        let ret_sig = if func.return_type == WasmValType::Nothing {
            String::new()
        } else {
            format!(" -> {}", rs_type_for_wasm(&func.return_type))
        };
        let arg_entries: Vec<String> = func
            .params
            .iter()
            .enumerate()
            .map(|(i, _)| format!("\"a{}\": p{}", i, i))
            .collect();
        out.push_str(&format!(
            "\npub fn {}({}){} {{\n",
            fn_ident,
            params.join(", "),
            ret_sig
        ));
        out.push_str(&format!(
            "    let __args = serde_json::json!({{ {} }});\n",
            arg_entries.join(", ")
        ));
        match &func.return_type {
            WasmValType::Nothing => {
                out.push_str(&format!(
                    "    __get_wasm().call_void({}, &__args);\n",
                    escape_string_literal(&func.wasm_export)
                ));
            }
            WasmValType::Result(_) => {
                out.push_str(&format!(
                    "    __get_wasm().call_result({}, &__args)\n",
                    escape_string_literal(&func.wasm_export)
                ));
            }
            _ => {
                out.push_str(&format!(
                    "    __get_wasm().call({}, &__args)\n",
                    escape_string_literal(&func.wasm_export)
                ));
            }
        }
        out.push_str("}\n");
    }

    out
}

// ===========================================================================
// Small parsing utilities
// ===========================================================================

fn find_matching_paren(s: &str, open_idx: usize) -> Option<usize> {
    let bytes = s.as_bytes();
    let mut depth = 0usize;
    for (i, &b) in bytes.iter().enumerate().skip(open_idx) {
        match b {
            b'(' => depth += 1,
            b')' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

fn split_commas_top_level(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' | '[' | '<' | '{' => depth += 1,
            ')' | ']' | '>' | '}' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                out.push(&s[start..idx]);
                start = idx + 1;
            }
            _ => {}
        }
    }
    if start <= s.len() {
        out.push(&s[start..]);
    }
    out
}

fn split_first_ws(s: &str) -> Option<(&str, &str)> {
    let idx = s.find(|c: char| c.is_whitespace())?;
    Some((&s[..idx], s[idx..].trim_start()))
}
