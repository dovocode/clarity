use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::ast::Target;
use crate::codegen::{escape_string_literal, to_pascal_case, to_snake_case};
use crate::migrate::naming::to_clarity_value_name;
use crate::project::sanitize_snake;
use crate::wasm_bridge::{
    WasmExportedFunc, WasmValType, copy_go_package_files, find_enclosing_cargo_dir, go_json_type,
    go_type_for_wasm, inspect_go_dir_exported_funcs, inspect_rust_exported_funcs,
    read_cargo_package_name, resolve_go_module_for_dir, rs_type_for_wasm, stable_hash,
    ts_type_for_wasm,
};

#[derive(Debug, Clone)]
pub struct NativeBridgeArtifact {
    pub module_name: String,
    pub source_target: Target,
    pub package_name: String,
    pub source_path: PathBuf,
    /// Host command to spawn (compiled binary path for Rust/Go, or `"node"` for npm/TS/JS).
    pub command: String,
    /// Command-line arguments (empty for compiled binary, `[worker_script]` for Node).
    pub args: Vec<String>,
    pub functions: Vec<WasmExportedFunc>,
}

/// Builds or prepares a cached persistent native-runtime bridge worker (NDJSON over stdio)
/// for an opted-in Rust, Go, or npm/Node package.
///
/// Supports packages with native dependencies: C/C++ `.node` addons, CGO, OS/filesystem,
/// network/DB, async Promises, `unsafe`, proc-macros, and full transitive dependency trees.
pub fn compile_native_bridge_package(
    source_target: Target,
    pkg_name: &str,
    resolved_source: &Path,
    root_dir: &Path,
    from_dir: &Path,
) -> Result<NativeBridgeArtifact, String> {
    match source_target {
        Target::Rust => compile_rust_native_bridge(pkg_name, resolved_source),
        Target::Go => compile_go_native_bridge(pkg_name, resolved_source, root_dir, from_dir),
        Target::TypeScript => {
            compile_node_native_bridge(pkg_name, resolved_source, root_dir, from_dir)
        }
    }
}

fn native_bridge_cache_root() -> PathBuf {
    if let Ok(custom) = env::var("CLARITY_NATIVE_CACHE")
        && !custom.trim().is_empty()
    {
        return PathBuf::from(custom);
    }
    env::temp_dir().join("clarity-native-bridge-cache")
}

// ===========================================================================
// 1. Rust Crate -> Persistent Native Bridge Binary (`cargo build --release`)
// ===========================================================================

fn compile_rust_native_bridge(
    pkg_name: &str,
    resolved_rs_file: &Path,
) -> Result<NativeBridgeArtifact, String> {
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
            "Rust crate '{}' at '{}' has no public top-level functions with bridge-compatible signatures",
            pkg_name,
            rs_canon.display()
        ));
    }

    let module_name = sanitize_snake(&crate_ident);
    let cache_key = stable_hash(&format!(
        "rs-native-v1|{}|{}|{}",
        crate_name,
        rs_canon.display(),
        stable_hash(&source)
    ));
    let build_dir =
        native_bridge_cache_root().join(format!("rs_{}_{}", module_name, &cache_key[..12]));
    let bin_name = if cfg!(windows) {
        "bridge.exe"
    } else {
        "bridge"
    };
    let bin_path = build_dir.join(bin_name);

    if !bin_path.is_file() {
        fs::create_dir_all(build_dir.join("src"))
            .map_err(|e| format!("Failed to create Rust bridge cache dir: {}", e))?;

        let cargo_toml = if let Some(croot) = &crate_root {
            format!(
                "[package]\nname = \"clarity_native_bridge\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\n{} = {{ package = {}, path = {} }}\n",
                crate_ident,
                escape_string_literal(&crate_name),
                escape_string_literal(&croot.to_string_lossy())
            )
        } else {
            fs::write(build_dir.join("src/target_mod.rs"), &source)
                .map_err(|e| format!("Failed to stage Rust file for native bridge: {}", e))?;
            "[package]\nname = \"clarity_native_bridge\"\nversion = \"0.1.0\"\nedition = \"2024\"\n"
                .to_string()
        };

        let target_prefix = if crate_root.is_some() {
            crate_ident.clone()
        } else {
            "target_mod".to_string()
        };
        let main_rs =
            generate_rust_native_worker(&target_prefix, crate_root.is_none(), &functions);

        fs::write(build_dir.join("Cargo.toml"), cargo_toml)
            .map_err(|e| format!("Failed to write Rust bridge Cargo.toml: {}", e))?;
        fs::write(build_dir.join("src/main.rs"), main_rs)
            .map_err(|e| format!("Failed to write Rust bridge src/main.rs: {}", e))?;

        let build = Command::new("cargo")
            .args(["build", "--release"])
            .current_dir(&build_dir)
            .output()
            .map_err(|e| {
                format!(
                    "Failed to launch cargo for Rust native bridge '{}': {}",
                    pkg_name, e
                )
            })?;
        if !build.status.success() {
            return Err(format!(
                "Rust native bridge compilation failed for '{}':\n{}",
                pkg_name,
                String::from_utf8_lossy(&build.stderr)
            ));
        }
        let produced_name = if cfg!(windows) {
            "clarity_native_bridge.exe"
        } else {
            "clarity_native_bridge"
        };
        let produced = build_dir
            .join("target")
            .join("release")
            .join(produced_name);
        fs::copy(&produced, &bin_path).map_err(|e| {
            format!(
                "Failed to copy Rust bridge binary '{}' -> '{}': {}",
                produced.display(),
                bin_path.display(),
                e
            )
        })?;
    }

    Ok(NativeBridgeArtifact {
        module_name,
        source_target: Target::Rust,
        package_name: pkg_name.to_string(),
        source_path: rs_canon,
        command: bin_path.to_string_lossy().into_owned(),
        args: Vec::new(),
        functions,
    })
}

fn generate_rust_native_worker(
    target_prefix: &str,
    include_local_mod: bool,
    funcs: &[WasmExportedFunc],
) -> String {
    let mut out = String::new();
    if include_local_mod {
        out.push_str("mod target_mod;\n\n");
    }
    out.push_str(RUST_NATIVE_WORKER_PRELUDE);
    out.push_str("\nfn dispatch(fn_name: &str, obj: &JObj) -> String {\n    match fn_name {\n");
    for func in funcs {
        out.push_str(&format!(
            "        {} => {{\n",
            escape_string_literal(&func.clarity_name)
        ));
        let mut call_args = Vec::new();
        for (idx, (_, pty)) in func.params.iter().enumerate() {
            let key = format!("a{}", idx);
            let raw_ty = func.raw_param_types.get(idx).map(String::as_str).unwrap_or("");
            match pty {
                WasmValType::Text => {
                    out.push_str(&format!(
                        "            let a{idx} = match get_str(obj, \"{key}\") {{ Ok(v) => v, Err(e) => return err_json(&e) }};\n"
                    ));
                    if raw_ty.starts_with('&') {
                        call_args.push(format!("a{}.as_str()", idx));
                    } else {
                        call_args.push(format!("a{}", idx));
                    }
                }
                WasmValType::Whole => {
                    out.push_str(&format!(
                        "            let a{idx} = match get_i64(obj, \"{key}\") {{ Ok(v) => v, Err(e) => return err_json(&e) }};\n"
                    ));
                    if !raw_ty.is_empty() && raw_ty != "i64" {
                        call_args.push(format!("a{} as {}", idx, raw_ty));
                    } else {
                        call_args.push(format!("a{}", idx));
                    }
                }
                WasmValType::Decimal => {
                    out.push_str(&format!(
                        "            let a{idx} = match get_f64(obj, \"{key}\") {{ Ok(v) => v, Err(e) => return err_json(&e) }};\n"
                    ));
                    if raw_ty == "f32" {
                        call_args.push(format!("a{} as f32", idx));
                    } else {
                        call_args.push(format!("a{}", idx));
                    }
                }
                WasmValType::Flag => {
                    out.push_str(&format!(
                        "            let a{idx} = match get_bool(obj, \"{key}\") {{ Ok(v) => v, Err(e) => return err_json(&e) }};\n"
                    ));
                    call_args.push(format!("a{}", idx));
                }
                _ => {
                    out.push_str("            return err_json(\"Unsupported native bridge argument type\");\n");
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
                "            match {} {{\n                Ok(v) => ok_json(&encode_val(&v)),\n                Err(e) => err_json(&format!(\"{{}}\", e)),\n            }}\n",
                call
            ));
        } else if func.return_type == WasmValType::Nothing {
            out.push_str(&format!(
                "            {};\n            ok_json(\"null\")\n",
                call
            ));
        } else {
            out.push_str(&format!("            let res = {};\n", call));
            out.push_str("            ok_json(&encode_val(&res))\n");
        }
        out.push_str("        }\n");
    }
    out.push_str("        other => err_json(&format!(\"Unknown native bridge function '{}'\", other)),\n    }\n}\n");
    out
}

const RUST_NATIVE_WORKER_PRELUDE: &str = r#"use std::io::{self, BufRead, Write};

fn main() {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = io::BufWriter::new(stdout.lock());
    for line in stdin.lock().lines() {
        let Ok(raw) = line else { break };
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            continue;
        }
        let reply = match parse_json_obj(trimmed) {
            Ok(obj) => match get_str(&obj, "fn") {
                Ok(fn_name) => dispatch(&fn_name, &obj),
                Err(e) => err_json(&e),
            },
            Err(e) => err_json(&e),
        };
        if writeln!(out, "{}", reply).is_err() || out.flush().is_err() {
            break;
        }
    }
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

fn ok_json(val_json: &str) -> String {
    format!("{{\"ok\":{}}}", val_json)
}

fn err_json(msg: &str) -> String {
    format!("{{\"err\":{}}}", json_escape(msg))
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
type JObj = Vec<(String, JVal)>;

fn parse_json_obj(s: &str) -> Result<JObj, String> {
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
                    b'/' => out.push('/'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        if *p + 4 > bytes.len() { return Err("truncated \\u".into()); }
                        let hex = std::str::from_utf8(&bytes[*p..*p + 4]).map_err(|_| "bad utf8")?;
                        *p += 4;
                        if let Ok(code) = u32::from_str_radix(hex, 16)
                            && let Some(ch) = char::from_u32(code)
                        {
                            out.push(ch);
                        }
                    }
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
    if bytes.get(pos) != Some(&b'{') { return Err("expected JSON object".into()); }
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
            let mut depth = 0usize;
            while pos < bytes.len() {
                let b = bytes[pos];
                if matches!(b, b'[' | b'{') { depth += 1; }
                else if matches!(b, b']' | b'}') {
                    if depth == 0 { break; }
                    depth -= 1;
                } else if depth == 0 && matches!(b, b',' | b' ' | b'\n' | b'\r' | b'\t') {
                    break;
                }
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

fn get_str(obj: &JObj, key: &str) -> Result<String, String> {
    match obj.iter().find(|(k, _)| k == key) {
        Some((_, JVal::Str(s))) => Ok(s.clone()),
        _ => Err(format!("missing string arg '{}'", key)),
    }
}
fn get_i64(obj: &JObj, key: &str) -> Result<i64, String> {
    match obj.iter().find(|(k, _)| k == key) {
        Some((_, JVal::Prim(p))) => p.parse::<i64>().map_err(|e| e.to_string()),
        _ => Err(format!("missing integer arg '{}'", key)),
    }
}
fn get_f64(obj: &JObj, key: &str) -> Result<f64, String> {
    match obj.iter().find(|(k, _)| k == key) {
        Some((_, JVal::Prim(p))) => p.parse::<f64>().map_err(|e| e.to_string()),
        _ => Err(format!("missing decimal arg '{}'", key)),
    }
}
fn get_bool(obj: &JObj, key: &str) -> Result<bool, String> {
    match obj.iter().find(|(k, _)| k == key) {
        Some((_, JVal::Prim(p))) => Ok(p == "true"),
        _ => Err(format!("missing bool arg '{}'", key)),
    }
}
"#;

// ===========================================================================
// 2. Go Package -> Persistent Native Bridge Binary (`go build`)
// ===========================================================================

fn compile_go_native_bridge(
    pkg_name: &str,
    resolved_go_file: &Path,
    root_dir: &Path,
    from_dir: &Path,
) -> Result<NativeBridgeArtifact, String> {
    let pkg_dir = resolved_go_file
        .parent()
        .ok_or_else(|| format!("Invalid Go source path '{}'", resolved_go_file.display()))?;
    let pkg_dir_canon = fs::canonicalize(pkg_dir).unwrap_or_else(|_| pkg_dir.to_path_buf());

    let (go_pkg_ident, functions, content_sig) = inspect_go_dir_exported_funcs(&pkg_dir_canon)?;
    if functions.is_empty() {
        return Err(format!(
            "Go package '{}' at '{}' has no exported top-level functions with bridge-compatible signatures",
            pkg_name,
            pkg_dir_canon.display()
        ));
    }

    let module_name = sanitize_snake(&go_pkg_ident);
    let cache_key = stable_hash(&format!(
        "go-native-v1|{}|{}|{}",
        pkg_name,
        pkg_dir_canon.display(),
        content_sig
    ));
    let build_dir =
        native_bridge_cache_root().join(format!("go_{}_{}", module_name, &cache_key[..12]));
    let bin_name = if cfg!(windows) {
        "bridge.exe"
    } else {
        "bridge"
    };
    let bin_path = build_dir.join(bin_name);

    if !bin_path.is_file() {
        fs::create_dir_all(&build_dir)
            .map_err(|e| format!("Failed to create Go bridge cache dir: {}", e))?;

        let (import_path, mod_root, mod_path, extra_replaces) =
            resolve_go_module_for_dir(&pkg_dir_canon, pkg_name, root_dir, from_dir)?;

        let mut go_mod = String::from("module clarity.local/nativebridge\n\ngo 1.24\n\n");
        if let Some((mroot, mpath)) = mod_root.as_ref().zip(mod_path.as_ref()) {
            go_mod.push_str(&format!("require {} v0.0.0\n", mpath));
            go_mod.push_str(&format!("replace {} => {}\n", mpath, mroot.display()));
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
            let staged_dir = build_dir.join("targetpkg");
            fs::create_dir_all(&staged_dir)
                .map_err(|e| format!("Failed to create staged Go bridge dir: {}", e))?;
            copy_go_package_files(&pkg_dir_canon, &go_pkg_ident, &staged_dir)?;
        }
        for rep in extra_replaces {
            go_mod.push_str(&rep);
            go_mod.push('\n');
        }

        let main_go = generate_go_native_worker(&import_path, &functions);
        fs::write(build_dir.join("go.mod"), &go_mod)
            .map_err(|e| format!("Failed to write Go bridge go.mod: {}", e))?;
        fs::write(build_dir.join("main.go"), &main_go)
            .map_err(|e| format!("Failed to write Go bridge main.go: {}", e))?;

        let tidy = Command::new("go")
            .args(["mod", "tidy"])
            .current_dir(&build_dir)
            .output()
            .map_err(|e| format!("Failed to run 'go mod tidy' for Go native bridge: {}", e))?;
        if !tidy.status.success() {
            return Err(format!(
                "Failed to resolve dependencies for Go native bridge '{}':\n{}",
                pkg_name,
                String::from_utf8_lossy(&tidy.stderr)
            ));
        }

        let build = Command::new("go")
            .args(["build", "-o", bin_name, "."])
            .current_dir(&build_dir)
            .output()
            .map_err(|e| format!("Failed to build Go native bridge '{}': {}", pkg_name, e))?;
        if !build.status.success() {
            return Err(format!(
                "Go native bridge compilation failed for '{}':\n{}",
                pkg_name,
                String::from_utf8_lossy(&build.stderr)
            ));
        }
    }

    Ok(NativeBridgeArtifact {
        module_name,
        source_target: Target::Go,
        package_name: pkg_name.to_string(),
        source_path: fs::canonicalize(resolved_go_file)
            .unwrap_or_else(|_| resolved_go_file.to_path_buf()),
        command: bin_path.to_string_lossy().into_owned(),
        args: Vec::new(),
        functions,
    })
}

fn generate_go_native_worker(import_path: &str, funcs: &[WasmExportedFunc]) -> String {
    let mut out = format!(
        r#"package main

import (
	"bufio"
	"encoding/json"
	"fmt"
	"os"
	targetpkg {}
)

func writeResp(v any) {{
	b, _ := json.Marshal(v)
	_, _ = os.Stdout.Write(b)
	_, _ = os.Stdout.Write([]byte("\n"))
}}

func writeErr(msg string) {{
	writeResp(struct {{
		Err string `json:"err"`
	}}{{Err: msg}})
}}

func main() {{
	scanner := bufio.NewScanner(os.Stdin)
	scanner.Buffer(make([]byte, 64*1024), 16*1024*1024)
	for scanner.Scan() {{
		line := scanner.Bytes()
		if len(line) == 0 {{
			continue
		}}
		var head struct {{
			Fn string `json:"fn"`
		}}
		if err := json.Unmarshal(line, &head); err != nil {{
			writeErr(err.Error())
			continue
		}}
		switch head.Fn {{
"#,
        escape_string_literal(import_path)
    );

    for func in funcs {
        out.push_str(&format!(
            "\t\tcase {}:\n",
            escape_string_literal(&func.clarity_name)
        ));
        out.push_str("\t\t\tvar args struct {\n");
        for (idx, (_, pty)) in func.params.iter().enumerate() {
            out.push_str(&format!(
                "\t\t\t\tA{} {} `json:\"a{}\"`\n",
                idx,
                go_json_type(pty),
                idx
            ));
        }
        out.push_str("\t\t\t}\n");
        out.push_str("\t\t\tif err := json.Unmarshal(line, &args); err != nil {\n\t\t\t\twriteErr(err.Error())\n\t\t\t\tcontinue\n\t\t\t}\n");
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
                out.push_str(&format!(
                    "\t\t\tif err := {}; err != nil {{\n\t\t\t\twriteErr(err.Error())\n\t\t\t}} else {{\n\t\t\t\twriteResp(struct{{ Ok any `json:\"ok\"` }}{{Ok: nil}})\n\t\t\t}}\n",
                    call_expr
                ));
            } else {
                out.push_str(&format!("\t\t\tres, err := {}\n", call_expr));
                out.push_str("\t\t\tif err != nil {\n\t\t\t\twriteErr(err.Error())\n\t\t\t} else {\n");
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
                    "\t\t\t\twriteResp(struct{{ Ok any `json:\"ok\"` }}{{Ok: {}}})\n\t\t\t}}\n",
                    ok_expr
                ));
            }
        } else if func.return_type == WasmValType::Nothing {
            out.push_str(&format!(
                "\t\t\t{}\n\t\t\twriteResp(struct{{ Ok any `json:\"ok\"` }}{{Ok: nil}})\n",
                call_expr
            ));
        } else {
            out.push_str(&format!("\t\t\tres := {}\n", call_expr));
            let ok_expr = if func.return_type == WasmValType::Whole && func.raw_return_type != "int64" {
                "int64(res)"
            } else if func.return_type == WasmValType::Decimal && func.raw_return_type == "float32" {
                "float64(res)"
            } else {
                "res"
            };
            out.push_str(&format!(
                "\t\t\twriteResp(struct{{ Ok any `json:\"ok\"` }}{{Ok: {}}})\n",
                ok_expr
            ));
        }
    }

    out.push_str("\t\tdefault:\n\t\t\twriteErr(fmt.Sprintf(\"Unknown native bridge function %q\", head.Fn))\n\t\t}\n\t}\n}\n");
    out
}

// ===========================================================================
// 3. npm / Node Package -> Persistent Native Node Worker (`node bridge.mjs`)
// ===========================================================================

fn compile_node_native_bridge(
    pkg_name: &str,
    resolved_js_or_ts: &Path,
    root_dir: &Path,
    from_dir: &Path,
) -> Result<NativeBridgeArtifact, String> {
    let canon = fs::canonicalize(resolved_js_or_ts)
        .unwrap_or_else(|_| resolved_js_or_ts.to_path_buf());
    let functions = inspect_ts_js_exported_funcs(&canon, pkg_name, root_dir, from_dir)?;
    if functions.is_empty() {
        return Err(format!(
            "TypeScript/JavaScript package '{}' at '{}' has no exported functions with bridge-compatible TypeScript/.d.ts signatures",
            pkg_name,
            canon.display()
        ));
    }

    let raw_mod_name = pkg_name
        .rsplit('/')
        .next()
        .unwrap_or(pkg_name)
        .trim_start_matches('@');
    let module_name = sanitize_snake(raw_mod_name);
    let cache_key = stable_hash(&format!(
        "node-native-v1|{}|{}|{}",
        pkg_name,
        canon.display(),
        functions
            .iter()
            .map(|f| f.original_name.as_str())
            .collect::<Vec<_>>()
            .join(",")
    ));
    let build_dir =
        native_bridge_cache_root().join(format!("node_{}_{}", module_name, &cache_key[..12]));
    fs::create_dir_all(&build_dir)
        .map_err(|e| format!("Failed to create Node bridge cache dir: {}", e))?;
    let worker_path = build_dir.join("bridge.mjs");

    let mut fn_map_lines = String::new();
    for f in &functions {
        fn_map_lines.push_str(&format!(
            "  {}: {},\n",
            escape_string_literal(&f.clarity_name),
            escape_string_literal(&f.original_name)
        ));
    }

    let worker_js = format!(
        r#"import readline from "node:readline";
import {{ pathToFileURL }} from "node:url";

const ENTRY_PATH = {entry};
const FN_MAP = {{
{fn_map}}};

const rawMod = await import(pathToFileURL(ENTRY_PATH).href);
const mod = (rawMod && typeof rawMod === "object") ? rawMod : {{}};
const def = (mod.default && typeof mod.default === "object") ? mod.default : {{}};

function resolveFn(clarityName) {{
  const orig = FN_MAP[clarityName] ?? clarityName;
  if (typeof mod[orig] === "function") return mod[orig];
  if (typeof def[orig] === "function") return def[orig];
  if (orig === "default" && typeof mod.default === "function") return mod.default;
  return null;
}}

const rl = readline.createInterface({{ input: process.stdin, crlfDelay: Infinity }});
for await (const rawLine of rl) {{
  const line = rawLine.trim();
  if (!line) continue;
  let req;
  try {{
    req = JSON.parse(line);
  }} catch (err) {{
    process.stdout.write(JSON.stringify({{ err: String(err) }}) + "\n");
    continue;
  }}
  const fn = resolveFn(req.fn);
  if (!fn) {{
    process.stdout.write(JSON.stringify({{ err: `Unknown function '${{req.fn}}'` }}) + "\n");
    continue;
  }}
  const args = [];
  for (let i = 0; ; i++) {{
    const k = `a${{i}}`;
    if (!(k in req)) break;
    args.push(req[k]);
  }}
  try {{
    const val = await fn(...args);
    process.stdout.write(JSON.stringify({{ ok: val === undefined ? null : val }}) + "\n");
  }} catch (err) {{
    const msg = err instanceof Error ? err.message : String(err);
    process.stdout.write(JSON.stringify({{ err: msg }}) + "\n");
  }}
}}
"#,
        entry = escape_string_literal(&canon.to_string_lossy()),
        fn_map = fn_map_lines
    );

    fs::write(&worker_path, worker_js)
        .map_err(|e| format!("Failed to write Node native bridge worker: {}", e))?;

    Ok(NativeBridgeArtifact {
        module_name,
        source_target: Target::TypeScript,
        package_name: pkg_name.to_string(),
        source_path: canon,
        command: "node".to_string(),
        args: vec![worker_path.to_string_lossy().into_owned()],
        functions,
    })
}

/// Inspects exported function signatures from a `.ts`/`.tsx`/`.mts` file, its sibling `.d.ts`,
/// `package.json` `types`/`typings`, or `node_modules/@types/<pkg>`.
pub fn inspect_ts_js_exported_funcs(
    entry_path: &Path,
    pkg_name: &str,
    root_dir: &Path,
    from_dir: &Path,
) -> Result<Vec<WasmExportedFunc>, String> {
    let mut sig_sources: Vec<String> = Vec::new();
    let ext = entry_path
        .extension()
        .and_then(|e| e.to_str())
        .unwrap_or("")
        .to_ascii_lowercase();
    if matches!(ext.as_str(), "ts" | "tsx" | "mts" | "cts")
        && let Ok(src) = fs::read_to_string(entry_path)
    {
        sig_sources.push(src);
    }
    // Check sibling `.d.ts` / `.d.mts` / `.d.cts`
    if let (Some(parent), Some(stem)) = (entry_path.parent(), entry_path.file_stem().and_then(|s| s.to_str())) {
        for d_ext in ["d.ts", "d.mts", "d.cts"] {
            let cand = parent.join(format!("{}.{}", stem, d_ext));
            if let Ok(s) = fs::read_to_string(&cand) {
                sig_sources.push(s);
            }
        }
        // Check enclosing `package.json` `"types"` / `"typings"`
        let mut cur = Some(parent);
        for _ in 0..3 {
            let Some(dir) = cur else { break };
            let pj = dir.join("package.json");
            if let Ok(raw) = fs::read_to_string(&pj) {
                for key in ["types", "typings"] {
                    if let Some(rel) = find_json_str(&raw, key) {
                        let cand = dir.join(rel.trim_start_matches("./"));
                        if let Ok(s) = fs::read_to_string(&cand) {
                            sig_sources.push(s);
                        }
                    }
                }
                break;
            }
            cur = dir.parent();
        }
    }
    // Check `node_modules/@types/<pkg>/index.d.ts` walking up ancestors of `from_dir`, `root_dir`, and `entry_path`.
    if !pkg_name.starts_with('.') {
        let types_pkg = pkg_name.trim_start_matches('@').replace('/', "__");
        let mut checked_dirs = BTreeSet::new();
        for start in [from_dir, root_dir, entry_path.parent().unwrap_or(from_dir)] {
            let mut cur = fs::canonicalize(start).unwrap_or_else(|_| start.to_path_buf());
            loop {
                if checked_dirs.insert(cur.clone()) {
                    let cand = cur
                        .join("node_modules")
                        .join("@types")
                        .join(&types_pkg)
                        .join("index.d.ts");
                    if let Ok(s) = fs::read_to_string(&cand) {
                        sig_sources.push(s);
                    }
                }
                match cur.parent() {
                    Some(p) if p != cur => cur = p.to_path_buf(),
                    _ => break,
                }
            }
        }
    }

    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for src in &sig_sources {
        for f in parse_ts_exported_funcs_from_text(src) {
            if seen.insert(f.original_name.clone()) {
                out.push(f);
            }
        }
    }
    Ok(out)
}

fn parse_ts_exported_funcs_from_text(src: &str) -> Vec<WasmExportedFunc> {
    let mut out = Vec::new();
    for raw_line in src.lines() {
        let line = raw_line.trim();
        // Form 1: `export [declare] [async] function name(params): Ret`
        if let Some(rest) = line
            .strip_prefix("export declare async function ")
            .or_else(|| line.strip_prefix("export declare function "))
            .or_else(|| line.strip_prefix("export async function "))
            .or_else(|| line.strip_prefix("export function "))
            && let Some(func) = parse_ts_fn_head(rest)
        {
            out.push(func);
            continue;
        }
        // Form 2: `export declare const name: (params) => Ret;`
        if let Some(rest) = line
            .strip_prefix("export declare const ")
            .or_else(|| line.strip_prefix("export const "))
            && let Some((name_raw, rhs)) = rest.split_once(':')
        {
            let name = name_raw.trim();
            let rhs_t = rhs.trim();
            if name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                && rhs_t.starts_with('(')
                && let Some(rp) = find_matching_delim_simple(rhs_t, 0, b'(', b')')
                && let Some(after_arrow) = rhs_t[rp + 1..].trim().strip_prefix("=>")
            {
                let params_raw = &rhs_t[1..rp];
                let ret_raw = after_arrow.trim().trim_end_matches(';').trim();
                if let Some(func) = build_ts_bridge_func(name, params_raw, ret_raw) {
                    out.push(func);
                }
            }
        }
    }
    out
}

fn parse_ts_fn_head(rest: &str) -> Option<WasmExportedFunc> {
    let lp = rest.find('(')?;
    let raw_name = rest[..lp].split('<').next()?.trim();
    if raw_name.is_empty()
        || !raw_name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        return None;
    }
    let rp = find_matching_delim_simple(rest, lp, b'(', b')')?;
    let params_raw = &rest[lp + 1..rp];
    let after_rp = rest[rp + 1..].trim();
    let ret_part = after_rp.strip_prefix(':')?;
    let ret_raw = ret_part
        .split('{')
        .next()
        .unwrap_or("")
        .trim()
        .trim_end_matches(';')
        .trim();
    build_ts_bridge_func(raw_name, params_raw, ret_raw)
}

fn build_ts_bridge_func(
    raw_name: &str,
    params_raw: &str,
    ret_raw: &str,
) -> Option<WasmExportedFunc> {
    let mut params = Vec::new();
    let mut raw_param_types = Vec::new();
    if !params_raw.trim().is_empty() {
        for part in split_commas(params_raw) {
            let p = part.trim();
            if p.is_empty() || p.starts_with("...") {
                return None;
            }
            let (pname_raw, pty_raw) = p.split_once(':')?;
            let pname = pname_raw.trim().trim_end_matches('?');
            let pty = map_ts_type_to_bridge(pty_raw.trim())?;
            params.push((to_clarity_value_name(pname), pty));
            raw_param_types.push(pty_raw.trim().to_string());
        }
    }
    let ret_clean = unwrap_ts_promise(ret_raw);
    let return_type = map_ts_type_to_bridge(ret_clean)?;
    let clarity_name = to_clarity_value_name(raw_name);
    Some(WasmExportedFunc {
        clarity_name: clarity_name.clone(),
        original_name: raw_name.to_string(),
        wasm_export: clarity_name,
        params,
        return_type,
        raw_param_types,
        native_fallible: false,
        raw_return_type: ret_clean.to_string(),
    })
}

fn unwrap_ts_promise(ty: &str) -> &str {
    let t = ty.trim();
    if let Some(inner) = t.strip_prefix("Promise<").and_then(|s| s.strip_suffix('>')) {
        inner.trim()
    } else {
        t
    }
}

fn map_ts_type_to_bridge(raw: &str) -> Option<WasmValType> {
    let t = raw.trim();
    match t {
        "string" => Some(WasmValType::Text),
        "number" | "bigint" => Some(WasmValType::Whole),
        "boolean" => Some(WasmValType::Flag),
        "void" | "undefined" => Some(WasmValType::Nothing),
        _ if t.ends_with("[]") => {
            let inner = map_ts_type_to_bridge(&t[..t.len() - 2])?;
            Some(WasmValType::List(Box::new(inner)))
        }
        _ if t.starts_with("Array<") && t.ends_with('>') => {
            let inner = map_ts_type_to_bridge(&t[6..t.len() - 1])?;
            Some(WasmValType::List(Box::new(inner)))
        }
        _ if t.starts_with("Record<") && t.ends_with('>') => {
            let inner = &t[7..t.len() - 1];
            let parts = split_commas(inner);
            if parts.len() == 2 {
                let k = map_ts_type_to_bridge(parts[0])?;
                let v = map_ts_type_to_bridge(parts[1])?;
                return Some(WasmValType::Map(Box::new(k), Box::new(v)));
            }
            None
        }
        _ if t.contains('|') => {
            let non_null: Vec<&str> = t
                .split('|')
                .map(str::trim)
                .filter(|p| !matches!(*p, "null" | "undefined"))
                .collect();
            if non_null.len() == 1 {
                let inner = map_ts_type_to_bridge(non_null[0])?;
                return Some(WasmValType::Optional(Box::new(inner)));
            }
            None
        }
        _ => None,
    }
}

// ===========================================================================
// 4. Zero-Dependency Target Host Runtimes & Module Wrappers (TS, Go, Rust)
// ===========================================================================

/// Emits a zero-dependency TypeScript module that talks synchronously to a persistent child
/// worker process via Node's built-in `node:worker_threads` + `SharedArrayBuffer` + `Atomics.wait`.
pub fn emit_ts_native_bridge_module(artifact: &NativeBridgeArtifact, in_place: bool) -> String {
    let runtime_spec = if in_place {
        "clarity:runtime"
    } else {
        "./_clarity_runtime.js"
    };
    let mut out = format!(
        "// @generated by clarity (Native Runtime Bridge for {}: {})\n",
        artifact.source_target.as_str(),
        artifact.package_name
    );
    out.push_str("import { Worker as __ClarityWorker } from \"node:worker_threads\";\n");
    out.push_str(&format!(
        "import {{ ok, err, Result, type ClarityOption, claritySome, clarityNone }} from {};\n\n",
        escape_string_literal(runtime_spec)
    ));
    let args_json: Vec<String> = artifact
        .args
        .iter()
        .map(|a| escape_string_literal(a))
        .collect();
    out.push_str(&format!(
        "const __BRIDGE_CMD = {};\nconst __BRIDGE_ARGS: string[] = [{}];\n",
        escape_string_literal(&artifact.command),
        args_json.join(", ")
    ));
    out.push_str(TS_NATIVE_BRIDGE_HOST_CLIENT);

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
        let req_obj = if arg_entries.is_empty() {
            format!("{{ fn: {} }}", escape_string_literal(&func.clarity_name))
        } else {
            format!(
                "{{ fn: {}, {} }}",
                escape_string_literal(&func.clarity_name),
                arg_entries.join(", ")
            )
        };
        out.push_str(&format!("  const __res = __callNativeRaw({});\n", req_obj));
        match &func.return_type {
            WasmValType::Result(_) => {
                out.push_str("  if (typeof __res.err === \"string\") return err(__res.err);\n");
                out.push_str("  return ok(__res.ok as any);\n");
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

const TS_NATIVE_BRIDGE_HOST_CLIENT: &str = r#"
const __BRIDGE_WORKER_CODE = `
const { parentPort, workerData } = require("node:worker_threads");
const { spawn } = require("node:child_process");
const readline = require("node:readline");

const ctrl = new Int32Array(workerData.sab, 0, 2);
const dataBuf = new Uint8Array(workerData.sab, 8);
const child = spawn(workerData.cmd, workerData.args, { stdio: ["pipe", "pipe", "inherit"] });
const rl = readline.createInterface({ input: child.stdout, crlfDelay: Infinity });
const pending = [];

function replyAll(line) {
  while (pending.length > 0) {
    pending.shift()(line);
  }
}

rl.on("line", (line) => {
  const resolve = pending.shift();
  if (resolve) resolve(line);
});
child.on("error", (err) => {
  replyAll(JSON.stringify({ err: "native bridge spawn failed: " + String(err) }));
});
child.on("exit", (code) => {
  replyAll(JSON.stringify({ err: "native bridge exited with code " + code }));
});

parentPort.on("message", (reqLine) => {
  pending.push((replyLine) => {
    const encoded = Buffer.from(replyLine, "utf8");
    const len = Math.min(encoded.length, dataBuf.length);
    dataBuf.set(encoded.subarray(0, len), 0);
    Atomics.store(ctrl, 1, len);
    Atomics.store(ctrl, 0, 1);
    Atomics.notify(ctrl, 0, 1);
  });
  child.stdin.write(reqLine + "\\n");
});
`;

let __bridgeState: { worker: __ClarityWorker; ctrl: Int32Array; dataBuf: Uint8Array } | null = null;

function __getBridge() {
  if (__bridgeState !== null) return __bridgeState;
  const sab = new SharedArrayBuffer(8 + 2 * 1024 * 1024);
  const ctrl = new Int32Array(sab, 0, 2);
  const dataBuf = new Uint8Array(sab, 8);
  const worker = new __ClarityWorker(__BRIDGE_WORKER_CODE, {
    eval: true,
    execArgv: [],
    workerData: { sab, cmd: __BRIDGE_CMD, args: __BRIDGE_ARGS },
  });
  const wakeErr = (msg: string) => {
    const encoded = Buffer.from(JSON.stringify({ err: msg }), "utf8");
    const len = Math.min(encoded.length, dataBuf.length);
    dataBuf.set(encoded.subarray(0, len), 0);
    Atomics.store(ctrl, 1, len);
    Atomics.store(ctrl, 0, 1);
    Atomics.notify(ctrl, 0, 1);
  };
  worker.on("error", (err) => wakeErr("native bridge worker error: " + String(err)));
  worker.on("exit", (code) => {
    if (Atomics.load(ctrl, 0) === 0) wakeErr("native bridge worker exited (" + code + ")");
  });
  worker.unref();
  __bridgeState = { worker, ctrl, dataBuf };
  return __bridgeState;
}

function __callNativeRaw(reqObj: Record<string, unknown>): { ok?: unknown; err?: string } {
  const { worker, ctrl, dataBuf } = __getBridge();
  Atomics.store(ctrl, 0, 0);
  worker.postMessage(JSON.stringify(reqObj));
  Atomics.wait(ctrl, 0, 0);
  const len = Atomics.load(ctrl, 1);
  const copy = new Uint8Array(len);
  copy.set(dataBuf.subarray(0, len));
  return JSON.parse(Buffer.from(copy).toString("utf8"));
}
"#;

/// Zero-external-dependency Go host runtime for persistent Native Runtime Bridge workers.
pub fn runtime_go_native_bridge_source() -> &'static str {
    RUNTIME_GO_NATIVE_BRIDGE
}

const RUNTIME_GO_NATIVE_BRIDGE: &str = r#"package clarityrt

import (
	"bufio"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"os/exec"
	"sync"
)

type NativeBridge struct {
	mu      sync.Mutex
	cmd     *exec.Cmd
	stdin   io.WriteCloser
	scanner *bufio.Scanner
}

func StartNativeBridge(command string, args ...string) *NativeBridge {
	cmd := exec.Command(command, args...)
	cmd.Stderr = os.Stderr
	stdin, err := cmd.StdinPipe()
	if err != nil {
		panic(fmt.Sprintf("clarity native bridge: stdin pipe failed: %v", err))
	}
	stdout, err := cmd.StdoutPipe()
	if err != nil {
		panic(fmt.Sprintf("clarity native bridge: stdout pipe failed: %v", err))
	}
	if err := cmd.Start(); err != nil {
		panic(fmt.Sprintf("clarity native bridge: failed to start %s: %v", command, err))
	}
	scanner := bufio.NewScanner(stdout)
	scanner.Buffer(make([]byte, 64*1024), 16*1024*1024)
	return &NativeBridge{cmd: cmd, stdin: stdin, scanner: scanner}
}

func (b *NativeBridge) callRaw(req map[string]any) ([]byte, error) {
	b.mu.Lock()
	defer b.mu.Unlock()
	line, err := json.Marshal(req)
	if err != nil {
		return nil, err
	}
	line = append(line, '\n')
	if _, err := b.stdin.Write(line); err != nil {
		return nil, err
	}
	if !b.scanner.Scan() {
		if err := b.scanner.Err(); err != nil {
			return nil, err
		}
		return nil, fmt.Errorf("clarity native bridge closed stdout unexpectedly")
	}
	out := make([]byte, len(b.scanner.Bytes()))
	copy(out, b.scanner.Bytes())
	return out, nil
}

func CallNative[T any](b *NativeBridge, req map[string]any) T {
	raw, err := b.callRaw(req)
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

func CallNativeResult[T any](b *NativeBridge, req map[string]any) Result[T, string] {
	raw, err := b.callRaw(req)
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

func CallNativeVoid(b *NativeBridge, req map[string]any) {
	raw, err := b.callRaw(req)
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

pub fn emit_go_native_bridge_module(
    artifact: &NativeBridgeArtifact,
    pkg_name: &str,
    runtime_import: &str,
) -> String {
    let mut out = format!(
        "// @generated by clarity (Native Runtime Bridge for {}: {})\npackage {}\n\nimport (\n\t\"sync\"\n\t{}\n)\n\n",
        artifact.source_target.as_str(),
        artifact.package_name,
        pkg_name,
        escape_string_literal(runtime_import)
    );
    out.push_str("var (\n\t__bridgeOnce sync.Once\n\t__bridgeInst *clarityrt.NativeBridge\n)\n\n");
    let mut spawn_args = vec![escape_string_literal(&artifact.command)];
    for a in &artifact.args {
        spawn_args.push(escape_string_literal(a));
    }
    out.push_str(&format!(
        "func __getBridge() *clarityrt.NativeBridge {{\n\t__bridgeOnce.Do(func() {{\n\t\t__bridgeInst = clarityrt.StartNativeBridge({})\n\t}})\n\treturn __bridgeInst\n}}\n",
        spawn_args.join(", ")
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
        let mut req_entries = vec![format!(
            "\"fn\": {}",
            escape_string_literal(&func.clarity_name)
        )];
        for (i, _) in func.params.iter().enumerate() {
            req_entries.push(format!("\"a{}\": p{}", i, i));
        }
        let req_map = format!("map[string]any{{{}}}", req_entries.join(", "));
        out.push_str(&format!(
            "\nfunc {}({}){} {{\n",
            fn_ident,
            params.join(", "),
            ret_sig
        ));
        match &func.return_type {
            WasmValType::Nothing => {
                out.push_str(&format!(
                    "\tclarityrt.CallNativeVoid(__getBridge(), {})\n",
                    req_map
                ));
            }
            WasmValType::Result(ok) => {
                let ok_s = if **ok == WasmValType::Nothing {
                    "struct{}".to_string()
                } else {
                    go_type_for_wasm(ok)
                };
                out.push_str(&format!(
                    "\treturn clarityrt.CallNativeResult[{}](__getBridge(), {})\n",
                    ok_s, req_map
                ));
            }
            WasmValType::Optional(inner) => {
                let inner_s = go_type_for_wasm(inner);
                out.push_str(&format!(
                    "\tv := clarityrt.CallNative[*{}](__getBridge(), {})\n\tif v == nil {{\n\t\treturn clarityrt.None[{}] ()\n\t}}\n\treturn clarityrt.Some(*v)\n",
                    inner_s, req_map, inner_s
                ));
            }
            _ => {
                out.push_str(&format!(
                    "\treturn clarityrt.CallNative[{}](__getBridge(), {})\n",
                    go_type_for_wasm(&func.return_type),
                    req_map
                ));
            }
        }
        out.push_str("}\n");
    }

    out
}

/// Zero-external-dependency, `#![forbid(unsafe_code)]`-safe Rust host runtime for persistent
/// Native Runtime Bridge workers (requires ZERO crates in the host's `Cargo.toml`!).
pub fn runtime_rs_native_bridge_source() -> &'static str {
    RUNTIME_RS_NATIVE_BRIDGE
}

const RUNTIME_RS_NATIVE_BRIDGE: &str = r#"use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::Mutex;

pub struct ClarityNativeBridge {
    inner: Mutex<(Child, ChildStdin, BufReader<ChildStdout>)>,
}

impl ClarityNativeBridge {
    pub fn start(command: &str, args: &[&str]) -> Self {
        let mut child = Command::new(command)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .unwrap_or_else(|e| {
                panic!(
                    "clarity native bridge: failed to spawn '{}': {}",
                    command, e
                )
            });
        let stdin = child.stdin.take().expect("bridge stdin");
        let stdout = BufReader::new(child.stdout.take().expect("bridge stdout"));
        Self {
            inner: Mutex::new((child, stdin, stdout)),
        }
    }

    pub fn call_raw(&self, req_json: &str) -> Result<JVal, String> {
        let mut guard = self
            .inner
            .lock()
            .map_err(|_| "native bridge mutex poisoned".to_string())?;
        let (_, stdin, stdout) = &mut *guard;
        writeln!(stdin, "{}", req_json).map_err(|e| e.to_string())?;
        stdin.flush().map_err(|e| e.to_string())?;
        let mut line = String::new();
        let n = stdout.read_line(&mut line).map_err(|e| e.to_string())?;
        if n == 0 {
            return Err("clarity native bridge closed stdout unexpectedly".to_string());
        }
        parse_jval(line.trim())
    }

    pub fn call<T: FromJVal>(&self, req_json: &str) -> T {
        let env = self
            .call_raw(req_json)
            .unwrap_or_else(|e| panic!("clarity native bridge call failed: {}", e));
        if let Some(err) = env.get("err").and_then(JVal::as_str) {
            panic!("clarity native bridge returned error: {}", err);
        }
        let ok_val = env.get("ok").unwrap_or(&JVal::Null);
        T::from_jval(ok_val)
            .unwrap_or_else(|e| panic!("clarity native bridge decode error: {}", e))
    }

    pub fn call_result<T: FromJVal>(&self, req_json: &str) -> Result<T, String> {
        let env = self.call_raw(req_json)?;
        if let Some(err) = env.get("err").and_then(JVal::as_str) {
            return Err(err.to_string());
        }
        let ok_val = env.get("ok").unwrap_or(&JVal::Null);
        T::from_jval(ok_val)
    }

    pub fn call_void(&self, req_json: &str) {
        let env = self
            .call_raw(req_json)
            .unwrap_or_else(|e| panic!("clarity native bridge call failed: {}", e));
        if let Some(err) = env.get("err").and_then(JVal::as_str) {
            panic!("clarity native bridge returned error: {}", err);
        }
    }
}

pub fn json_escape(s: &str) -> String {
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

pub trait ToJJson {
    fn to_jjson(&self) -> String;
}
impl ToJJson for String { fn to_jjson(&self) -> String { json_escape(self) } }
impl ToJJson for &str { fn to_jjson(&self) -> String { json_escape(self) } }
impl ToJJson for i64 { fn to_jjson(&self) -> String { self.to_string() } }
impl ToJJson for f64 { fn to_jjson(&self) -> String { self.to_string() } }
impl ToJJson for bool { fn to_jjson(&self) -> String { if *self { "true" } else { "false" }.to_string() } }
impl<T: ToJJson> ToJJson for Vec<T> {
    fn to_jjson(&self) -> String {
        let xs: Vec<String> = self.iter().map(ToJJson::to_jjson).collect();
        format!("[{}]", xs.join(","))
    }
}
impl<T: ToJJson> ToJJson for Option<T> {
    fn to_jjson(&self) -> String {
        match self { Some(v) => v.to_jjson(), None => "null".to_string() }
    }
}
impl<V: ToJJson> ToJJson for BTreeMap<String, V> {
    fn to_jjson(&self) -> String {
        let xs: Vec<String> = self.iter().map(|(k, v)| format!("{}:{}", json_escape(k), v.to_jjson())).collect();
        format!("{{{}}}", xs.join(","))
    }
}

#[derive(Debug, Clone)]
pub enum JVal {
    Null,
    Bool(bool),
    Num(String),
    Str(String),
    Arr(Vec<JVal>),
    Obj(Vec<(String, JVal)>),
}

impl JVal {
    pub fn as_str(&self) -> Option<&str> {
        match self { JVal::Str(s) => Some(s.as_str()), _ => None }
    }
    pub fn get(&self, key: &str) -> Option<&JVal> {
        match self {
            JVal::Obj(entries) => entries.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
}

pub trait FromJVal: Sized {
    fn from_jval(v: &JVal) -> Result<Self, String>;
}
impl FromJVal for () {
    fn from_jval(_: &JVal) -> Result<Self, String> { Ok(()) }
}
impl FromJVal for String {
    fn from_jval(v: &JVal) -> Result<Self, String> {
        match v { JVal::Str(s) => Ok(s.clone()), _ => Err(format!("expected string, got {:?}", v)) }
    }
}
impl FromJVal for i64 {
    fn from_jval(v: &JVal) -> Result<Self, String> {
        match v {
            JVal::Num(s) => s.parse::<i64>().or_else(|_| s.parse::<f64>().map(|f| f as i64)).map_err(|e| e.to_string()),
            _ => Err(format!("expected integer, got {:?}", v)),
        }
    }
}
impl FromJVal for f64 {
    fn from_jval(v: &JVal) -> Result<Self, String> {
        match v { JVal::Num(s) => s.parse::<f64>().map_err(|e| e.to_string()), _ => Err(format!("expected decimal, got {:?}", v)) }
    }
}
impl FromJVal for bool {
    fn from_jval(v: &JVal) -> Result<Self, String> {
        match v { JVal::Bool(b) => Ok(*b), _ => Err(format!("expected bool, got {:?}", v)) }
    }
}
impl<T: FromJVal> FromJVal for Vec<T> {
    fn from_jval(v: &JVal) -> Result<Self, String> {
        match v {
            JVal::Arr(xs) => xs.iter().map(T::from_jval).collect(),
            _ => Err(format!("expected array, got {:?}", v)),
        }
    }
}
impl<T: FromJVal> FromJVal for Option<T> {
    fn from_jval(v: &JVal) -> Result<Self, String> {
        match v { JVal::Null => Ok(None), other => Ok(Some(T::from_jval(other)?)) }
    }
}
impl<V: FromJVal> FromJVal for BTreeMap<String, V> {
    fn from_jval(v: &JVal) -> Result<Self, String> {
        match v {
            JVal::Obj(entries) => {
                let mut m = BTreeMap::new();
                for (k, val) in entries {
                    m.insert(k.clone(), V::from_jval(val)?);
                }
                Ok(m)
            }
            _ => Err(format!("expected object, got {:?}", v)),
        }
    }
}

fn parse_jval(s: &str) -> Result<JVal, String> {
    let mut p = JP { src: s, bytes: s.as_bytes(), pos: 0 };
    p.val()
}

struct JP<'a> { src: &'a str, bytes: &'a [u8], pos: usize }
impl<'a> JP<'a> {
    fn ws(&mut self) {
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() { self.pos += 1; }
    }
    fn peek(&self) -> Option<u8> { self.bytes.get(self.pos).copied() }
    fn val(&mut self) -> Result<JVal, String> {
        self.ws();
        match self.peek() {
            Some(b'"') => self.str_lit().map(JVal::Str),
            Some(b'[') => self.arr(),
            Some(b'{') => self.obj(),
            Some(b't') => { self.pos += 4; Ok(JVal::Bool(true)) }
            Some(b'f') => { self.pos += 5; Ok(JVal::Bool(false)) }
            Some(b'n') => { self.pos += 4; Ok(JVal::Null) }
            Some(_) => {
                let start = self.pos;
                while self.pos < self.bytes.len() && !matches!(self.bytes[self.pos], b',' | b']' | b'}' | b' ' | b'\t' | b'\r' | b'\n') {
                    self.pos += 1;
                }
                Ok(JVal::Num(self.src[start..self.pos].to_string()))
            }
            None => Err("unexpected eof".into()),
        }
    }
    fn str_lit(&mut self) -> Result<String, String> {
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' { self.pos += 1; return Ok(out); }
            if b == b'\\' {
                self.pos += 1;
                let esc = *self.bytes.get(self.pos).ok_or("eof")?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        if self.pos + 4 > self.bytes.len() { return Err("truncated \\u".into()); }
                        let hex = &self.src[self.pos..self.pos + 4];
                        self.pos += 4;
                        if let Ok(code) = u32::from_str_radix(hex, 16)
                            && let Some(ch) = char::from_u32(code)
                        {
                            out.push(ch);
                        }
                    }
                    other => out.push(other as char),
                }
            } else {
                let ch = self.src[self.pos..].chars().next().unwrap();
                out.push(ch);
                self.pos += ch.len_utf8();
            }
        }
        Err("unterminated string".into())
    }
    fn arr(&mut self) -> Result<JVal, String> {
        self.pos += 1;
        let mut items = Vec::new();
        loop {
            self.ws();
            if self.peek() == Some(b']') { self.pos += 1; return Ok(JVal::Arr(items)); }
            items.push(self.val()?);
            self.ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => { self.pos += 1; return Ok(JVal::Arr(items)); }
                _ => return Err("expected ',' or ']'".into()),
            }
        }
    }
    fn obj(&mut self) -> Result<JVal, String> {
        self.pos += 1;
        let mut entries = Vec::new();
        loop {
            self.ws();
            if self.peek() == Some(b'}') { self.pos += 1; return Ok(JVal::Obj(entries)); }
            let k = self.str_lit()?;
            self.ws();
            if self.peek() != Some(b':') { return Err("expected ':'".into()); }
            self.pos += 1;
            let v = self.val()?;
            entries.push((k, v));
            self.ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => { self.pos += 1; return Ok(JVal::Obj(entries)); }
                _ => return Err("expected ',' or '}'".into()),
            }
        }
    }
}
"#;

pub fn emit_rs_native_bridge_module(artifact: &NativeBridgeArtifact) -> String {
    let mut out = format!(
        "// @generated by clarity (Native Runtime Bridge for {}: {})\nuse std::sync::OnceLock;\nuse crate::clarity_native_bridge::ToJJson;\n\n",
        artifact.source_target.as_str(),
        artifact.package_name
    );
    let args_lits: Vec<String> = artifact
        .args
        .iter()
        .map(|a| escape_string_literal(a))
        .collect();
    out.push_str(
        "static __BRIDGE_INST: OnceLock<crate::clarity_native_bridge::ClarityNativeBridge> = OnceLock::new();\n\n",
    );
    out.push_str(&format!(
        "fn __get_bridge() -> &'static crate::clarity_native_bridge::ClarityNativeBridge {{\n    __BRIDGE_INST.get_or_init(|| crate::clarity_native_bridge::ClarityNativeBridge::start({}, &[{}]))\n}}\n",
        escape_string_literal(&artifact.command),
        args_lits.join(", ")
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
        out.push_str(&format!(
            "\npub fn {}({}){} {{\n",
            fn_ident,
            params.join(", "),
            ret_sig
        ));
        out.push_str(&format!(
            "    let mut __req = format!(\"{{{{\\\"fn\\\":{{}}\", crate::clarity_native_bridge::json_escape({}));\n",
            escape_string_literal(&func.clarity_name)
        ));
        for (i, _) in func.params.iter().enumerate() {
            out.push_str(&format!(
                "    __req.push_str(&format!(\",\\\"a{i}\\\":{{}}\", p{i}.to_jjson()));\n"
            ));
        }
        out.push_str("    __req.push('}');\n");
        match &func.return_type {
            WasmValType::Nothing => {
                out.push_str("    __get_bridge().call_void(&__req);\n");
            }
            WasmValType::Result(_) => {
                out.push_str("    __get_bridge().call_result(&__req)\n");
            }
            _ => {
                out.push_str("    __get_bridge().call(&__req)\n");
            }
        }
        out.push_str("}\n");
    }

    out
}

// ===========================================================================
// Small parsing helpers
// ===========================================================================

fn find_json_str(raw: &str, key: &str) -> Option<String> {
    let needle = format!("\"{}\"", key);
    let pos = raw.find(&needle)?;
    let rest = raw[pos + needle.len()..].trim_start().strip_prefix(':')?.trim_start();
    let rest = rest.strip_prefix('"')?;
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

fn find_matching_delim_simple(s: &str, open_idx: usize, open: u8, close: u8) -> Option<usize> {
    let bytes = s.as_bytes();
    let mut depth = 0usize;
    for (i, &b) in bytes.iter().enumerate().skip(open_idx) {
        if b == open {
            depth += 1;
        } else if b == close {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return Some(i);
            }
        }
    }
    None
}

fn split_commas(s: &str) -> Vec<&str> {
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
