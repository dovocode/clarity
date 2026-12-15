use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::ast::Target;
use crate::codegen::go::{
    GoInPlaceLayout, GoModuleTarget, generate_in_place_modules, runtime_go_source,
};
use crate::diagnostics::render_diagnostics;
use crate::project::sanitize_snake;

const OVERLAY_SUBCOMMANDS: &[&str] = &["run", "test", "build", "vet", "list", "install"];
const CLARITY_RT_MODULE: &str = "clarity.local/clarityrt";

pub fn cmd_go(args: &[String]) -> Result<(), String> {
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help" | "help") {
        println!(
            "Run Go commands with automatic in-memory Clarity transpilation via Go's -overlay flag.\n\n\
USAGE:\n  \
  clarity go run .\n  \
  clarity go test ./...\n  \
  clarity go build ./...\n  \
  clarity go vet ./..."
        );
        return Ok(());
    }

    let subcmd = args[0].as_str();
    let rest = &args[1..];

    let supports_overlay = OVERLAY_SUBCOMMANDS.contains(&subcmd);
    let user_passed_overlay = rest
        .iter()
        .any(|a| a == "-overlay" || a.starts_with("-overlay="));

    if !supports_overlay || user_passed_overlay {
        return exec_go(args);
    }

    let cwd = env::current_dir()
        .map_err(|e| format!("Failed to read current working directory: {}", e))?;
    let Some((mod_root, go_module, raw_go_mod)) = find_enclosing_go_mod(&cwd)? else {
        // No go.mod found — pass straight through to `go`.
        return exec_go(args);
    };

    let clarity_files = discover_clarity_files(&mod_root);
    if clarity_files.is_empty() {
        return exec_go(args);
    }

    let overlay_path = prepare_go_overlay(&mod_root, &go_module, &raw_go_mod, &clarity_files)?;

    let mut go_args = Vec::with_capacity(args.len() + 2);
    go_args.push(subcmd.to_string());
    go_args.push("-overlay".to_string());
    go_args.push(overlay_path.to_string_lossy().into_owned());
    go_args.extend(rest.iter().cloned());

    exec_go(&go_args)
}

fn exec_go(args: &[String]) -> Result<(), String> {
    let status = Command::new("go")
        .args(args)
        .status()
        .map_err(|e| format!("Failed to launch 'go': {}", e))?;
    if !status.success() {
        return Err(format!("go {} exited with status {}", args[0], status));
    }
    Ok(())
}

fn find_enclosing_go_mod(start: &Path) -> Result<Option<(PathBuf, String, String)>, String> {
    let mut cur = fs::canonicalize(start).unwrap_or_else(|_| start.to_path_buf());
    loop {
        let candidate = cur.join("go.mod");
        if candidate.is_file() {
            let raw = fs::read_to_string(&candidate)
                .map_err(|e| format!("Failed to read '{}': {}", candidate.display(), e))?;
            let go_module = parse_go_module_path(&raw).ok_or_else(|| {
                format!(
                    "Could not find a `module <path>` directive in '{}'",
                    candidate.display()
                )
            })?;
            return Ok(Some((cur, go_module, raw)));
        }
        let Some(parent) = cur.parent() else {
            return Ok(None);
        };
        if parent == cur {
            return Ok(None);
        }
        cur = parent.to_path_buf();
    }
}

fn parse_go_module_path(go_mod: &str) -> Option<String> {
    for line in go_mod.lines() {
        let trimmed = line.split("//").next().unwrap_or("").trim();
        if let Some(rest) = trimmed.strip_prefix("module")
            && rest.chars().next().is_some_and(|c| c.is_whitespace())
        {
            let mod_path = rest.trim().trim_matches('"').trim();
            if !mod_path.is_empty() {
                return Some(mod_path.to_string());
            }
        }
    }
    None
}

fn discover_clarity_files(mod_root: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    collect_clarity_files(mod_root, &mut out);
    out.sort();
    out
}

fn collect_clarity_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    paths.sort();
    for path in paths {
        let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if path.is_dir() {
            if name.starts_with('.')
                || matches!(
                    name,
                    "vendor" | "node_modules" | "target" | "dist" | "testdata"
                )
            {
                continue;
            }
            collect_clarity_files(&path, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("clarity") {
            out.push(fs::canonicalize(&path).unwrap_or(path));
        }
    }
}

fn prepare_go_overlay(
    mod_root: &Path,
    go_module: &str,
    raw_go_mod: &str,
    clarity_files: &[PathBuf],
) -> Result<PathBuf, String> {
    let cache_root = env::temp_dir()
        .join("clarity-go-cache")
        .join(stable_path_hash(mod_root));
    let rt_dir = cache_root.join("clarityrt");
    let files_dir = cache_root.join("files");

    // Recreate generated directories so deleted Clarity files never leave stale overlays.
    let _ = fs::remove_dir_all(&rt_dir);
    let _ = fs::remove_dir_all(&files_dir);
    fs::create_dir_all(&rt_dir)
        .map_err(|e| format!("Failed to create cache dir '{}': {}", rt_dir.display(), e))?;
    fs::create_dir_all(&files_dir)
        .map_err(|e| format!("Failed to create cache dir '{}': {}", files_dir.display(), e))?;

    fs::write(
        rt_dir.join("go.mod"),
        format!("module {}\n\ngo 1.21\n", CLARITY_RT_MODULE),
    )
    .map_err(|e| format!("Failed to write clarityrt go.mod: {}", e))?;
    fs::write(rt_dir.join("runtime.go"), runtime_go_source())
        .map_err(|e| format!("Failed to write clarityrt runtime.go: {}", e))?;

    // Map virtual overlay paths (inside mod_root) -> generated file paths (inside cache_root).
    let mut overlay_replace: BTreeMap<PathBuf, PathBuf> = BTreeMap::new();
    let mut emitted_sources: BTreeSet<PathBuf> = BTreeSet::new();
    let mut any_wasm = false;
    let mut any_native_bridge = false;

    // Detect if a real `main.go` already exists at module root.
    let root_has_go_main = dir_go_package_name(mod_root).as_deref() == Some("main");

    for entry in clarity_files {
        if emitted_sources.contains(entry) {
            continue;
        }
        let (_, program) = crate::compile_path(entry, &[Target::Go])
            .map_err(|(sources, diags)| render_diagnostics(&diags, &sources))?;
        if program.has_wasm_modules() {
            any_wasm = true;
        }
        if program.has_native_bridges() {
            any_native_bridge = true;
        }

        let mut module_targets = BTreeMap::new();
        for (idx, module) in program.modules.iter().enumerate() {
            let canon = fs::canonicalize(&module.source_path)
                .unwrap_or_else(|_| module.source_path.clone());
            let target = compute_module_target(
                mod_root,
                go_module,
                &canon,
                &module.name,
                module.is_transpiled_source,
                idx == program.entry_module_index && program.has_main(),
                root_has_go_main,
            );
            module_targets.insert(idx, target);
        }

        let mut native_pkg_remap = BTreeMap::new();
        for native in &program.local_native_files {
            if native.target != Target::Go {
                continue;
            }
            let Some(staged_import) = &native.go_import_path else {
                continue;
            };
            let native_canon = fs::canonicalize(&native.source_path)
                .unwrap_or_else(|_| native.source_path.clone());
            let native_dir = native_canon.parent().unwrap_or_else(|| Path::new("."));
            if let Ok(rel_dir) = native_dir.strip_prefix(mod_root) {
                let real_import = join_go_import_path(go_module, rel_dir);
                native_pkg_remap.insert(staged_import.clone(), real_import);
            } else {
                // Local `.go` file outside the Go module: stage into `clarity.local/clarityrt/nat_<hash>/`.
                let sub_ident = format!("nat_{}", stable_path_hash(native_dir));
                let dest_dir = rt_dir.join(&sub_ident);
                fs::create_dir_all(&dest_dir).map_err(|e| {
                    format!(
                        "Failed to create staged Go package dir '{}': {}",
                        dest_dir.display(),
                        e
                    )
                })?;
                let fname = native_canon
                    .file_name()
                    .and_then(|n| n.to_str())
                    .unwrap_or("native.go");
                fs::write(dest_dir.join(fname), &native.content).map_err(|e| {
                    format!("Failed to write staged Go file '{}': {}", fname, e)
                })?;
                native_pkg_remap.insert(
                    staged_import.clone(),
                    format!("{}/{}", CLARITY_RT_MODULE, sub_ident),
                );
            }
        }

        let layout = GoInPlaceLayout {
            runtime_import_path: CLARITY_RT_MODULE.to_string(),
            module_targets,
            native_pkg_remap,
            skip_main: false,
        };
        let emitted = generate_in_place_modules(&program, &layout);

        for m in emitted {
            let canon =
                fs::canonicalize(&m.source_path).unwrap_or_else(|_| m.source_path.clone());
            if !emitted_sources.insert(canon.clone()) {
                continue;
            }
            if m.is_transpiled_source || !canon.starts_with(mod_root) {
                // Write cross-transpiled `.ts`/`.rs` or out-of-module dependencies into a real
                // subpackage directory under `<cache>/clarityrt/<subpkg>/` so `go vet`/`go test ./...`
                // always find an on-disk directory.
                let subpkg = m
                    .import_path
                    .strip_prefix(&format!("{}/", CLARITY_RT_MODULE))
                    .unwrap_or(&m.pkg_name);
                let pkg_dir = rt_dir.join(subpkg);
                fs::create_dir_all(&pkg_dir).map_err(|e| {
                    format!(
                        "Failed to create transpiled Go package dir '{}': {}",
                        pkg_dir.display(),
                        e
                    )
                })?;
                let out_file = pkg_dir.join(format!("{}.go", m.pkg_name));
                fs::write(&out_file, &m.content).map_err(|e| {
                    format!(
                        "Failed to write transpiled Go file '{}': {}",
                        out_file.display(),
                        e
                    )
                })?;
            } else {
                let stem = canon
                    .file_stem()
                    .and_then(|s| s.to_str())
                    .unwrap_or("module");
                let parent_dir = canon.parent().unwrap_or(mod_root);
                let virtual_go = parent_dir.join(format!("{}.clarity.go", stem));
                let cached_go =
                    files_dir.join(format!("{}_{}.clarity.go", stable_path_hash(&canon), stem));
                fs::write(&cached_go, &m.content).map_err(|e| {
                    format!(
                        "Failed to write cached Go overlay file '{}': {}",
                        cached_go.display(),
                        e
                    )
                })?;
                overlay_replace.insert(virtual_go, cached_go);
            }
        }
    }

    if any_native_bridge {
        fs::write(
            rt_dir.join("native_bridge.go"),
            crate::native_bridge::runtime_go_native_bridge_source(),
        )
        .map_err(|e| format!("Failed to write clarityrt native_bridge.go: {}", e))?;
    }

    if any_wasm {
        fs::write(
            rt_dir.join("go.mod"),
            format!(
                "module {}\n\ngo 1.24\n\nrequire {} {}\n",
                CLARITY_RT_MODULE,
                crate::wasm_bridge::WAZERO_GO_MODULE,
                crate::wasm_bridge::WAZERO_GO_VERSION
            ),
        )
        .map_err(|e| format!("Failed to write clarityrt wasm go.mod: {}", e))?;
        fs::write(
            rt_dir.join("wasm.go"),
            crate::wasm_bridge::runtime_go_wasm_source(),
        )
        .map_err(|e| format!("Failed to write clarityrt wasm.go: {}", e))?;
        let tidy = Command::new("go")
            .args(["mod", "tidy"])
            .current_dir(&rt_dir)
            .output()
            .map_err(|e| format!("Failed to run 'go mod tidy' for Wasm runtime: {}", e))?;
        if !tidy.status.success() {
            return Err(format!(
                "Failed to fetch wazero Wasm runtime for clarity go:\n{}",
                String::from_utf8_lossy(&tidy.stderr)
            ));
        }
    }

    // Build overlaid `go.mod` adding `clarity.local/clarityrt` replace pointing to our cache.
    let overlaid_go_mod_content = build_overlaid_go_mod(raw_go_mod, &rt_dir, any_wasm);
    let cached_go_mod = cache_root.join("go.mod");
    fs::write(&cached_go_mod, overlaid_go_mod_content)
        .map_err(|e| format!("Failed to write overlaid go.mod: {}", e))?;
    overlay_replace.insert(mod_root.join("go.mod"), cached_go_mod);

    if any_wasm
        && let Ok(rt_sum) = fs::read_to_string(rt_dir.join("go.sum"))
    {
        let existing_sum = fs::read_to_string(mod_root.join("go.sum")).unwrap_or_default();
        let mut combined_sum = existing_sum;
        if !combined_sum.is_empty() && !combined_sum.ends_with('\n') {
            combined_sum.push('\n');
        }
        combined_sum.push_str(&rt_sum);
        let cached_go_sum = cache_root.join("go.sum");
        fs::write(&cached_go_sum, combined_sum)
            .map_err(|e| format!("Failed to write overlaid go.sum: {}", e))?;
        overlay_replace.insert(mod_root.join("go.sum"), cached_go_sum);
    }

    // Emit overlay JSON.
    let mut json = String::from("{\n  \"Replace\": {\n");
    for (idx, (virtual_path, real_path)) in overlay_replace.iter().enumerate() {
        if idx > 0 {
            json.push_str(",\n");
        }
        json.push_str("    ");
        json.push_str(&json_escape_string(&virtual_path.to_string_lossy()));
        json.push_str(": ");
        json.push_str(&json_escape_string(&real_path.to_string_lossy()));
    }
    json.push_str("\n  }\n}\n");

    let overlay_path = cache_root.join("overlay.json");
    fs::write(&overlay_path, json)
        .map_err(|e| format!("Failed to write overlay.json: {}", e))?;
    Ok(overlay_path)
}

fn compute_module_target(
    mod_root: &Path,
    go_module: &str,
    canon_path: &Path,
    module_name: &str,
    is_transpiled_source: bool,
    module_has_main: bool,
    root_has_go_main: bool,
) -> GoModuleTarget {
    if is_transpiled_source || !canon_path.starts_with(mod_root) {
        let pkg_name = sanitize_go_pkg_ident(module_name);
        let sub_dir = format!("x_{}_{}", stable_path_hash(canon_path), pkg_name);
        return GoModuleTarget {
            pkg_name,
            import_path: format!("{}/{}", CLARITY_RT_MODULE, sub_dir),
        };
    }

    let dir = canon_path.parent().unwrap_or(mod_root);
    let rel_dir = dir.strip_prefix(mod_root).unwrap_or_else(|_| Path::new(""));
    let import_path = join_go_import_path(go_module, rel_dir);

    let pkg_name = if let Some(existing_pkg) = dir_go_package_name(dir) {
        existing_pkg
    } else if rel_dir.as_os_str().is_empty() && (module_has_main || root_has_go_main) {
        "main".to_string()
    } else if let Some(dir_name) = dir.file_name().and_then(|n| n.to_str()) {
        sanitize_go_pkg_ident(dir_name)
    } else {
        sanitize_go_pkg_ident(module_name)
    };

    GoModuleTarget {
        pkg_name,
        import_path,
    }
}

fn join_go_import_path(go_module: &str, rel_dir: &Path) -> String {
    let rel_str: String = rel_dir
        .components()
        .map(|c| c.as_os_str().to_string_lossy().into_owned())
        .collect::<Vec<_>>()
        .join("/");
    if rel_str.is_empty() {
        go_module.to_string()
    } else {
        format!("{}/{}", go_module.trim_end_matches('/'), rel_str)
    }
}

fn dir_go_package_name(dir: &Path) -> Option<String> {
    let entries = fs::read_dir(dir).ok()?;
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
    for file in go_files {
        if let Ok(content) = fs::read_to_string(&file)
            && let Some(pkg) = extract_go_pkg_clause(&content)
        {
            return Some(pkg);
        }
    }
    None
}

fn extract_go_pkg_clause(source: &str) -> Option<String> {
    let mut in_block_comment = false;
    for line in source.lines() {
        let mut s = line.trim();
        if in_block_comment {
            if let Some(end) = s.find("*/") {
                in_block_comment = false;
                s = s[end + 2..].trim();
            } else {
                continue;
            }
        }
        if s.starts_with("/*") {
            if let Some(end) = s[2..].find("*/") {
                s = s[end + 4..].trim();
            } else {
                in_block_comment = true;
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

fn sanitize_go_pkg_ident(raw: &str) -> String {
    let mut ident = sanitize_snake(raw);
    if matches!(
        ident.as_str(),
        "break"
            | "case"
            | "chan"
            | "const"
            | "continue"
            | "default"
            | "defer"
            | "else"
            | "fallthrough"
            | "for"
            | "func"
            | "go"
            | "goto"
            | "if"
            | "import"
            | "interface"
            | "map"
            | "package"
            | "range"
            | "return"
            | "select"
            | "struct"
            | "switch"
            | "type"
            | "var"
    ) {
        ident.push_str("_pkg");
    }
    ident
}

fn build_overlaid_go_mod(raw_go_mod: &str, rt_dir: &Path, needs_wazero: bool) -> String {
    let mut out = raw_go_mod.to_string();
    if !out.ends_with('\n') {
        out.push('\n');
    }
    if !raw_go_mod.contains(CLARITY_RT_MODULE) {
        out.push_str(&format!("\nrequire {} v0.0.0\n", CLARITY_RT_MODULE));
        out.push_str(&format!(
            "replace {} => {}\n",
            CLARITY_RT_MODULE,
            rt_dir.to_string_lossy()
        ));
    }
    if needs_wazero && !raw_go_mod.contains(crate::wasm_bridge::WAZERO_GO_MODULE) {
        out.push_str(&format!(
            "require {} {}\n",
            crate::wasm_bridge::WAZERO_GO_MODULE,
            crate::wasm_bridge::WAZERO_GO_VERSION
        ));
    }
    out
}

fn stable_path_hash(path: &Path) -> String {
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    path.to_string_lossy().hash(&mut hasher);
    format!("{:012x}", hasher.finish() & 0xffff_ffff_ffff)
}

fn json_escape_string(s: &str) -> String {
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
