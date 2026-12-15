use std::collections::{HashMap, HashSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Arc, Mutex, OnceLock};

use crate::ast::Target;
use crate::codegen::GeneratedProject;
use crate::diagnostics::Diagnostic;
use crate::types::CheckedProgram;

pub fn verify_target_project(
    program: &CheckedProgram,
    target: Target,
    generated: &GeneratedProject,
) -> Vec<Diagnostic> {
    let dir = cache_dir_for(program, target, generated);
    let lock = lock_for_dir(&dir);
    let _guard = lock.lock().unwrap_or_else(|e| e.into_inner());

    match target {
        Target::TypeScript => verify_typescript(&dir, generated),
        Target::Go => verify_go(&dir, generated),
        Target::Rust => verify_rust(&dir, generated),
    }
}

fn lock_for_dir(dir: &Path) -> Arc<Mutex<()>> {
    static LOCKS: OnceLock<Mutex<HashMap<PathBuf, Arc<Mutex<()>>>>> = OnceLock::new();
    let map_mutex = LOCKS.get_or_init(|| Mutex::new(HashMap::new()));
    let mut map = map_mutex.lock().unwrap_or_else(|e| e.into_inner());
    map.entry(dir.to_path_buf())
        .or_insert_with(|| Arc::new(Mutex::new(())))
        .clone()
}

fn cache_dir_for(program: &CheckedProgram, target: Target, generated: &GeneratedProject) -> PathBuf {
    let manifest_name = match target {
        Target::TypeScript => "package.json",
        Target::Go => "go.mod",
        Target::Rust => "Cargo.toml",
    };
    let manifest_content = generated
        .find_file(Path::new(manifest_name))
        .map(|f| f.content.as_str())
        .unwrap_or("");
    let mut key = String::new();
    key.push_str(&program.config.name);
    key.push('|');
    key.push_str(target.as_str());
    key.push('|');
    key.push_str(manifest_content);
    let hash = fnv1a_hex(&key);
    env::temp_dir()
        .join("clarity-check")
        .join(format!("{}-{}", program.config.name, hash))
        .join(target.as_str())
}

fn fnv1a_hex(input: &str) -> String {
    let mut hash: u64 = 0xcbf29ce484222325;
    for b in input.as_bytes() {
        hash ^= *b as u64;
        hash = hash.wrapping_mul(0x100000001b3);
    }
    format!("{:016x}", hash)
}

fn clean_stale_files(dir: &Path, generated: &GeneratedProject, ext: &str, skip_dirs: &[&str]) {
    let keep: HashSet<PathBuf> = generated
        .files
        .iter()
        .map(|f| dir.join(&f.relative_path))
        .collect();
    clean_stale_recursive(dir, &keep, ext, skip_dirs);
}

fn clean_stale_recursive(dir: &Path, keep: &HashSet<PathBuf>, ext: &str, skip_dirs: &[&str]) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if path.is_dir() {
            if !skip_dirs.contains(&name) {
                clean_stale_recursive(&path, keep, ext, skip_dirs);
            }
        } else if path.extension().and_then(|e| e.to_str()) == Some(ext) && !keep.contains(&path) {
            let _ = fs::remove_file(&path);
        }
    }
}

fn verify_typescript(dir: &Path, generated: &GeneratedProject) -> Vec<Diagnostic> {
    let changed = match generated.write_to_dir_incremental(dir) {
        Ok(c) => c,
        Err(err) => {
            return vec![Diagnostic::global(
                "E502",
                format!("Failed to stage TypeScript verification files: {}", err),
            )];
        }
    };
    clean_stale_files(dir, generated, "ts", &["node_modules", "dist"]);

    let pkg_changed = changed.iter().any(|p| p == Path::new("package.json"));
    if pkg_changed || !dir.join("node_modules").exists() {
        match Command::new("pnpm")
            .args(["install", "--silent"])
            .current_dir(dir)
            .output()
        {
            Ok(out) if out.status.success() => {}
            Ok(out) => {
                let msg = combine_output(&out.stdout, &out.stderr);
                return vec![
                    Diagnostic::global(
                        "E502",
                        format!("[typescript] 'pnpm install' failed:\n{}", msg.trim()),
                    )
                    .with_hint("Verify package names/versions in clarity.toml or package.json, or pass --clarity-only"),
                ];
            }
            Err(err) => {
                return vec![
                    Diagnostic::global(
                        "E502",
                        format!("[typescript] Could not run 'pnpm': {}", err),
                    )
                    .with_hint("Install pnpm or pass --clarity-only to skip host type checks"),
                ];
            }
        }
    }

    let output = match Command::new("pnpm")
        .args(["exec", "tsc", "--noEmit", "--pretty", "false"])
        .current_dir(dir)
        .output()
    {
        Ok(o) => o,
        Err(err) => {
            return vec![
                Diagnostic::global(
                    "E502",
                    format!("[typescript] Could not run 'tsc': {}", err),
                )
                .with_hint("Install pnpm/TypeScript or pass --clarity-only"),
            ];
        }
    };

    if output.status.success() {
        return Vec::new();
    }

    let combined = combine_output(&output.stdout, &output.stderr);
    let mut diags = parse_tsc_diagnostics(&combined, generated);
    if diags.is_empty() {
        diags.push(Diagnostic::global(
            "E501",
            format!("[typescript] Type check failed:\n{}", combined.trim()),
        ));
    }
    diags
}

fn parse_tsc_diagnostics(output: &str, generated: &GeneratedProject) -> Vec<Diagnostic> {
    let mut diags = Vec::new();
    for line in output.lines() {
        let trimmed = line.trim_end();
        // Format: `src/server.ts(45,17): error TS2345: Argument of type ...`
        let Some((file_part, rest)) = trimmed.split_once('(') else {
            continue;
        };
        let Some((loc_part, after_paren)) = rest.split_once("): ") else {
            continue;
        };
        let Some(err_rest) = after_paren.strip_prefix("error ") else {
            continue;
        };
        let Some((line_str, _col_str)) = loc_part.split_once(',') else {
            continue;
        };
        let Ok(gen_line) = line_str.trim().parse::<usize>() else {
            continue;
        };
        let msg = format!("[typescript] {}", err_rest.trim());
        let span = generated
            .find_file(Path::new(file_part.trim()))
            .and_then(|f| f.lookup_span(gen_line));
        match span {
            Some(s) => diags.push(Diagnostic::error("E501", msg, s)),
            None => diags.push(Diagnostic::global("E501", msg)),
        }
    }
    diags
}

fn verify_go(dir: &Path, generated: &GeneratedProject) -> Vec<Diagnostic> {
    let changed = match generated.write_to_dir_incremental(dir) {
        Ok(c) => c,
        Err(err) => {
            return vec![Diagnostic::global(
                "E502",
                format!("Failed to stage Go verification files: {}", err),
            )];
        }
    };
    clean_stale_files(dir, generated, "go", &["vendor"]);

    let mod_has_requires = generated
        .find_file(Path::new("go.mod"))
        .is_some_and(|f| f.content.contains("require"));
    let mod_changed = changed.iter().any(|p| p == Path::new("go.mod"));
    if mod_has_requires && (mod_changed || !dir.join("go.sum").exists()) {
        match Command::new("go")
            .args(["mod", "tidy"])
            .current_dir(dir)
            .output()
        {
            Ok(out) if out.status.success() => {}
            Ok(out) => {
                let msg = combine_output(&out.stdout, &out.stderr);
                return vec![
                    Diagnostic::global(
                        "E502",
                        format!("[go] 'go mod tidy' failed:\n{}", msg.trim()),
                    )
                    .with_hint("Verify Go module paths/versions in clarity.toml or go.mod, or pass --clarity-only"),
                ];
            }
            Err(err) => {
                return vec![
                    Diagnostic::global("E502", format!("[go] Could not run 'go': {}", err))
                        .with_hint("Install Go or pass --clarity-only to skip host type checks"),
                ];
            }
        }
    }

    for subcmd in [&["build", "-buildvcs=false", "./..."][..], &["vet", "./..."][..]] {
        let output = match Command::new("go").args(subcmd).current_dir(dir).output() {
            Ok(o) => o,
            Err(err) => {
                return vec![
                    Diagnostic::global("E502", format!("[go] Could not run 'go': {}", err))
                        .with_hint("Install Go or pass --clarity-only"),
                ];
            }
        };
        if !output.status.success() {
            let combined = combine_output(&output.stdout, &output.stderr);
            let mut diags = parse_go_diagnostics(&combined, generated);
            if diags.is_empty() {
                diags.push(Diagnostic::global(
                    "E501",
                    format!(
                        "[go] 'go {}' failed:\n{}",
                        subcmd.join(" "),
                        combined.trim()
                    ),
                ));
            }
            return diags;
        }
    }

    Vec::new()
}

fn parse_go_diagnostics(output: &str, generated: &GeneratedProject) -> Vec<Diagnostic> {
    let mut diags = Vec::new();
    for line in output.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        // Format: `./server/server.go:42:15: cannot use ...` or `main.go:19:5: ...`
        let parts: Vec<&str> = trimmed.splitn(4, ':').collect();
        if parts.len() < 4 || !parts[0].ends_with(".go") {
            continue;
        }
        let Ok(gen_line) = parts[1].trim().parse::<usize>() else {
            continue;
        };
        let msg = format!("[go] {}", parts[3].trim());
        let span = generated
            .find_file(Path::new(parts[0].trim()))
            .and_then(|f| f.lookup_span(gen_line));
        match span {
            Some(s) => diags.push(Diagnostic::error("E501", msg, s)),
            None => diags.push(Diagnostic::global("E501", msg)),
        }
    }
    diags
}

fn verify_rust(dir: &Path, generated: &GeneratedProject) -> Vec<Diagnostic> {
    if let Err(err) = generated.write_to_dir_incremental(dir) {
        return vec![Diagnostic::global(
            "E502",
            format!("Failed to stage Rust verification files: {}", err),
        )];
    }
    clean_stale_files(dir, generated, "rs", &["target"]);

    let output = match Command::new("cargo")
        .args(["check", "--quiet", "--message-format=json"])
        .current_dir(dir)
        .output()
    {
        Ok(o) => o,
        Err(err) => {
            return vec![
                Diagnostic::global("E502", format!("[rust] Could not run 'cargo': {}", err))
                    .with_hint("Install Rust/Cargo or pass --clarity-only"),
            ];
        }
    };

    if output.status.success() {
        return Vec::new();
    }

    let stdout = String::from_utf8_lossy(&output.stdout);
    let mut diags = parse_cargo_json_diagnostics(&stdout, generated);
    if diags.is_empty() {
        let fallback = combine_output(&output.stdout, &output.stderr);
        diags.push(Diagnostic::global(
            "E501",
            format!("[rust] 'cargo check' failed:\n{}", fallback.trim()),
        ));
    }
    diags
}

fn parse_cargo_json_diagnostics(stdout: &str, generated: &GeneratedProject) -> Vec<Diagnostic> {
    let mut diags = Vec::new();
    let error_marker = "\"level\":\"error\",\"message\":\"";
    for line in stdout.lines() {
        if !line.contains("\"reason\":\"compiler-message\"") {
            continue;
        }
        let Some(err_pos) = line.find(error_marker) else {
            continue;
        };
        let err_slice = &line[err_pos..];
        let Some(msg_text) = extract_json_string_field(err_slice, error_marker) else {
            continue;
        };
        // Skip summary lines with empty primary spans (e.g., "aborting due to 1 previous error").
        let Some(spans_pos) = err_slice.find("\"spans\":[") else {
            continue;
        };
        let spans_slice = &err_slice[spans_pos..];
        if spans_slice.starts_with("\"spans\":[]") {
            continue;
        }
        let msg = format!("[rust] {}", msg_text);
        let span = extract_cargo_primary_span(spans_slice).and_then(|(file_name, gen_line)| {
            generated
                .find_file(Path::new(&file_name))
                .and_then(|f| f.lookup_span(gen_line))
        });
        match span {
            Some(s) => diags.push(Diagnostic::error("E501", msg, s)),
            None => diags.push(Diagnostic::global("E501", msg)),
        }
    }
    diags
}

fn extract_cargo_primary_span(line: &str) -> Option<(String, usize)> {
    let spans_start = line.find("\"spans\":[")?;
    let mut rest = &line[spans_start..];
    while let Some(fn_pos) = rest.find("\"file_name\":\"") {
        let after = &rest[fn_pos..];
        let file_name = extract_json_string_field(after, "\"file_name\":\"")?;
        let line_start = extract_json_usize_field(after, "\"line_start\":")?;
        // Check whether this span object is marked primary before the next file_name.
        let next_span = after[13..].find("\"file_name\":\"").map(|p| p + 13);
        let slice = match next_span {
            Some(end) => &after[..end],
            None => after,
        };
        if slice.contains("\"is_primary\":true") {
            return Some((file_name, line_start));
        }
        match next_span {
            Some(end) => rest = &after[end..],
            None => return Some((file_name, line_start)),
        }
    }
    None
}

fn extract_json_string_field(raw: &str, marker: &str) -> Option<String> {
    let pos = raw.find(marker)?;
    let slice = &raw[pos + marker.len()..];
    let mut out = String::new();
    let mut chars = slice.chars();
    while let Some(ch) = chars.next() {
        match ch {
            '"' => return Some(out),
            '\\' => match chars.next()? {
                'n' => out.push('\n'),
                'r' => out.push('\r'),
                't' => out.push('\t'),
                '"' => out.push('"'),
                '\\' => out.push('\\'),
                other => out.push(other),
            },
            other => out.push(other),
        }
    }
    None
}

fn extract_json_usize_field(raw: &str, marker: &str) -> Option<usize> {
    let pos = raw.find(marker)?;
    let slice = &raw[pos + marker.len()..];
    let digits: String = slice.chars().take_while(|c| c.is_ascii_digit()).collect();
    digits.parse().ok()
}

fn combine_output(stdout: &[u8], stderr: &[u8]) -> String {
    let out = String::from_utf8_lossy(stdout);
    let err = String::from_utf8_lossy(stderr);
    if out.is_empty() {
        err.into_owned()
    } else if err.is_empty() {
        out.into_owned()
    } else {
        format!("{}\n{}", out, err)
    }
}
