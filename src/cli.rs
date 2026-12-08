use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use crate::ast::Target;
use crate::codegen;
use crate::diagnostics::render_diagnostics;
use crate::project::{sanitize_kebab, sanitize_snake};

pub fn run_from_env() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    match run_args(&args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => {
            eprintln!("{}", msg);
            ExitCode::FAILURE
        }
    }
}

pub fn run_args(args: &[String]) -> Result<(), String> {
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help" | "help") {
        print_usage();
        return Ok(());
    }

    match args[0].as_str() {
        "init" => cmd_init(&args[1..]),
        "check" => cmd_check(&args[1..]),
        "build" => cmd_build(&args[1..]),
        "run" => cmd_run(&args[1..]),
        other => Err(format!(
            "Unknown command '{}'. Run 'clarity --help' for usage.",
            other
        )),
    }
}

fn print_usage() {
    println!(
        "Clarity compiler (transpiles plain-English Clarity to TypeScript, Go, and Rust)\n\n\
USAGE:\n  \
  clarity init <dir>\n  \
  clarity check <path> [--target ts|go|rust|all] [--clarity-only]\n  \
  clarity build <path> [--target ts|go|rust|all] [--out <dir>] [--verify]\n  \
  clarity run   <path> --target ts|go|rust [--out <dir>]"
    );
}

fn parse_targets_flag(value: &str) -> Result<Vec<Target>, String> {
    if value == "all" {
        return Ok(Target::all().to_vec());
    }
    let mut out = Vec::new();
    for part in value.split(',') {
        let trimmed = part.trim();
        let Some(t) = Target::parse_name(trimmed) else {
            return Err(format!(
                "Invalid target '{}'. Expected 'ts', 'typescript', 'go', 'rust', or 'all'.",
                trimmed
            ));
        };
        if !out.contains(&t) {
            out.push(t);
        }
    }
    if out.is_empty() {
        return Err("No target specified.".to_string());
    }
    Ok(out)
}

fn cmd_init(args: &[String]) -> Result<(), String> {
    let dir = args
        .first()
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("clarity-app"));
    let raw_name = dir
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("clarity-app");
    let kebab = sanitize_kebab(raw_name);
    let snake = sanitize_snake(raw_name);

    fs::create_dir_all(dir.join("src")).map_err(|e| format!("Failed to create directory: {}", e))?;

    let manifest = format!(
        "[project]\nname = \"{}\"\nversion = \"0.1.0\"\nentry = \"src/main.clarity\"\n\n\
[targets.go]\nmodule = \"example.com/{}\"\n\n\
[targets.typescript]\npackage_name = \"{}\"\n\n\
[targets.rust]\ncrate_name = \"{}\"\n",
        kebab, kebab, kebab, snake
    );
    fs::write(dir.join("clarity.toml"), manifest)
        .map_err(|e| format!("Failed to write clarity.toml: {}", e))?;

    let starter = r#"module main

define function greet(name: Text) returning Text or fails with Text {
    if length of name is 0 {
        return error("Name cannot be empty")
    }
    return ok("Hello, {name}!")
}

define function main() {
    let message = greet("Clarity")
        then transform (text) => text joined with " Welcome aboard."
        or default "Hello, friend!"
    print(message)
}
"#;
    fs::write(dir.join("src/main.clarity"), starter)
        .map_err(|e| format!("Failed to write src/main.clarity: {}", e))?;

    println!("Initialized Clarity project at {}", dir.display());
    Ok(())
}

fn cmd_check(args: &[String]) -> Result<(), String> {
    let mut path: Option<PathBuf> = None;
    let mut targets = Target::all().to_vec();
    let mut clarity_only = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--target" | "-t" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --target".to_string())?;
                targets = parse_targets_flag(val)?;
            }
            "--clarity-only" => {
                clarity_only = true;
            }
            arg if arg.starts_with('-') => {
                return Err(format!("Unknown option '{}'", arg));
            }
            arg => {
                path = Some(PathBuf::from(arg));
            }
        }
        i += 1;
    }

    let input = path.unwrap_or_else(|| PathBuf::from("."));
    let result = if clarity_only {
        crate::compile_path(&input, &targets)
    } else {
        crate::check_path_with_host(&input, &targets)
    };
    match result {
        Ok((_, program)) => {
            let names: Vec<&str> = targets.iter().map(|t| t.as_str()).collect();
            let scope = if clarity_only {
                "Clarity type and target checks"
            } else {
                "Clarity and host type checks"
            };
            println!(
                "OK: '{}' ({} module(s)) passed {} for [{}]",
                program.config.name,
                program.modules.len(),
                scope,
                names.join(", ")
            );
            Ok(())
        }
        Err((sources, diags)) => Err(render_diagnostics(&diags, &sources)),
    }
}

fn cmd_build(args: &[String]) -> Result<(), String> {
    let mut path: Option<PathBuf> = None;
    let mut targets = Target::all().to_vec();
    let mut out_dir: Option<PathBuf> = None;
    let mut verify_host = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--target" | "-t" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --target".to_string())?;
                targets = parse_targets_flag(val)?;
            }
            "--out" | "-o" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --out".to_string())?;
                out_dir = Some(PathBuf::from(val));
            }
            "--verify" => {
                verify_host = true;
            }
            arg if arg.starts_with('-') => {
                return Err(format!("Unknown option '{}'", arg));
            }
            arg => {
                path = Some(PathBuf::from(arg));
            }
        }
        i += 1;
    }

    let input = path.unwrap_or_else(|| PathBuf::from("."));
    let (sources, program) = crate::compile_path(&input, &targets)
        .map_err(|(sources, diags)| render_diagnostics(&diags, &sources))?;

    let base_out = out_dir.unwrap_or_else(|| PathBuf::from("build"));
    for &target in &targets {
        let generated = codegen::generate_for_target(&program, target);
        if verify_host {
            let host_diags = crate::verify::verify_target_project(&program, target, &generated);
            if !host_diags.is_empty() {
                return Err(render_diagnostics(&host_diags, &sources));
            }
        }
        let target_dir = base_out.join(target.as_str());
        generated
            .write_to_dir(&target_dir)
            .map_err(|e| format!("Failed to write {} output: {}", target.as_str(), e))?;
        println!(
            "Built {} -> {} ({} files)",
            target.as_str(),
            target_dir.display(),
            generated.files.len()
        );
    }
    Ok(())
}

fn cmd_run(args: &[String]) -> Result<(), String> {
    let mut path: Option<PathBuf> = None;
    let mut target: Option<Target> = None;
    let mut out_dir: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--target" | "-t" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --target".to_string())?;
                let parsed = Target::parse_name(val).ok_or_else(|| {
                    format!(
                        "Invalid target '{}'. 'clarity run' expects one of: ts, go, rust.",
                        val
                    )
                })?;
                target = Some(parsed);
            }
            "--out" | "-o" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --out".to_string())?;
                out_dir = Some(PathBuf::from(val));
            }
            arg if arg.starts_with('-') => {
                return Err(format!("Unknown option '{}'", arg));
            }
            arg => {
                path = Some(PathBuf::from(arg));
            }
        }
        i += 1;
    }

    let target = target.ok_or_else(|| {
        "Missing '--target ts|go|rust' for 'clarity run'.".to_string()
    })?;
    let input = path.unwrap_or_else(|| PathBuf::from("."));
    let (_, program) = crate::compile_path(&input, &[target])
        .map_err(|(sources, diags)| render_diagnostics(&diags, &sources))?;

    let base_out = out_dir.unwrap_or_else(|| {
        env::temp_dir()
            .join("clarity-run")
            .join(&program.config.name)
    });
    let target_dir = base_out.join(target.as_str());
    let generated = codegen::generate_for_target(&program, target);
    generated
        .write_to_dir(&target_dir)
        .map_err(|e| format!("Failed to write {} output: {}", target.as_str(), e))?;

    execute_target_project(&target_dir, target)
}

pub fn execute_target_project(target_dir: &Path, target: Target) -> Result<(), String> {
    match target {
        Target::TypeScript => {
            if !target_dir.join("node_modules").exists() {
                run_host_cmd(target_dir, "pnpm", &["install", "--silent"])?;
            }
            run_host_cmd(target_dir, "pnpm", &["exec", "tsc"])?;
            run_host_cmd(target_dir, "node", &["dist/main.js"])
        }
        Target::Go => {
            run_host_cmd(target_dir, "go", &["mod", "tidy"])?;
            run_host_cmd(target_dir, "go", &["run", "."])
        }
        Target::Rust => run_host_cmd(target_dir, "cargo", &["run", "--quiet"]),
    }
}

fn run_host_cmd(dir: &Path, program: &str, args: &[&str]) -> Result<(), String> {
    let status = Command::new(program)
        .args(args)
        .current_dir(dir)
        .status()
        .map_err(|e| format!("Failed to launch '{}': {}", program, e))?;
    if !status.success() {
        return Err(format!(
            "Command '{} {}' failed with status {}",
            program,
            args.join(" "),
            status
        ));
    }
    Ok(())
}
