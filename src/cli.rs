use std::env;
use std::fmt::Write as _;
use std::fs;
use std::io::{self, IsTerminal, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use crate::ast::Target;
use crate::codegen;
use crate::diagnostics::{Diagnostic, SourceMap, Span, render_diagnostics};
use crate::formal::FormalVerifyReport;
use crate::formal::budget::BudgetVerdict;
use crate::formal::cas::{ProofCertificate, ProofCounts};
use crate::formal::property::PropertyVerdict;
use crate::formal::sim;
use crate::formal::smt::{CounterexampleValue, ProofResult};
use crate::ir::opt::OptimizationReport;
use crate::lsp::json::{JsonValue, parse_json};
use crate::migrate::{MigrateOptions, SourceLanguage};
use crate::project::{sanitize_kebab, sanitize_snake};
use crate::review::{
    ReviewFormat, ReviewOptions, render_diff_reviews, render_reviews, review_file_pair,
    review_git_diff, review_path, review_source,
};
use crate::store::{ClarityStore, RunCache, RunInputs};
use crate::types::CheckedProgram;

pub fn run_from_env() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.first().map(String::as_str) == Some("__native-rt") {
        return ExitCode::from(crate::native_rt::run_native_rt() as u8);
    }
    match run_args_with_exit(&args) {
        Ok(code) => ExitCode::from(code),
        Err(msg) => {
            eprintln!("{}", msg);
            ExitCode::FAILURE
        }
    }
}

pub fn run_args(args: &[String]) -> Result<(), String> {
    run_args_with_exit(args).map(|_| ())
}

fn run_args_with_exit(args: &[String]) -> Result<u8, String> {
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help" | "help") {
        print_usage();
        return Ok(0);
    }

    match args[0].as_str() {
        "__native-rt" => {
            let code = crate::native_rt::run_native_rt();
            if code == 0 {
                Ok(0)
            } else {
                Err(format!("native stdlib runtime exited with code {code}"))
            }
        }
        "init" => cmd_init(&args[1..]).map(|()| 0),
        "migrate" => cmd_migrate(&args[1..]).map(|()| 0),
        "review" => cmd_review(&args[1..]).map(|()| 0),
        "diff" => cmd_diff(&args[1..]).map(|()| 0),
        "lsp" => crate::lsp::run_stdio().map(|()| 0),
        "verify" => cmd_verify(&args[1..]).map(|()| 0),
        "sim" => cmd_sim(&args[1..]).map(|()| 0),
        "test" => cmd_test(&args[1..]).map(|()| 0),
        "docs" | "guide" => crate::docs::cmd_docs(&args[1..]).map(|()| 0),
        "learn" => crate::learn::cmd_learn(&args[1..]).map(|()| 0),
        "profile" => cmd_profile(&args[1..]).map(|()| 0),
        "bench" => cmd_bench(&args[1..]).map(|()| 0),
        "compile" => cmd_compile(&args[1..]).map(|()| 0),
        "inspect" => cmd_inspect(&args[1..]).map(|()| 0),
        "check" => cmd_check(&args[1..]).map(|()| 0),
        "build" => cmd_build(&args[1..]).map(|()| 0),
        "run" => cmd_run(&args[1..]),
        "transpile" => cmd_transpile(&args[1..]).map(|()| 0),
        "go" => crate::go_runner::cmd_go(&args[1..]).map(|()| 0),
        other => Err(format!(
            "Unknown command '{}'. Run 'clarity --help' for usage.",
            other
        )),
    }
}

fn print_usage() {
    println!(
        "Clarity compiler (native x86_64/ARM64 ELF64, macOS ARM64 Mach-O, Windows x86_64 PE32+, WebAssembly 1.0, TypeScript, Go, and Rust)\n\n\
USAGE:\n  \
  clarity init    <dir>\n  \
  clarity migrate <path> [--from ts|go|rust|auto] [--out <dir>] [--entry <file>] [--dry-run] [--verify] [--report]\n  \
  clarity diff    [<range> | <old-file> <new-file>] [--staged] [--repo <dir>] [--from ts|go|rust] [--prove] [--solver dvc4|auto|z3|cvc5] [--format text|markdown|html] [--out <file>] [--context <n>] [--prod-only] [--no-imports] [--full]\n  \
  clarity review  <path|-> [--from ts|go|rust|auto] [--side-by-side] [--format text|markdown|html] [--out <file>] [--no-color]\n  \
  clarity lsp\n  \
  clarity verify  <path> [--solver dvc4|auto|z3|cvc5] [--emit-smtlib] [--check-js-safe-int] [--mermaid <dir>] [--conformance <dir>] [--compare <fnA:fnB>] [--seed <n>] [--seeds <start:count>] [--trials <n>] [--fuzz <n|Ns>] [--replay <token>] [--store <dir>] [--no-cache] [--sim] [--sim-trials <n>] [--format text|json|sarif]\n  \
  clarity sim     (<path> | --builtin kv-raft|kv-skip-fsync|kv-stale-read) [--trials <n>] [--seed <n>] [--steps <n>] [--fault-profile mild|chaos|extreme] [--replay <token>] [--format text|json|sarif]\n  \
  clarity test    <path> [-k <filter>] [--target clarity|ts|go|rust|all] [--junit <file>] [--solver dvc4|auto|z3|cvc5] [--seed <n>] [--seeds <start:count>] [--trials <n>] [--fuzz <n|Ns>] [--replay <token>] [--store <dir>] [--no-cache] [--json]\n  \
  clarity docs    [topic|E-code] [--list] [--search <query>] [--all] [--format text|markdown|html] [--out <file>] [--no-color]\n  \
  clarity guide   [topic|E-code] (alias for 'clarity docs')\n  \
  clarity learn   [list|start|check|hint|solution|reset] [lesson|--all] [--apply] [--dir <path>]\n  \
  clarity profile <path> [--static] [--against <cmd>] [--runs <n>] [--solver dvc4|auto|z3|cvc5] [--json]\n  \
  clarity bench   <path> [--samples <n>] [--store <dir>] [--save <tag>] [--compare <tag>] [--max-regression <pct>]\n  \
  clarity compile <path> [-o <out>] [--emit-ir] [--emit-wasm <file>] [--emit-arm64-elf <file>] [--emit-macos-arm64 <file>] [--emit-windows-exe <file>] [--verify-opt] [--no-opt] [--skip-verify] [--cert <file>] [--solver dvc4|auto|z3|cvc5]\n  \
  clarity inspect <binary> [--json] [--verify-source <path.clarity>]\n  \
  clarity check   <path> [--target ts|go|rust|all] [--clarity-only] [--verify]\n  \
  clarity build     <path> [--target ts|go|rust|all] [--out <dir>] [--verify]\n  \
  clarity run       <path> [--target clarity|native|wasm|ts|go|rust] [--out <dir>]\n  \
  clarity transpile <file | --package lang:pkg> [--target ts|go|rust] [--allow-wasm] [--allow-native] [--in-place] [--no-main] [--json]\n  \
  clarity go        <run|test|build|vet|list> [go args...]"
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

    let starter = r#"function greet(name: Text) returns Text or error Text {
    require name is not empty otherwise fail with "Name cannot be empty"
    return "Hello, {name}!"
}

function main() {
    let message = greet("Clarity") or default "Hello, friend!"
    print(message)
}
"#;
    fs::write(dir.join("src/main.clarity"), starter)
        .map_err(|e| format!("Failed to write src/main.clarity: {}", e))?;

    println!("Initialized Clarity project at {}", dir.display());
    Ok(())
}

fn cmd_migrate(args: &[String]) -> Result<(), String> {
    let mut path: Option<PathBuf> = None;
    let mut out_dir: Option<PathBuf> = None;
    let mut options = MigrateOptions::default();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--from" | "-f" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --from".to_string())?;
                if val.eq_ignore_ascii_case("auto") {
                    options.from = None;
                } else {
                    let parsed = SourceLanguage::parse_name(val).ok_or_else(|| {
                        format!(
                            "Invalid --from language '{}'. Expected 'ts', 'typescript', 'go', 'rust', or 'auto'.",
                            val
                        )
                    })?;
                    options.from = Some(parsed);
                }
            }
            "--out" | "-o" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --out".to_string())?;
                out_dir = Some(PathBuf::from(val));
            }
            "--entry" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --entry".to_string())?;
                options.entry = Some(PathBuf::from(val));
            }
            "--dry-run" => {
                options.dry_run = true;
            }
            "--verify" => {
                options.verify = true;
            }
            "--report" => {
                options.write_report = true;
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

    let input = path.ok_or_else(|| {
        "Missing source path for 'clarity migrate'. Usage: clarity migrate <path> [--from ts|go|rust|auto] [--out <dir>]"
            .to_string()
    })?;

    let result = crate::migrate::migrate_path(&input, &options)?;

    let target_out = out_dir.unwrap_or_else(|| {
        let base_name = input
            .file_stem()
            .or_else(|| input.file_name())
            .and_then(|s| s.to_str())
            .unwrap_or(&result.project_name);
        let parent = input.parent().unwrap_or_else(|| Path::new("."));
        parent.join(format!("{}-clarity", sanitize_kebab(base_name)))
    });

    if options.dry_run {
        println!(
            "Dry run: would migrate {} project '{}' ({} file(s), {} warning(s)) -> {}",
            result.language.as_str(),
            result.project_name,
            result.files.len(),
            result.warnings.len(),
            target_out.display()
        );
        for f in &result.files {
            println!(
                "  {} -> {} ({} warning(s))",
                f.source_path.display(),
                f.target_path.display(),
                f.warnings.len()
            );
        }
        if options.write_report {
            println!("\n{}", result.render_report());
        }
        return Ok(());
    }

    result
        .write_to_dir(&target_out, options.write_report)
        .map_err(|e| format!("Failed to write migrated project to '{}': {}", target_out.display(), e))?;

    println!(
        "Migrated {} project '{}' -> {} ({} file(s), entry: {}, {} warning(s))",
        result.language.as_str(),
        result.project_name,
        target_out.display(),
        result.files.len(),
        result.entry_clarity_path.display(),
        result.warnings.len()
    );
    if options.write_report {
        println!(
            "Wrote migration report -> {}",
            target_out.join("MIGRATION_REPORT.md").display()
        );
    }

    if options.verify {
        let target = result.language.target();
        match crate::compile_path(&target_out, &[target]) {
            Ok((_, program)) => {
                println!(
                    "Verified: '{}' ({} module(s)) passed Clarity static checks for [{}]",
                    program.config.name,
                    program.modules.len(),
                    target.as_str()
                );
            }
            Err((sources, diags)) => {
                return Err(format!(
                    "Migration completed, but Clarity verification found issues to resolve:\n{}",
                    render_diagnostics(&diags, &sources)
                ));
            }
        }
    }

    Ok(())
}

fn cmd_diff(args: &[String]) -> Result<(), String> {
    let mut positionals: Vec<String> = Vec::new();
    let mut staged = false;
    let mut repo_dir: Option<PathBuf> = None;
    let mut out_file: Option<PathBuf> = None;
    let mut explicit_color: Option<bool> = None;
    let mut options = ReviewOptions::default();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--from" | "-f" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --from".to_string())?;
                if val.eq_ignore_ascii_case("auto") {
                    options.from = None;
                } else {
                    options.from = Some(SourceLanguage::parse_name(val).ok_or_else(|| {
                        format!(
                            "Invalid --from language '{}'. Expected 'ts', 'typescript', 'go', 'rust', or 'auto'.",
                            val
                        )
                    })?);
                }
            }
            "--format" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --format".to_string())?;
                options.format = ReviewFormat::parse_name(val).ok_or_else(|| {
                    format!(
                        "Invalid --format '{}'. Expected 'text', 'markdown', or 'html'.",
                        val
                    )
                })?;
            }
            "--staged" | "--cached" => staged = true,
            "--repo" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --repo".to_string())?;
                repo_dir = Some(PathBuf::from(val));
            }
            "--context" | "-U" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --context".to_string())?;
                options.context_lines = val
                    .parse::<usize>()
                    .map_err(|_| format!("Invalid --context value '{}': expected a number.", val))?;
            }
            "--out" | "-o" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --out".to_string())?;
                out_file = Some(PathBuf::from(val));
            }
            "--color" => explicit_color = Some(true),
            "--no-color" => explicit_color = Some(false),
            "--full" => options.full = true,
            "--prod-only" | "--no-tests" => options.prod_only = true,
            "--no-imports" | "--hide-imports" => options.hide_imports = true,
            "--prove" => options.prove = true,
            "--solver" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --solver".to_string())?;
                options.solver = crate::formal::smt::SolverMode::parse_name(val).ok_or_else(|| {
                    format!(
                        "Invalid --solver '{}'. Expected 'dvc4', 'builtin', 'auto', 'z3', or 'cvc5'.",
                        val
                    )
                })?;
            }
            arg if arg.starts_with('-') => {
                return Err(format!("Unknown option '{}'", arg));
            }
            arg => positionals.push(arg.to_string()),
        }
        i += 1;
    }

    options.color = explicit_color.unwrap_or_else(|| {
        out_file.is_none()
            && options.format == ReviewFormat::Text
            && io::stdout().is_terminal()
    });

    let mut diffs = if positionals.len() == 2 {
        vec![review_file_pair(
            Path::new(&positionals[0]),
            Path::new(&positionals[1]),
            options.from,
            options.context_lines,
        )?]
    } else {
        let range = positionals.first().map(String::as_str);
        let dir = repo_dir.unwrap_or_else(|| PathBuf::from("."));
        review_git_diff(&dir, range, staged, options.from, options.context_lines)?
    };
    if options.prove {
        crate::review::prove_diff_reviews(&mut diffs, options.solver);
    }

    let rendered = render_diff_reviews(&diffs, &options);
    if let Some(out) = out_file {
        if let Some(parent) = out.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent)
                .map_err(|e| format!("Failed to create directory for '{}': {}", out.display(), e))?;
        }
        fs::write(&out, &rendered)
            .map_err(|e| format!("Failed to write '{}': {}", out.display(), e))?;
        println!("Wrote Clarity diff -> {}", out.display());
    } else {
        let _ = io::stdout().write_all(rendered.as_bytes());
    }
    Ok(())
}

fn cmd_review(args: &[String]) -> Result<(), String> {
    let mut path: Option<PathBuf> = None;
    let mut read_stdin = false;
    let mut diff_mode = false;
    let mut diff_range: Option<String> = None;
    let mut staged = false;
    let mut repo_dir: Option<PathBuf> = None;
    let mut out_file: Option<PathBuf> = None;
    let mut explicit_color: Option<bool> = None;
    let mut options = ReviewOptions::default();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--from" | "-f" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --from".to_string())?;
                if val.eq_ignore_ascii_case("auto") {
                    options.from = None;
                } else {
                    let parsed = SourceLanguage::parse_name(val).ok_or_else(|| {
                        format!(
                            "Invalid --from language '{}'. Expected 'ts', 'typescript', 'go', 'rust', or 'auto'.",
                            val
                        )
                    })?;
                    options.from = Some(parsed);
                }
            }
            "--format" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --format".to_string())?;
                options.format = ReviewFormat::parse_name(val).ok_or_else(|| {
                    format!(
                        "Invalid --format '{}'. Expected 'text', 'markdown', or 'html'.",
                        val
                    )
                })?;
            }
            "--side-by-side" | "-s" => {
                options.side_by_side = true;
            }
            "--full" => options.full = true,
            "--prod-only" | "--no-tests" => options.prod_only = true,
            "--no-imports" | "--hide-imports" => options.hide_imports = true,
            "--diff" | "-d" => {
                diff_mode = true;
                if let Some(next) = args.get(i + 1)
                    && !next.starts_with('-')
                    && diff_range.is_none()
                {
                    i += 1;
                    diff_range = Some(next.clone());
                }
            }
            "--staged" | "--cached" => {
                diff_mode = true;
                staged = true;
            }
            "--repo" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --repo".to_string())?;
                repo_dir = Some(PathBuf::from(val));
            }
            "--context" | "-U" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --context".to_string())?;
                options.context_lines = val
                    .parse::<usize>()
                    .map_err(|_| format!("Invalid --context value '{}': expected a number.", val))?;
            }
            "--out" | "-o" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --out".to_string())?;
                out_file = Some(PathBuf::from(val));
            }
            "--color" => {
                explicit_color = Some(true);
            }
            "--no-color" => {
                explicit_color = Some(false);
            }
            "-" => {
                read_stdin = true;
            }
            arg if arg.starts_with('-') => {
                return Err(format!("Unknown option '{}'", arg));
            }
            arg => {
                if diff_mode && diff_range.is_none() && repo_dir.is_none() && Path::new(arg).is_dir()
                {
                    repo_dir = Some(PathBuf::from(arg));
                } else {
                    path = Some(PathBuf::from(arg));
                }
            }
        }
        i += 1;
    }

    options.color = explicit_color.unwrap_or_else(|| {
        out_file.is_none()
            && options.format == ReviewFormat::Text
            && io::stdout().is_terminal()
    });

    let rendered = if diff_mode {
        let dir = repo_dir
            .or(path)
            .unwrap_or_else(|| PathBuf::from("."));
        let diffs = review_git_diff(
            &dir,
            diff_range.as_deref(),
            staged,
            options.from,
            options.context_lines,
        )?;
        render_diff_reviews(&diffs, &options)
    } else if read_stdin {
        let lang = options.from.ok_or_else(|| {
            "When reading from stdin ('-'), pass --from ts|go|rust.".to_string()
        })?;
        let mut buf = String::new();
        io::stdin()
            .read_to_string(&mut buf)
            .map_err(|e| format!("Failed to read stdin: {}", e))?;
        let rev = review_source("stdin", lang, &buf);
        render_reviews(&[rev], &options)
    } else {
        let target_path = path.unwrap_or_else(|| PathBuf::from("."));
        let reviews = review_path(&target_path, options.from)?;
        render_reviews(&reviews, &options)
    };

    if let Some(out) = out_file {
        if let Some(parent) = out.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent)
                .map_err(|e| format!("Failed to create directory for '{}': {}", out.display(), e))?;
        }
        fs::write(&out, &rendered)
            .map_err(|e| format!("Failed to write '{}': {}", out.display(), e))?;
        println!("Wrote Clarity review -> {}", out.display());
    } else {
        let _ = io::stdout().write_all(rendered.as_bytes());
    }

    Ok(())
}

fn cmd_verify(args: &[String]) -> Result<(), String> {
    let mut path: Option<PathBuf> = None;
    let mut targets = Target::all().to_vec();
    let mut options = crate::formal::FormalVerifyOptions::default();
    let mut mermaid_dir: Option<PathBuf> = None;
    let mut conformance_dir: Option<PathBuf> = None;
    let mut compare_pair: Option<(String, String)> = None;
    let mut seed_range: Option<(u64, u64)> = None;
    let mut fuzz_duration_ms: Option<u64> = None;
    let mut format = ReportFormat::Text;
    let mut sim_trials: Option<usize> = None;
    let mut store_dir: Option<PathBuf> = None;
    let mut no_cache = false;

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
            "--solver" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --solver".to_string())?;
                options.solver = crate::formal::smt::SolverMode::parse_name(val).ok_or_else(|| {
                    format!(
                        "Invalid --solver '{}'. Expected 'dvc4', 'builtin', 'auto', 'z3', or 'cvc5'.",
                        val
                    )
                })?;
            }
            "--emit-smtlib" => options.emit_smtlib = true,
            "--check-js-safe-int" => options.check_js_safe_int = true,
            "--mermaid" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --mermaid".to_string())?;
                mermaid_dir = Some(PathBuf::from(val));
            }
            "--conformance" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --conformance".to_string())?;
                conformance_dir = Some(PathBuf::from(val));
            }
            "--compare" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --compare".to_string())?;
                let (left, right) = val.split_once(':').ok_or_else(|| {
                    format!(
                        "Invalid --compare '{}': expected '<fnA>:<fnB>'",
                        val
                    )
                })?;
                compare_pair = Some((left.trim().to_string(), right.trim().to_string()));
            }
            "--seed" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --seed".to_string())?;
                options.seed = val
                    .parse::<u64>()
                    .map_err(|_| format!("Invalid --seed '{}': expected an unsigned integer.", val))?;
            }
            "--seeds" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --seeds".to_string())?;
                seed_range = Some(parse_seed_range(val)?);
            }
            "--trials" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --trials".to_string())?;
                options.trials = val
                    .parse::<usize>()
                    .map_err(|_| format!("Invalid --trials '{}': expected a positive integer.", val))?;
            }
            "--fuzz" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --fuzz".to_string())?;
                if let Some(secs_str) = val.strip_suffix('s') {
                    let secs = secs_str.parse::<f64>().map_err(|_| {
                        format!("Invalid --fuzz duration '{}': expected e.g. '2s' or '5000'", val)
                    })?;
                    fuzz_duration_ms = Some((secs.max(0.05) * 1000.0) as u64);
                } else {
                    options.trials = val.parse::<usize>().map_err(|_| {
                        format!("Invalid --fuzz '{}': expected integer trials or '<n>s'", val)
                    })?;
                }
            }
            "--replay" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --replay".to_string())?;
                options.replay = Some(val.clone());
            }
            "--store" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --store".to_string())?;
                store_dir = Some(PathBuf::from(val));
            }
            "--no-cache" => no_cache = true,
            "--format" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --format".to_string())?;
                format = ReportFormat::parse(val)?;
            }
            "--sim" => {
                sim_trials.get_or_insert(sim::ModelSimConfig::default().trials);
            }
            "--sim-trials" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --sim-trials".to_string())?;
                sim_trials = Some(parse_positive_count("--sim-trials", val)?);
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

    if compare_pair.is_some() && (format == ReportFormat::Sarif || sim_trials.is_some()) {
        return Err("--compare does not support --format sarif, --sim, or --sim-trials.".to_string());
    }

    // Proof-first differential comparison mode: `clarity verify <path> --compare fnA:fnB`.
    if let Some((ref left_fn, ref right_fn)) = compare_pair {
        let (_sources, program) = crate::compile_path(&input, &targets)
            .map_err(|(sources, diags)| render_diagnostics(&diags, &sources))?;
        let seeds: Vec<u64> = if let Some((start, count)) = seed_range {
            (start..start.saturating_add(count)).collect()
        } else {
            vec![options.seed]
        };
        let deadline = fuzz_duration_ms
            .map(|ms| std::time::Instant::now() + std::time::Duration::from_millis(ms));
        let mut last_report = None;
        for s in seeds {
            let diff_opts = crate::formal::differential::DiffOptions {
                solver: options.solver,
                emit_smtlib: options.emit_smtlib,
                seed: s,
                trials: options.trials,
                replay: options.replay.clone(),
            };
            let rep = crate::formal::differential::compare_functions(
                &program, left_fn, right_fn, &diff_opts,
            );
            let ok = rep.is_ok();
            let proved = matches!(
                rep.verdict,
                crate::formal::differential::DiffVerdict::ProvedEquivalent { .. }
            );
            last_report = Some(rep);
            if !ok || proved {
                break;
            }
            if let Some(dl) = deadline
                && std::time::Instant::now() >= dl
            {
                break;
            }
        }
        if let Some(rep) = last_report {
            println!("{}", rep.format_summary());
            if !rep.is_ok() {
                return Err(format!(
                    "Differential equivalence check failed for '{}:{}'.",
                    left_fn, right_fn
                ));
            }
        }
        return Ok(());
    }

    let sdir = store_dir.unwrap_or_else(|| default_store_dir(&input));
    // Runs that write files, race a clock, or replay a token always execute.
    let is_repeatable = mermaid_dir.is_none()
        && conformance_dir.is_none()
        && sim_trials.is_none()
        && fuzz_duration_ms.is_none()
        && options.replay.is_none();
    let run_cache = if no_cache || !is_repeatable {
        None
    } else {
        RunCache::new(&sdir, args, options.solver)
    };
    if let Some(output) = run_cache.as_ref().and_then(RunCache::lookup) {
        print!("{output}");
        return Ok(());
    }

    let config_digest = RunInputs::of_config(&input).digest();
    let loaded = crate::project::load_project(&input)
        .map_err(|(sources, diags)| report_compile_errors(format, &sources, &diags))?;
    let program = crate::checker::check_project(&loaded, &targets)
        .map_err(|diags| report_compile_errors(format, &loaded.sources, &diags))?;
    let sources = &loaded.sources;

    // The cache only saves time, so a store that cannot be opened or written never fails a run.
    let mut store = if no_cache {
        None
    } else {
        ClarityStore::open(&sdir).map_err(|e| eprintln!("warning: {e}")).ok()
    };
    let mut report = match store.as_mut() {
        // A reused model has no diagram to write.
        Some(store) if mermaid_dir.is_none() => {
            let entries = store.entry_count();
            let report = crate::formal::verify_program_incremental(&program, &options, store);
            if store.entry_count() != entries
                && let Err(e) = store.save()
            {
                eprintln!("warning: {e}");
            }
            report
        }
        _ => crate::formal::verify_program(&program, &options),
    };

    // Multi-seed / time-bounded property fuzzing when `--seeds` or `--fuzz Ns` is supplied.
    if !report.has_failures() && (seed_range.is_some() || fuzz_duration_ms.is_some()) {
        let deadline = fuzz_duration_ms
            .map(|ms| std::time::Instant::now() + std::time::Duration::from_millis(ms));
        let extra_seeds: Vec<u64> = if let Some((start, count)) = seed_range {
            (start..start.saturating_add(count)).skip(1).collect()
        } else {
            (1u64..=64).map(|k| options.seed.wrapping_add(k)).collect()
        };
        for s in extra_seeds {
            if let Some(dl) = deadline
                && std::time::Instant::now() >= dl
            {
                break;
            }
            let prop_opts = crate::formal::property::PropertyRunOptions {
                default_seed: s,
                default_trials: options.trials,
                replay: None,
            };
            let run = crate::formal::property::run_program_properties(&program, &prop_opts);
            let failed = run.iter().any(|p| {
                matches!(
                    p.verdict,
                    crate::formal::property::PropertyVerdict::Failed { .. }
                )
            });
            if failed {
                report.properties = run;
                break;
            }
        }
    }

    if let Some(ref dir) = mermaid_dir {
        fs::create_dir_all(dir)
            .map_err(|e| format!("Failed to create Mermaid directory '{}': {}", dir.display(), e))?;
        for m in &report.models {
            let file_path = dir.join(format!("{}.mmd", sanitize_snake(&m.model_name)));
            fs::write(&file_path, &m.report.mermaid).map_err(|e| {
                format!(
                    "Failed to write Mermaid diagram '{}': {}",
                    file_path.display(),
                    e
                )
            })?;
        }
    }

    let mut generated_conformance: Vec<crate::formal::conformance::ConformanceSuite> = Vec::new();
    if let Some(ref dir) = conformance_dir {
        for module in &program.modules {
            let ts_import = format!("./{}.js", module.name);
            for model in &module.models {
                for &target in &targets {
                    let suite = crate::formal::conformance::generate_model_conformance(
                        model,
                        target,
                        &ts_import,
                        model.max_states.unwrap_or(2000),
                    );
                    let subdir = dir.join(match target {
                        Target::TypeScript => "ts",
                        Target::Go => "go",
                        Target::Rust => "rust",
                    });
                    fs::create_dir_all(&subdir).map_err(|e| {
                        format!(
                            "Failed to create conformance directory '{}': {}",
                            subdir.display(),
                            e
                        )
                    })?;
                    let file_path = subdir.join(&suite.filename);
                    fs::write(&file_path, &suite.code).map_err(|e| {
                        format!(
                            "Failed to write conformance suite '{}': {}",
                            file_path.display(),
                            e
                        )
                    })?;
                    generated_conformance.push(suite);
                }
            }
        }
    }

    let simulations = sim_trials.map(|trials| {
        let config = sim::ModelSimConfig {
            seed: options.seed,
            trials,
            ..sim::ModelSimConfig::default()
        };
        simulate_models(&input, &program, &config)
    });
    let simulation_diags: Vec<Diagnostic> = simulations
        .iter()
        .flatten()
        .filter_map(SimulationResult::to_diagnostic)
        .collect();
    let has_failures = report.has_failures() || !simulation_diags.is_empty();

    let output = match format {
        ReportFormat::Json => {
            let json = render_verify_report_json(
                &program.config.name,
                &options,
                &report,
                simulations.as_deref(),
            );
            format!("{json}\n")
        }
        ReportFormat::Sarif => {
            let mut results = verify_report_sarif(&input, &report);
            results.extend(
                simulations
                    .iter()
                    .flatten()
                    .filter_map(SimulationResult::to_sarif),
            );
            format!("{}\n", render_sarif(&results, sources))
        }
        ReportFormat::Text => render_verify_report_text(
            &input,
            &program.config.name,
            &options,
            &report,
            simulations.as_deref(),
            mermaid_dir.as_deref(),
            conformance_dir.as_deref(),
            &generated_conformance,
        ),
    };
    print!("{output}");

    if has_failures {
        if format != ReportFormat::Text {
            return Err("Formal verification reported failures.".to_string());
        }
        let mut diags = report.to_diagnostics();
        diags.extend(simulation_diags);
        return Err(render_diagnostics(&diags, sources));
    }

    // An external solver can give up on a busy machine and succeed later, so an undecided
    // obligation is worth another try. The built-in prover always answers the same.
    let is_final = report.contracts.unknown_count() == 0
        || crate::formal::smt::external_solver_available(options.solver).is_none();
    if is_final
        && let Some(cache) = &run_cache
        // The loader read the project files between these two digests.
        && config_digest.is_some()
        && config_digest == RunInputs::of_config(&input).digest()
        && let Some(inputs) = RunInputs::of_project(&input, &loaded)
        && let Some(input_digest) = inputs.digest_as_loaded(&loaded)
        && let Err(e) = cache.save(&inputs, &input_digest, &output)
    {
        eprintln!("warning: {e}");
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn render_verify_report_text(
    input: &Path,
    project_name: &str,
    options: &crate::formal::FormalVerifyOptions,
    report: &FormalVerifyReport,
    simulations: Option<&[SimulationResult]>,
    mermaid_dir: Option<&Path>,
    conformance_dir: Option<&Path>,
    generated_conformance: &[crate::formal::conformance::ConformanceSuite],
) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "Clarity Formal Verification: '{}' (solver: {})",
        project_name,
        options.solver.as_str()
    );
    let _ = writeln!(
        out,
        "  Contracts: {} proved, {} disproved, {} unknown ({} total)",
        report.contracts.proved_count(),
        report.contracts.disproved_count(),
        report.contracts.unknown_count(),
        report.contracts.obligations.len()
    );
    for ob in &report.contracts.obligations {
        match &ob.result {
            crate::formal::smt::ProofResult::Proved => {
                let _ = writeln!(
                    out,
                    "    [PROVED] {}: {} ({})",
                    ob.function_name,
                    ob.description,
                    ob.kind.label()
                );
            }
            crate::formal::smt::ProofResult::Disproved(ce) => {
                let _ = writeln!(
                    out,
                    "    [DISPROVED] {}: {} ({}) | counterexample: {}",
                    ob.function_name,
                    ob.description,
                    ob.kind.label(),
                    ce.format_inline()
                );
            }
            crate::formal::smt::ProofResult::Unknown(reason) => {
                let _ = writeln!(
                    out,
                    "    [UNKNOWN] {}: {} ({}) | {}",
                    ob.function_name,
                    ob.description,
                    ob.kind.label(),
                    reason
                );
            }
        }
        if options.emit_smtlib
            && let Some(ref smt) = ob.smtlib2
        {
            let _ = writeln!(out, "--- SMT-LIB2 ({} / {}) ---\n{}\n---", ob.function_name, ob.kind.label(), smt.trim());
        }
    }

    if !report.models.is_empty() {
        let _ = writeln!(out, "  Models: {}", report.models.len());
        for m in &report.models {
            match &m.report.verdict {
                crate::formal::model_engine::ModelVerdict::Proved { stats } => {
                    let _ = writeln!(
                        out,
                        "    [PROVED] model {} ({} states, {} transitions, max depth {}, {} SCCs)",
                        m.model_name,
                        stats.states_explored,
                        stats.transitions_explored,
                        stats.max_depth,
                        stats.scc_count
                    );
                }
                crate::formal::model_engine::ModelVerdict::Bounded { stats, reason } => {
                    let _ = writeln!(
                        out,
                        "    [BOUNDED] model {} ({} states, max depth {}): {}",
                        m.model_name, stats.states_explored, stats.max_depth, reason
                    );
                }
                crate::formal::model_engine::ModelVerdict::Violated {
                    property,
                    detail,
                    stats,
                    ..
                } => {
                    let _ = writeln!(
                        out,
                        "    [VIOLATED] model {} failed '{}': {} ({} states explored)",
                        m.model_name, property, detail, stats.states_explored
                    );
                }
            }
        }
    }

    if let Some(simulations) = simulations {
        let _ = writeln!(out, "  Deterministic chaos simulations: {}", simulations.len());
        for result in simulations {
            let _ = writeln!(out, "{}", result.text_line());
        }
    }

    if !report.properties.is_empty() {
        let _ = writeln!(out, "  Properties: {}", report.properties.len());
        for p in &report.properties {
            match &p.verdict {
                crate::formal::property::PropertyVerdict::Passed { trials, seed } => {
                    let _ = writeln!(
                        out,
                        "    [PASSED] \"{}\" ({} trials, seed {})",
                        p.property_name, trials, seed
                    );
                }
                crate::formal::property::PropertyVerdict::Failed {
                    trial,
                    shrink_steps,
                    shrunk_inputs,
                    replay_token,
                    detail,
                    ..
                } => {
                    let inputs = shrunk_inputs
                        .iter()
                        .map(|(k, v)| format!("{} = {}", k, v))
                        .collect::<Vec<_>>()
                        .join(", ");
                    let _ = writeln!(
                        out,
                        "    [FAILED] \"{}\" on trial {} (shrunk in {} steps): {} | inputs: {} | replay: clarity verify {} --replay {}",
                        p.property_name,
                        trial,
                        shrink_steps,
                        detail,
                        inputs,
                        input.display(),
                        replay_token
                    );
                }
            }
        }
    }

    if !report.budgets.is_empty() {
        let _ = writeln!(out, "  Static Budgets (zero runtime overhead): {}", report.budgets.len());
        for (b, _) in &report.budgets {
            match &b.verdict {
                crate::formal::budget::BudgetVerdict::Proved {
                    actual_bound,
                    limit,
                } => {
                    let _ = writeln!(
                        out,
                        "    [PROVED] {} {}: bound {} <= limit {}",
                        b.function_name, b.resource, actual_bound, limit
                    );
                }
                crate::formal::budget::BudgetVerdict::Exceeded { reason, .. } => {
                    let _ = writeln!(
                        out,
                        "    [EXCEEDED] {} {}: {}",
                        b.function_name, b.resource, reason
                    );
                }
            }
        }
    }

    if let Some(dir) = mermaid_dir
        && !report.models.is_empty()
    {
        let _ = writeln!(out, "  Mermaid diagrams written to {}", dir.display());
    }

    if let Some(dir) = conformance_dir
        && !generated_conformance.is_empty()
    {
        let _ = writeln!(
            out,
            "  Conformance suites ({} files) written to {}",
            generated_conformance.len(),
            dir.display()
        );
        for suite in generated_conformance {
            let _ = writeln!(
                out,
                "    [{}] {} ({} states, {} transitions, {} negative guards)",
                suite.target.as_str(),
                suite.filename,
                suite.states_covered,
                suite.transitions_covered,
                suite.negative_guards_checked
            );
        }
    }
    out
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ReportFormat {
    Text,
    Json,
    Sarif,
}

impl ReportFormat {
    fn parse(value: &str) -> Result<Self, String> {
        match value.trim().to_ascii_lowercase().as_str() {
            "text" | "plain" => Ok(Self::Text),
            "json" => Ok(Self::Json),
            "sarif" => Ok(Self::Sarif),
            _ => Err(format!(
                "Invalid --format '{}'. Expected 'text', 'json', or 'sarif'.",
                value
            )),
        }
    }
}

fn parse_positive_count(flag: &str, value: &str) -> Result<usize, String> {
    value
        .parse::<usize>()
        .ok()
        .filter(|count| *count > 0)
        .ok_or_else(|| format!("Invalid {flag} '{value}': expected a positive integer."))
}

/// Quotes `value` for a POSIX shell when it holds more than plain path characters.
fn shell_quote(value: &str) -> String {
    let is_plain = !value.is_empty()
        && value
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || "/._-+:@%=,".contains(c));
    if is_plain {
        value.to_string()
    } else {
        format!("'{}'", value.replace('\'', "'\\''"))
    }
}

/// Result of simulating or replaying one model or built-in cluster.
struct SimulationResult {
    kind: &'static str,
    name: String,
    trials_run: usize,
    trials_passed: usize,
    inconclusive: usize,
    summary: String,
    finding: Option<SimulationFinding>,
}

struct SimulationFinding {
    code: &'static str,
    property: String,
    detail: String,
    /// Shrunk counterexample, one event per line.
    trace: String,
    /// `None` for a built-in cluster, which has no Clarity source.
    span: Option<Span>,
    replay_token: String,
    replay_command: String,
}

impl SimulationResult {
    fn status(&self) -> &'static str {
        match self.finding {
            Some(_) => "failed",
            None if self.inconclusive > 0 => "inconclusive",
            None => "passed",
        }
    }

    fn text_line(&self) -> String {
        format!(
            "    [{}] {} {} ({})",
            self.status().to_ascii_uppercase(),
            self.kind,
            self.name,
            self.summary
        )
    }

    fn to_diagnostic(&self) -> Option<Diagnostic> {
        let finding = self.finding.as_ref()?;
        let message = format!(
            "Simulation of {} '{}' violated '{}': {}\n{}",
            self.kind, self.name, finding.property, finding.detail, finding.trace
        );
        let diagnostic = match finding.span {
            Some(span) => Diagnostic::error(finding.code, message, span),
            None => Diagnostic::global(finding.code, message),
        };
        Some(diagnostic.with_hint(format!("Replay exactly: {}", finding.replay_command)))
    }

    fn to_json(&self) -> JsonValue {
        let mut entries = vec![
            ("kind", JsonValue::str(self.kind)),
            ("name", JsonValue::str(&self.name)),
            ("status", JsonValue::str(self.status())),
            ("trialsRun", json_count(self.trials_run)),
            ("trialsPassed", json_count(self.trials_passed)),
            ("inconclusive", json_count(self.inconclusive)),
            ("summary", JsonValue::str(&self.summary)),
        ];
        if let Some(finding) = &self.finding {
            entries.extend([
                ("property", JsonValue::str(&finding.property)),
                ("detail", JsonValue::str(&finding.detail)),
                ("trace", finding.trace_json()),
                ("replayToken", JsonValue::str(&finding.replay_token)),
                ("replayCommand", JsonValue::str(&finding.replay_command)),
            ]);
        }
        JsonValue::obj(entries)
    }

    fn to_sarif(&self) -> Option<SarifResult> {
        let finding = self.finding.as_ref()?;
        let mut result = SarifResult::from_diagnostic(&self.to_diagnostic()?);
        result.logical_name = Some(self.name.clone());
        result.properties = vec![
            ("property", JsonValue::str(&finding.property)),
            ("trace", finding.trace_json()),
            ("replayToken", JsonValue::str(&finding.replay_token)),
            ("replayCommand", JsonValue::str(&finding.replay_command)),
        ];
        Some(result)
    }
}

impl SimulationFinding {
    fn trace_json(&self) -> JsonValue {
        JsonValue::Array(
            self.trace
                .lines()
                .map(|line| JsonValue::str(line.trim()))
                .collect(),
        )
    }
}

fn json_count(count: usize) -> JsonValue {
    JsonValue::Int(i64::try_from(count).unwrap_or(i64::MAX))
}

fn model_replay_command(input: &Path, token: &str) -> String {
    format!(
        "clarity sim {} --replay {token}",
        shell_quote(&input.to_string_lossy())
    )
}

fn simulate_models(
    input: &Path,
    program: &CheckedProgram,
    config: &sim::ModelSimConfig,
) -> Vec<SimulationResult> {
    sim::simulate_program_models(program, config)
        .into_iter()
        .map(|report| {
            let mut summary = format!(
                "{} trials, {} actions, {} crash recoveries, {} distinct states, {} virtual ms",
                report.trials_run,
                report.actions_run,
                report.crashes,
                report.distinct_states,
                report.virtual_ms
            );
            let finding = report.failure.map(|failure| {
                summary.push_str(&format!(
                    "; trial {} failed after {} steps, shrunk to {}",
                    failure.trial,
                    failure.original_steps,
                    failure.shrunk_trace.len() - 1
                ));
                SimulationFinding {
                    code: MODEL_SIMULATION_RULE,
                    property: failure.violation.property,
                    detail: failure.violation.detail,
                    trace: sim::format_model_trace(&failure.shrunk_trace),
                    span: Some(report.span),
                    replay_command: model_replay_command(input, &failure.replay_token),
                    replay_token: failure.replay_token,
                }
            });
            SimulationResult {
                kind: "model",
                name: report.model_name,
                trials_run: report.trials_run,
                trials_passed: report.trials_passed,
                inconclusive: 0,
                summary,
                finding,
            }
        })
        .collect()
}

fn replay_model(
    input: &Path,
    program: &CheckedProgram,
    token: &str,
) -> Result<SimulationResult, String> {
    if !sim::is_model_replay_token(token) {
        return Err(format!(
            "Replay token '{token}' does not belong to a model. Replay it with '--builtin <name>'."
        ));
    }
    let replay = sim::replay_clarity_model_token(program, token)?;
    let steps = replay.trace.len() - 1;
    let (summary, violation) = match replay.outcome {
        sim::ModelReplayOutcome::Reproduced(violation) => (
            format!("replay reproduced the violation in {steps} steps"),
            Some(violation),
        ),
        sim::ModelReplayOutcome::Passed => (
            format!("replay ran {steps} steps and the violation no longer occurs"),
            None,
        ),
        sim::ModelReplayOutcome::Diverged { step, action } => (
            format!("the recorded trace cannot happen any more: '{action}' is disabled at step {step}"),
            None,
        ),
    };
    Ok(SimulationResult {
        kind: "model",
        name: replay.model_name,
        trials_run: 1,
        trials_passed: usize::from(violation.is_none()),
        inconclusive: 0,
        summary,
        finding: violation.map(|violation| SimulationFinding {
            code: MODEL_SIMULATION_RULE,
            property: violation.property,
            detail: violation.detail,
            trace: sim::format_model_trace(&replay.trace),
            span: Some(replay.span),
            replay_token: token.to_string(),
            replay_command: model_replay_command(input, token),
        }),
    })
}

#[derive(Debug, Clone, Copy)]
struct BuiltinCluster {
    name: &'static str,
    bug: sim::KvBugMode,
}

const BUILTIN_CLUSTERS: [BuiltinCluster; 3] = [
    BuiltinCluster {
        name: "kv-raft",
        bug: sim::KvBugMode::None,
    },
    BuiltinCluster {
        name: "kv-skip-fsync",
        bug: sim::KvBugMode::SkipFsync,
    },
    BuiltinCluster {
        name: "kv-stale-read",
        bug: sim::KvBugMode::StaleLeaderRead,
    },
];

impl BuiltinCluster {
    fn parse(name: &str) -> Result<Self, String> {
        BUILTIN_CLUSTERS
            .into_iter()
            .find(|cluster| cluster.name == name)
            .ok_or_else(|| {
                let known = BUILTIN_CLUSTERS.map(|cluster| cluster.name).join("', '");
                format!("Invalid --builtin '{name}'. Expected one of '{known}'.")
            })
    }

    fn finding(
        self,
        profile: sim::FaultProfile,
        kind: &sim::SimFailureKind<sim::KvOp, sim::KvResp>,
        faults: &[sim::InjectedFault],
        token: &str,
    ) -> SimulationFinding {
        let mut trace = String::new();
        let (property, detail) = match kind {
            sim::SimFailureKind::NonLinearizable { counterexample } => {
                trace.push_str("  Client history without a valid sequential order:");
                for call in counterexample {
                    let result = match (&call.resp, call.return_time) {
                        (Some(resp), Some(end)) => format!("{resp:?} at {end} ms"),
                        _ => "no response".to_string(),
                    };
                    trace.push_str(&format!(
                        "\n    client {} at {} ms: {:?} -> {}",
                        call.thread, call.invoke_time, call.op, result
                    ));
                }
                (
                    "linearizability".to_string(),
                    "no sequential order explains what the clients saw".to_string(),
                )
            }
            sim::SimFailureKind::InvariantViolated(violation) => {
                (violation.name.to_string(), violation.detail.clone())
            }
        };
        if !trace.is_empty() {
            trace.push('\n');
        }
        trace.push_str(&format!("  Fault schedule ({} events):", faults.len()));
        for fault in faults {
            trace.push_str(&format!("\n    #{} {:?}", fault.index, fault.event));
        }
        SimulationFinding {
            code: CLUSTER_SIMULATION_RULE,
            property,
            detail,
            trace,
            span: None,
            replay_token: token.to_string(),
            replay_command: format!(
                "clarity sim --builtin {} --fault-profile {} --replay {token}",
                self.name,
                profile.as_str()
            ),
        }
    }

    fn simulate(self, profile: sim::FaultProfile, config: &sim::SimVerifyConfig) -> SimulationResult {
        let report = sim::verify_simulation(&sim::KvClusterSim::new(self.bug), config);
        let mut summary = format!(
            "{} trials, {} completed and {} pending operations, {} injected faults",
            report.trials_run,
            report.completed_ops,
            report.pending_ops,
            report.fault_counts.values().sum::<usize>()
        );
        if !report.inconclusive_seeds.is_empty() {
            summary.push_str(&format!(
                ", {} trials reached the linearizability state limit",
                report.inconclusive_seeds.len()
            ));
        }
        let finding = report.failure.map(|failure| {
            summary.push_str(&format!(
                "; trial {} failed, shrunk from {} to {} fault events",
                failure.trial,
                failure.original_faults.len(),
                failure.shrunk_faults.len()
            ));
            self.finding(
                profile,
                &failure.kind,
                &failure.shrunk_faults,
                &failure.replay_token,
            )
        });
        SimulationResult {
            kind: "builtin",
            name: self.name.to_string(),
            trials_run: report.trials_run,
            trials_passed: report.trials_passed,
            inconclusive: report.inconclusive_seeds.len(),
            summary,
            finding,
        }
    }

    fn replay(
        self,
        profile: sim::FaultProfile,
        config: &sim::SimVerifyConfig,
        token: &str,
    ) -> Result<SimulationResult, String> {
        if sim::is_model_replay_token(token) {
            return Err(format!(
                "Replay token '{token}' belongs to a Clarity model. Replay it with 'clarity sim <path>'."
            ));
        }
        let replay = sim::replay_simulation(&sim::KvClusterSim::new(self.bug), config, token)?;
        let steps = replay.run.steps;
        let (summary, finding, inconclusive) = match &replay.outcome {
            sim::SimOutcome::Failed(kind) => (
                format!("replay reproduced the violation in {steps} events"),
                Some(self.finding(profile, kind, &replay.run.faults, token)),
                0,
            ),
            sim::SimOutcome::Passed => (
                format!("replay ran {steps} events without a violation"),
                None,
                0,
            ),
            sim::SimOutcome::Inconclusive { reason } => (reason.clone(), None, 1),
        };
        Ok(SimulationResult {
            kind: "builtin",
            name: self.name.to_string(),
            trials_run: 1,
            trials_passed: usize::from(replay.outcome == sim::SimOutcome::Passed),
            inconclusive,
            summary,
            finding,
        })
    }
}

/// Seeded bugs can need several hundred schedules, and one schedule takes about a millisecond.
const BUILTIN_DEFAULT_TRIALS: usize = 1_000;

fn cmd_sim(args: &[String]) -> Result<(), String> {
    let mut path: Option<PathBuf> = None;
    let mut builtin: Option<BuiltinCluster> = None;
    let mut seed = 1u64;
    let mut trials: Option<usize> = None;
    let mut steps: Option<usize> = None;
    let mut profile = sim::FaultProfile::default();
    let mut replay: Option<String> = None;
    let mut format = ReportFormat::Text;

    let mut rest = args.iter();
    while let Some(arg) = rest.next() {
        let mut value = || {
            rest.next()
                .ok_or_else(|| format!("Missing value for {arg}"))
        };
        match arg.as_str() {
            "--builtin" => builtin = Some(BuiltinCluster::parse(value()?)?),
            "--seed" => {
                let text = value()?;
                seed = text.parse().map_err(|_| {
                    format!("Invalid --seed '{text}': expected an unsigned integer.")
                })?;
            }
            "--trials" => trials = Some(parse_positive_count(arg, value()?)?),
            "--steps" => steps = Some(parse_positive_count(arg, value()?)?),
            "--fault-profile" => {
                let text = value()?;
                profile = sim::FaultProfile::parse_name(text).ok_or_else(|| {
                    format!(
                        "Invalid --fault-profile '{text}'. Expected 'mild', 'chaos', or 'extreme'."
                    )
                })?;
            }
            "--replay" => replay = Some(value()?.clone()),
            "--format" => format = ReportFormat::parse(value()?)?,
            option if option.starts_with('-') => {
                return Err(format!("Unknown option '{option}'"));
            }
            text if path.is_some() => return Err(format!("Unexpected argument '{text}'")),
            text => path = Some(PathBuf::from(text)),
        }
    }

    let (sources, project, results) = match (path, builtin) {
        (Some(_), Some(_)) => {
            return Err("Use either a path or --builtin with 'clarity sim', not both.".to_string());
        }
        (None, None) => {
            return Err(
                "Missing input for 'clarity sim'. Give a path or --builtin kv-raft|kv-skip-fsync|kv-stale-read."
                    .to_string(),
            );
        }
        (None, Some(cluster)) => {
            let defaults = sim::SimVerifyConfig::default();
            let config = sim::SimVerifyConfig {
                seed,
                trials: trials.unwrap_or(BUILTIN_DEFAULT_TRIALS),
                max_steps: steps.unwrap_or(defaults.max_steps),
                faults: profile.config(),
                ..defaults
            };
            let result = match &replay {
                Some(token) => cluster.replay(profile, &config, token)?,
                None => cluster.simulate(profile, &config),
            };
            (SourceMap::new(), cluster.name.to_string(), vec![result])
        }
        (Some(input), None) => {
            let (sources, program) = crate::compile_path(&input, &Target::all())
                .map_err(|(sources, diags)| report_compile_errors(format, &sources, &diags))?;
            let defaults = sim::ModelSimConfig::default();
            let config = sim::ModelSimConfig {
                seed,
                trials: trials.unwrap_or(defaults.trials),
                max_steps: steps.unwrap_or(defaults.max_steps),
                faults: profile.config(),
            };
            let results = match &replay {
                Some(token) => vec![replay_model(&input, &program, token)?],
                None => simulate_models(&input, &program, &config),
            };
            if results.is_empty() {
                return Err(format!(
                    "'{}' declares no 'model', so there is nothing to simulate.",
                    input.display()
                ));
            }
            (sources, program.config.name, results)
        }
    };

    let diags: Vec<Diagnostic> = results
        .iter()
        .filter_map(SimulationResult::to_diagnostic)
        .collect();
    match format {
        ReportFormat::Text => {
            let mode = match &replay {
                Some(token) => format!("replay {token}"),
                None => format!("seed {seed}"),
            };
            println!(
                "Clarity Deterministic Simulation: '{project}' ({mode}, fault profile: {})",
                profile.as_str()
            );
            for result in &results {
                println!("{}", result.text_line());
            }
            if diags.is_empty() {
                Ok(())
            } else {
                Err(render_diagnostics(&diags, &sources))
            }
        }
        ReportFormat::Json => {
            let report = JsonValue::obj(vec![
                ("project", JsonValue::str(project)),
                ("ok", JsonValue::Bool(diags.is_empty())),
                // A JSON number cannot hold every 64-bit seed exactly.
                ("seed", JsonValue::str(seed.to_string())),
                ("faultProfile", JsonValue::str(profile.as_str())),
                ("replay", replay.map_or(JsonValue::Null, JsonValue::str)),
                (
                    "simulations",
                    JsonValue::Array(results.iter().map(SimulationResult::to_json).collect()),
                ),
            ]);
            println!("{}", report.to_json_string());
            simulation_exit(&diags)
        }
        ReportFormat::Sarif => {
            let findings: Vec<SarifResult> = results
                .iter()
                .filter_map(SimulationResult::to_sarif)
                .collect();
            println!("{}", render_sarif(&findings, &sources));
            simulation_exit(&diags)
        }
    }
}

fn simulation_exit(diags: &[Diagnostic]) -> Result<(), String> {
    if diags.is_empty() {
        Ok(())
    } else {
        Err("Simulation found a violation.".to_string())
    }
}

/// Prints compile errors as SARIF when that format is active. Returns the text for stderr.
fn report_compile_errors(
    format: ReportFormat,
    sources: &SourceMap,
    diags: &[Diagnostic],
) -> String {
    if format == ReportFormat::Sarif {
        let results: Vec<SarifResult> = diags.iter().map(SarifResult::from_diagnostic).collect();
        println!("{}", render_sarif(&results, sources));
    }
    render_diagnostics(diags, sources)
}

// --- SARIF 2.1.0 ---

const MODEL_SIMULATION_RULE: &str = "E613";
const CLUSTER_SIMULATION_RULE: &str = "E614";

const SARIF_RULES: [(&str, &str, &str); 14] = [
    ("E601", "PostconditionFailed", "A function result breaks an 'ensure' contract or return refinement."),
    ("E602", "PreconditionFailed", "A call breaks a 'require' contract or parameter refinement."),
    ("E603", "RecordInvariantFailed", "A record value breaks an 'invariant' clause."),
    ("E604", "ProofFailed", "A 'prove' statement does not hold on every path."),
    ("E605", "DivisionByZero", "A divisor can be zero."),
    ("E606", "UnsafeInteger", "An integer can leave the JavaScript safe range."),
    ("E607", "ModelViolated", "A reachable model state or cycle breaks a declared property."),
    ("E608", "ModelBounded", "Model exploration reached its limit before a proof."),
    ("E609", "PropertyFailed", "A property test found a counterexample."),
    ("E610", "LoopInvariantFailed", "A loop does not establish or preserve its invariant."),
    ("E611", "TerminationFailed", "A 'decreases' measure does not decrease toward a lower bound."),
    ("E612", "BudgetExceeded", "A static resource budget is exceeded or cannot be proved."),
    (MODEL_SIMULATION_RULE, "ModelSimulationFailed", "A simulated model schedule breaks an invariant."),
    (CLUSTER_SIMULATION_RULE, "ClusterSimulationFailed", "A simulated cluster run breaks a consistency check."),
];

struct SarifResult {
    rule_id: &'static str,
    level: &'static str,
    message: String,
    span: Option<Span>,
    logical_name: Option<String>,
    properties: Vec<(&'static str, JsonValue)>,
}

impl SarifResult {
    fn from_diagnostic(diagnostic: &Diagnostic) -> Self {
        let message = match &diagnostic.hint {
            Some(hint) => format!("{}\nHint: {}", diagnostic.message, hint),
            None => diagnostic.message.clone(),
        };
        Self {
            rule_id: diagnostic.code,
            level: "error",
            message,
            span: diagnostic.span,
            logical_name: None,
            properties: Vec::new(),
        }
    }

    fn to_json(&self, rule_index: usize, sources: &SourceMap) -> JsonValue {
        let mut location = Vec::new();
        if let Some(span) = self.span
            && let Some(file) = sources.get(span.file)
        {
            let (start_line, start_column) = file.line_col(span.start);
            let (end_line, end_column) = file.line_col(span.end.max(span.start));
            location.push((
                "physicalLocation",
                JsonValue::obj(vec![
                    (
                        "artifactLocation",
                        JsonValue::obj(vec![("uri", JsonValue::str(sarif_uri(&file.path)))]),
                    ),
                    (
                        "region",
                        JsonValue::obj(vec![
                            ("startLine", json_count(start_line)),
                            ("startColumn", json_count(start_column)),
                            ("endLine", json_count(end_line)),
                            ("endColumn", json_count(end_column)),
                        ]),
                    ),
                ]),
            ));
        }
        if let Some(name) = &self.logical_name {
            location.push((
                "logicalLocations",
                JsonValue::Array(vec![JsonValue::obj(vec![("name", JsonValue::str(name))])]),
            ));
        }
        let mut entries = vec![
            ("ruleId", JsonValue::str(self.rule_id)),
            ("ruleIndex", json_count(rule_index)),
            ("level", JsonValue::str(self.level)),
            (
                "message",
                JsonValue::obj(vec![("text", JsonValue::str(&self.message))]),
            ),
        ];
        if !location.is_empty() {
            entries.push(("locations", JsonValue::Array(vec![JsonValue::obj(location)])));
        }
        if !self.properties.is_empty() {
            entries.push(("properties", JsonValue::obj(self.properties.clone())));
        }
        JsonValue::obj(entries)
    }
}

/// Relative URI for files below the current directory, so code hosts can match them to the
/// repository. Other files get an absolute `file://` URI.
fn sarif_uri(path: &Path) -> String {
    let current = env::current_dir().and_then(fs::canonicalize);
    let relative = match &current {
        Ok(dir) => path.strip_prefix(dir).ok(),
        Err(_) => None,
    };
    match relative {
        Some(relative) => crate::lsp::path_to_uri(&Path::new("/").join(relative))
            .trim_start_matches("file:///")
            .to_string(),
        None if path.is_absolute() => crate::lsp::path_to_uri(path),
        None => crate::lsp::path_to_uri(&Path::new("/").join(path))
            .trim_start_matches("file:///")
            .to_string(),
    }
}

fn render_sarif(results: &[SarifResult], sources: &SourceMap) -> String {
    let mut rule_ids: Vec<&str> = SARIF_RULES.iter().map(|(id, ..)| *id).collect();
    let mut rules: Vec<JsonValue> = SARIF_RULES
        .iter()
        .map(|(id, name, description)| {
            JsonValue::obj(vec![
                ("id", JsonValue::str(*id)),
                ("name", JsonValue::str(*name)),
                (
                    "shortDescription",
                    JsonValue::obj(vec![("text", JsonValue::str(*description))]),
                ),
            ])
        })
        .collect();
    let mut rendered = Vec::with_capacity(results.len());
    for result in results {
        let rule_index = rule_ids
            .iter()
            .position(|id| *id == result.rule_id)
            .unwrap_or_else(|| {
                // Compile errors use codes outside the verification rules.
                rule_ids.push(result.rule_id);
                rules.push(JsonValue::obj(vec![("id", JsonValue::str(result.rule_id))]));
                rule_ids.len() - 1
            });
        rendered.push(result.to_json(rule_index, sources));
    }
    let driver = JsonValue::obj(vec![
        ("name", JsonValue::str("Clarity")),
        ("version", JsonValue::str(env!("CARGO_PKG_VERSION"))),
        ("rules", JsonValue::Array(rules)),
    ]);
    let run = JsonValue::obj(vec![
        ("tool", JsonValue::obj(vec![("driver", driver)])),
        ("columnKind", JsonValue::str("unicodeCodePoints")),
        ("results", JsonValue::Array(rendered)),
    ]);
    JsonValue::obj(vec![
        (
            "$schema",
            JsonValue::str("https://json.schemastore.org/sarif-2.1.0.json"),
        ),
        ("version", JsonValue::str("2.1.0")),
        ("runs", JsonValue::Array(vec![run])),
    ])
    .to_json_string()
}

fn verify_report_sarif(input: &Path, report: &FormalVerifyReport) -> Vec<SarifResult> {
    let mut results = Vec::new();

    let mut disproved = report.contracts.to_diagnostics().into_iter();
    for obligation in &report.contracts.obligations {
        let function = ("function", JsonValue::str(&obligation.function_name));
        let kind = ("obligation", JsonValue::str(obligation.kind.label()));
        match &obligation.result {
            ProofResult::Proved => {}
            ProofResult::Disproved(counterexample) => {
                let Some(diagnostic) = disproved.next() else {
                    unreachable!("every disproved obligation has one diagnostic");
                };
                let values = counterexample
                    .values
                    .iter()
                    .map(|(name, value)| (name.clone(), counterexample_json(value)))
                    .collect();
                results.push(SarifResult {
                    properties: vec![function, kind, ("counterexample", JsonValue::Object(values))],
                    ..SarifResult::from_diagnostic(&diagnostic)
                });
            }
            ProofResult::Unknown(reason) => results.push(SarifResult {
                rule_id: obligation.kind.diagnostic_code(),
                level: "warning",
                message: format!(
                    "Could not decide {} in '{}': {} ({})",
                    obligation.kind.label(),
                    obligation.function_name,
                    obligation.description,
                    reason
                ),
                span: Some(obligation.span),
                logical_name: None,
                properties: vec![function, kind],
            }),
        }
    }

    results.extend(
        report
            .models
            .iter()
            .filter_map(|model| model.to_diagnostic())
            .map(|diagnostic| SarifResult::from_diagnostic(&diagnostic)),
    );

    for property in &report.properties {
        let PropertyVerdict::Failed {
            shrunk_inputs,
            replay_token,
            ..
        } = &property.verdict
        else {
            continue;
        };
        let Some(diagnostic) = property.to_diagnostic() else {
            continue;
        };
        let inputs = shrunk_inputs
            .iter()
            .map(|(name, value)| (name.clone(), JsonValue::str(value.to_string())))
            .collect();
        let mut result = SarifResult::from_diagnostic(&diagnostic);
        result.properties.push(("counterexample", JsonValue::Object(inputs)));
        if !replay_token.is_empty() {
            result.properties.push((
                "replayCommand",
                JsonValue::str(format!(
                    "clarity verify {} --replay {}",
                    shell_quote(&input.to_string_lossy()),
                    shell_quote(replay_token)
                )),
            ));
        }
        results.push(result);
    }

    for (budget, span) in &report.budgets {
        let BudgetVerdict::Exceeded {
            actual_bound,
            limit,
            reason,
        } = &budget.verdict
        else {
            continue;
        };
        results.push(SarifResult {
            rule_id: "E612",
            level: "error",
            message: format!(
                "Static budget '{}' on '{}' failed: {}",
                budget.resource, budget.function_name, reason
            ),
            span: Some(*span),
            logical_name: None,
            properties: vec![
                ("function", JsonValue::str(&budget.function_name)),
                ("resource", JsonValue::str(&budget.resource)),
                ("limit", JsonValue::str(limit.to_string())),
                (
                    "actualBound",
                    actual_bound.map_or(JsonValue::Null, |bound| JsonValue::str(bound.to_string())),
                ),
            ],
        });
    }
    results
}

fn counterexample_json(value: &CounterexampleValue) -> JsonValue {
    match value {
        CounterexampleValue::Bool(value) => JsonValue::Bool(*value),
        CounterexampleValue::Int(value) => match i64::try_from(*value) {
            Ok(value) => JsonValue::Int(value),
            Err(_) => JsonValue::str(value.to_string()),
        },
    }
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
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

fn render_verify_report_json(
    project_name: &str,
    options: &crate::formal::FormalVerifyOptions,
    report: &crate::formal::FormalVerifyReport,
    simulations: Option<&[SimulationResult]>,
) -> String {
    let obligations_json: Vec<String> = report
        .contracts
        .obligations
        .iter()
        .map(|ob| {
            let (status, detail) = match &ob.result {
                crate::formal::smt::ProofResult::Proved => ("proved", String::new()),
                crate::formal::smt::ProofResult::Disproved(ce) => ("disproved", ce.format_inline()),
                crate::formal::smt::ProofResult::Unknown(r) => ("unknown", r.clone()),
            };
            format!(
                "{{\"module\":{},\"function\":{},\"kind\":{},\"description\":{},\"status\":{},\"detail\":{}}}",
                json_escape(&ob.module_name),
                json_escape(&ob.function_name),
                json_escape(ob.kind.label()),
                json_escape(&ob.description),
                json_escape(status),
                json_escape(&detail)
            )
        })
        .collect();

    let models_json: Vec<String> = report
        .models
        .iter()
        .map(|m| {
            let (status, states, transitions, detail) = match &m.report.verdict {
                crate::formal::model_engine::ModelVerdict::Proved { stats } => {
                    ("proved", stats.states_explored, stats.transitions_explored, String::new())
                }
                crate::formal::model_engine::ModelVerdict::Bounded { stats, reason } => (
                    "bounded",
                    stats.states_explored,
                    stats.transitions_explored,
                    reason.clone(),
                ),
                crate::formal::model_engine::ModelVerdict::Violated {
                    property,
                    detail,
                    stats,
                    ..
                } => (
                    "violated",
                    stats.states_explored,
                    stats.transitions_explored,
                    format!("{}: {}", property, detail),
                ),
            };
            format!(
                "{{\"name\":{},\"status\":{},\"states\":{},\"transitions\":{},\"detail\":{}}}",
                json_escape(&m.model_name),
                json_escape(status),
                states,
                transitions,
                json_escape(&detail)
            )
        })
        .collect();

    let props_json: Vec<String> = report
        .properties
        .iter()
        .map(|p| match &p.verdict {
            crate::formal::property::PropertyVerdict::Passed { trials, seed } => format!(
                "{{\"name\":{},\"status\":\"passed\",\"trials\":{},\"seed\":{}}}",
                json_escape(&p.property_name),
                trials,
                seed
            ),
            crate::formal::property::PropertyVerdict::Failed {
                trial,
                seed,
                shrink_steps,
                replay_token,
                detail,
                ..
            } => format!(
                "{{\"name\":{},\"status\":\"failed\",\"trial\":{},\"seed\":{},\"shrinkSteps\":{},\"replayToken\":{},\"detail\":{}}}",
                json_escape(&p.property_name),
                trial,
                seed,
                shrink_steps,
                json_escape(replay_token),
                json_escape(detail)
            ),
        })
        .collect();

    let ok = !report.has_failures()
        && simulations
            .unwrap_or_default()
            .iter()
            .all(|result| result.finding.is_none());
    let simulations_json = simulations.map_or(String::new(), |results| {
        let results = JsonValue::Array(results.iter().map(SimulationResult::to_json).collect());
        format!(",\"simulations\":{}", results.to_json_string())
    });

    format!(
        "{{\"project\":{},\"solver\":{},\"ok\":{},\"contracts\":{{\"proved\":{},\"disproved\":{},\"unknown\":{},\"obligations\":[{}]}},\"models\":[{}],\"properties\":[{}]{}}}",
        json_escape(project_name),
        json_escape(options.solver.as_str()),
        ok,
        report.contracts.proved_count(),
        report.contracts.disproved_count(),
        report.contracts.unknown_count(),
        obligations_json.join(","),
        models_json.join(","),
        props_json.join(","),
        simulations_json
    )
}

fn cmd_check(args: &[String]) -> Result<(), String> {
    let mut path: Option<PathBuf> = None;
    let mut targets = Target::all().to_vec();
    let mut clarity_only = false;
    let mut run_formal = false;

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
            "--verify" => {
                run_formal = true;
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
        Ok((sources, program)) => {
            if run_formal {
                let report = crate::formal::verify_program(
                    &program,
                    &crate::formal::FormalVerifyOptions::default(),
                );
                if report.has_failures() {
                    let diags = report.to_diagnostics();
                    return Err(render_diagnostics(&diags, &sources));
                }
            }
            let names: Vec<&str> = targets.iter().map(|t| t.as_str()).collect();
            let scope = if clarity_only {
                "Clarity type and target checks"
            } else {
                "Clarity and host type checks"
            };
            println!(
                "OK: '{}' ({} module(s)) passed {} for [{}]{}",
                program.config.name,
                program.modules.len(),
                scope,
                names.join(", "),
                if run_formal { " + formal verification" } else { "" }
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

fn cmd_compile(args: &[String]) -> Result<(), String> {
    let mut path: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut emit_ir = false;
    let mut emit_wasm: Option<PathBuf> = None;
    let mut emit_arm64_elf: Option<PathBuf> = None;
    let mut emit_macos_arm64: Option<PathBuf> = None;
    let mut emit_windows_exe: Option<PathBuf> = None;
    let mut cert_path: Option<PathBuf> = None;
    let mut verify_opt_verbose = false;
    let mut no_opt = false;
    let mut skip_verify = false;
    let mut solver = crate::formal::smt::SolverMode::Builtin;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-o" | "--out" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for -o/--out".to_string())?;
                out_path = Some(PathBuf::from(val));
            }
            "--emit-ir" => emit_ir = true,
            "--emit-wasm" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --emit-wasm".to_string())?;
                emit_wasm = Some(PathBuf::from(val));
            }
            "--emit-arm64-elf" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --emit-arm64-elf".to_string())?;
                emit_arm64_elf = Some(PathBuf::from(val));
            }
            "--emit-macos-arm64" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --emit-macos-arm64".to_string())?;
                emit_macos_arm64 = Some(PathBuf::from(val));
            }
            "--emit-windows-exe" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --emit-windows-exe".to_string())?;
                emit_windows_exe = Some(PathBuf::from(val));
            }
            "--cert" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --cert".to_string())?;
                cert_path = Some(PathBuf::from(val));
            }
            "--verify-opt" => verify_opt_verbose = true,
            "--no-opt" => no_opt = true,
            "--skip-verify" => skip_verify = true,
            "--solver" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --solver".to_string())?;
                solver = crate::formal::smt::SolverMode::parse_name(val).ok_or_else(|| {
                    format!(
                        "Invalid --solver '{}'. Expected 'dvc4', 'builtin', 'auto', 'z3', or 'cvc5'.",
                        val
                    )
                })?;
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

    let started = std::time::Instant::now();
    let input = path.unwrap_or_else(|| PathBuf::from("."));
    let (sources, program) = crate::compile_path(&input, &[Target::Rust])
        .map_err(|(sources, diags)| render_diagnostics(&diags, &sources))?;

    let mut counts = ProofCounts::default();
    let mut verified_ir = None;
    if !skip_verify {
        let opts = crate::formal::FormalVerifyOptions {
            solver,
            ..Default::default()
        };
        let (report, optimized) = crate::formal::verify_program_with_ir(&program, &opts);
        if report.has_failures() {
            let diags = report.to_diagnostics();
            return Err(render_diagnostics(&diags, &sources));
        }
        verified_ir = optimized;
        counts.contracts_proved = report.contracts.proved_count();
        counts.models_proved = report
            .models
            .iter()
            .filter(|m| {
                matches!(
                    m.report.verdict,
                    crate::formal::model_engine::ModelVerdict::Proved { .. }
                )
            })
            .count();
        counts.budgets_proved = report.budgets_proved_count();
        counts.termination_proved = report.termination_proved_count();
    }

    let mut tv_outcomes = Vec::new();
    let (ir, opt_report) = if no_opt {
        (crate::ir::lower_program(&program)?, OptimizationReport::default())
    } else {
        // `--cert` asks for a standalone statement of what was proved, so it needs the count too.
        let validates_translation = verify_opt_verbose || cert_path.is_some();
        let before_ir = validates_translation
            .then(|| crate::ir::lower_program(&program))
            .transpose()?;
        let (ir, opt_report) = match verified_ir {
            Some(optimized) => (optimized.ir, optimized.report),
            None => {
                let mut ir = match &before_ir {
                    Some(before_ir) => before_ir.clone(),
                    None => crate::ir::lower_program(&program)?,
                };
                let opt_report = crate::ir::opt::optimize_program(&mut ir, solver);
                (ir, opt_report)
            }
        };
        if let Some(before_ir) = &before_ir {
            tv_outcomes = crate::ir::opt::validate_translation(before_ir, &ir, solver);
        }
        (ir, opt_report)
    };
    for outcome in &tv_outcomes {
        match &outcome.verdict {
            crate::ir::opt::TranslationValidationVerdict::ProvedEquivalent => {
                counts.translation_validated += 1;
            }
            crate::ir::opt::TranslationValidationVerdict::Mismatch(msg) => {
                return Err(format!(
                    "Translation validation FAILED for function '{}': {}",
                    outcome.function, msg
                ));
            }
            crate::ir::opt::TranslationValidationVerdict::Skipped(_) => {}
        }
    }
    counts.checks_eliminated = opt_report.eliminated_checks.len();
    counts.branches_pruned = opt_report.branches_pruned;

    if emit_ir {
        print!("{}", crate::ir::format_ir(&ir));
    }

    let embed_cert = !skip_verify || cert_path.is_some();
    let cert_ctx = if embed_cert {
        let source_blake3 = crate::formal::cas::hash_checked_program(&program);
        let (ir_blake3, fn_hashes) = crate::formal::cas::hash_ir_program(&ir);
        Some((source_blake3, ir_blake3, fn_hashes))
    } else {
        None
    };
    let certificate = |target: &str| {
        cert_ctx.as_ref().map(|(source_blake3, ir_blake3, fn_hashes)| {
            ProofCertificate::seal(
                program.config.name.clone(),
                source_blake3.clone(),
                ir_blake3.clone(),
                target.to_string(),
                counts,
                fn_hashes.clone(),
            )
        })
    };
    let mut elf_summary = None;
    let mut other_summaries: Vec<(&str, String, usize)> = Vec::new();
    // Root of the first certificate that this run writes.
    let mut merkle_root: Option<String> = None;

    // A run that asks only for other formats does not get an ELF file it never named.
    let has_other_output = emit_wasm.is_some()
        || emit_arm64_elf.is_some()
        || emit_macos_arm64.is_some()
        || emit_windows_exe.is_some();
    let elf_path = match out_path {
        Some(path) => Some(path),
        None if has_other_output => None,
        None => Some(PathBuf::from(&program.config.name)),
    };

    if elf_path.is_some() || cert_path.is_some() {
        let native_cert = certificate("x86_64-linux-elf64");
        let native_cert_bytes = native_cert.as_ref().map(ProofCertificate::encode_bytes);
        if let Some(cert) = native_cert {
            merkle_root = Some(cert.merkle_root);
        }
        if let (Some(cpath), Some(bytes)) = (&cert_path, &native_cert_bytes) {
            write_artifact(cpath, bytes, "proof certificate", false)?;
        }
        if let Some(ref target_bin) = elf_path {
            let compiled = crate::backend::x86_64::compile_x86_64(&ir)?;
            let elf_bytes =
                crate::backend::elf::emit_elf64(&compiled, native_cert_bytes.as_deref());
            write_artifact(target_bin, &elf_bytes, "binary", true)?;
            elf_summary = Some((target_bin.display().to_string(), elf_bytes.len()));
        }
    }

    if let Some(ref wpath) = emit_wasm {
        let cert = certificate("wasm32");
        let cert_bytes = cert.as_ref().map(ProofCertificate::encode_bytes);
        let wasm_bytes = crate::backend::wasm::compile_wasm(&ir, cert_bytes.as_deref())?;
        write_artifact(wpath, &wasm_bytes, "Wasm binary", false)?;
        other_summaries.push(("Wasm binary:", wpath.display().to_string(), wasm_bytes.len()));
        if let Some(cert) = cert {
            merkle_root.get_or_insert(cert.merkle_root);
        }
    }

    if let Some(ref apath) = emit_arm64_elf {
        let cert = certificate("aarch64-linux-elf64");
        let cert_bytes = cert.as_ref().map(ProofCertificate::encode_bytes);
        let compiled =
            crate::backend::aarch64::compile_aarch64(&ir, crate::backend::aarch64::Aarch64Os::Linux)?;
        let bytes =
            crate::backend::aarch64::emit_elf64_aarch64(&compiled, cert_bytes.as_deref());
        write_artifact(apath, &bytes, "ARM64 ELF", true)?;
        other_summaries.push(("Linux ARM64 ELF64:", apath.display().to_string(), bytes.len()));
        if let Some(cert) = cert {
            merkle_root.get_or_insert(cert.merkle_root);
        }
    }

    if let Some(ref mpath) = emit_macos_arm64 {
        let cert = certificate("arm64-macos-macho");
        let cert_bytes = cert.as_ref().map(ProofCertificate::encode_bytes);
        let compiled =
            crate::backend::aarch64::compile_aarch64(&ir, crate::backend::aarch64::Aarch64Os::MacOs)?;
        let bytes =
            crate::backend::aarch64::emit_macho_arm64(&compiled, cert_bytes.as_deref());
        write_artifact(mpath, &bytes, "macOS Mach-O", true)?;
        other_summaries.push(("macOS ARM64 Mach-O:", mpath.display().to_string(), bytes.len()));
        if let Some(cert) = cert {
            merkle_root.get_or_insert(cert.merkle_root);
        }
    }

    if let Some(ref epath) = emit_windows_exe {
        let cert = certificate("x86_64-windows-pe64");
        let cert_bytes = cert.as_ref().map(ProofCertificate::encode_bytes);
        let bytes = crate::backend::pe::emit_pe64(&ir, cert_bytes.as_deref())?;
        write_artifact(epath, &bytes, "Windows PE32+", false)?;
        other_summaries.push(("Windows x86_64 PE32+:", epath.display().to_string(), bytes.len()));
        if let Some(cert) = cert {
            merkle_root.get_or_insert(cert.merkle_root);
        }
    }

    let elapsed_ms = started.elapsed().as_secs_f64() * 1000.0;
    match elf_summary {
        Some((path, len)) => println!(
            "Compiled '{}' -> {} ({} bytes, x86_64 ELF64, {:.1} ms)",
            program.config.name, path, len, elapsed_ms
        ),
        None => println!("Compiled '{}' ({:.1} ms)", program.config.name, elapsed_ms),
    }
    for (label, path, len) in &other_summaries {
        println!("  {label:<23} {path} ({len} bytes)");
    }
    println!(
        "  Verification:           {} contract(s) proved, {} model(s) proved, {} budget(s) proved, {} termination proof(s)",
        counts.contracts_proved, counts.models_proved, counts.budgets_proved, counts.termination_proved
    );
    println!(
        "  Proof-Carrying Opt:     {} check(s) eliminated, {} branch(es) pruned, {} function(s) translation-validated",
        counts.checks_eliminated, counts.branches_pruned, counts.translation_validated
    );
    if let Some(root) = &merkle_root {
        println!("  Proof Merkle Root:      {root}");
    }
    if verify_opt_verbose && !tv_outcomes.is_empty() {
        println!("  Translation Validation:");
        for outcome in &tv_outcomes {
            match &outcome.verdict {
                crate::ir::opt::TranslationValidationVerdict::ProvedEquivalent => {
                    println!("    [PROVED]  {}", outcome.function);
                }
                crate::ir::opt::TranslationValidationVerdict::Skipped(reason) => {
                    println!("    [SKIPPED] {} ({})", outcome.function, reason);
                }
                crate::ir::opt::TranslationValidationVerdict::Mismatch(msg) => {
                    println!("    [FAILED]  {} ({})", outcome.function, msg);
                }
            }
        }
    }
    Ok(())
}

/// Writes a compiler output and creates its directory. `description` names it in an error.
fn write_artifact(
    path: &Path,
    bytes: &[u8],
    description: &str,
    is_executable: bool,
) -> Result<(), String> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)
            .map_err(|e| format!("Failed to create directory for '{}': {}", path.display(), e))?;
    }
    fs::write(path, bytes)
        .map_err(|e| format!("Failed to write {} '{}': {}", description, path.display(), e))?;
    #[cfg(unix)]
    if is_executable {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).map_err(|e| {
            format!(
                "Failed to set executable permissions on '{}': {}",
                path.display(),
                e
            )
        })?;
    }
    #[cfg(not(unix))]
    let _ = is_executable;
    Ok(())
}

fn cmd_inspect(args: &[String]) -> Result<(), String> {
    let mut path: Option<PathBuf> = None;
    let mut source: Option<PathBuf> = None;
    let mut json_output = false;
    let mut rest = args.iter();
    while let Some(arg) = rest.next() {
        match arg.as_str() {
            "--json" => json_output = true,
            "--verify-source" => {
                let value = rest
                    .next()
                    .ok_or_else(|| "Missing value for --verify-source".to_string())?;
                source = Some(PathBuf::from(value));
            }
            option if option.starts_with('-') => {
                return Err(format!("Unknown option '{option}'"));
            }
            text if path.is_some() => return Err(format!("Unexpected argument '{text}'")),
            text => path = Some(PathBuf::from(text)),
        }
    }
    let bin_path = path.ok_or_else(|| {
        "Missing binary path for 'clarity inspect'. Usage: clarity inspect <binary> [--json] [--verify-source <path.clarity>]".to_string()
    })?;
    let bytes = fs::read(&bin_path)
        .map_err(|e| format!("Failed to read '{}': {}", bin_path.display(), e))?;

    let cert_bytes = if bytes.starts_with(b"\x7fELF") {
        crate::backend::elf::read_embedded_proof_certificate(&bytes).ok_or_else(|| {
            format!(
                "No embedded Clarity proof certificate found in ELF binary '{}'",
                bin_path.display()
            )
        })?
    } else if bytes.starts_with(&[0xCF, 0xFA, 0xED, 0xFE]) {
        crate::backend::aarch64::read_macho_proof_certificate(&bytes).ok_or_else(|| {
            format!(
                "No embedded Clarity proof certificate found in Mach-O binary '{}'",
                bin_path.display()
            )
        })?
    } else if bytes.starts_with(b"MZ") {
        crate::backend::pe::read_pe_proof_certificate(&bytes).ok_or_else(|| {
            format!(
                "No embedded Clarity proof certificate found in PE32+ executable '{}'",
                bin_path.display()
            )
        })?
    } else if bytes.starts_with(b"\0asm") {
        crate::backend::wasm::read_wasm_proof_certificate(&bytes).ok_or_else(|| {
            format!(
                "No embedded Clarity proof certificate found in Wasm module '{}'",
                bin_path.display()
            )
        })?
    } else if bytes.starts_with(b"CLRPCERT\x01") {
        bytes
    } else {
        return Err(format!(
            "Unrecognized binary format for '{}' (expected ELF64, Mach-O, PE32+, WebAssembly, or Clarity proof certificate)",
            bin_path.display()
        ));
    };

    let cert = crate::formal::cas::ProofCertificate::decode_bytes(&cert_bytes)?;
    let integrity_ok = cert.verify_integrity();
    let computed_source = source
        .as_deref()
        .map(|source| {
            // 'clarity compile' hashes the program that it checked for the Rust target.
            let (_, program) = crate::compile_path(source, &[Target::Rust])
                .map_err(|(sources, diags)| render_diagnostics(&diags, &sources))?;
            Ok::<String, String>(crate::formal::cas::hash_checked_program(&program))
        })
        .transpose()?;
    let source_match = computed_source
        .as_ref()
        .map(|computed| *computed == cert.source_blake3);

    if json_output {
        let JsonValue::Object(mut attestation) = parse_json(&cert.format_json())? else {
            unreachable!("a certificate renders as a JSON object");
        };
        if let (Some(computed), Some(matches)) = (&computed_source, source_match) {
            attestation.push(("source_match".to_string(), JsonValue::Bool(matches)));
            attestation.push((
                "computed_source_blake3".to_string(),
                JsonValue::str(computed),
            ));
        }
        println!("{}", JsonValue::Object(attestation).to_json_string());
    } else {
        print!("{}", cert.format_summary());
        if let (Some(source), Some(true)) = (&source, source_match) {
            println!(
                "  Source match:           VERIFIED ('{}' has the certified source hash)",
                source.display()
            );
        }
    }

    let mut problems = Vec::new();
    if !integrity_ok {
        problems.push(format!(
            "Proof certificate integrity check FAILED for '{}' (BLAKE3 Merkle root mismatch)",
            bin_path.display()
        ));
    }
    if let (Some(source), Some(computed), Some(false)) = (&source, &computed_source, source_match) {
        problems.push(format!(
            "Source attestation FAILED: '{}' is not the source that '{}' certifies\n  certified source BLAKE3: {}\n  computed source BLAKE3:  {}",
            source.display(),
            bin_path.display(),
            cert.source_blake3,
            computed
        ));
    }
    if problems.is_empty() {
        Ok(())
    } else {
        Err(problems.join("\n"))
    }
}

fn cmd_run(args: &[String]) -> Result<u8, String> {
    enum RunTarget {
        Clarity,
        Transpile(Target),
        Native,
        Wasm,
    }

    let mut path: Option<PathBuf> = None;
    let mut target: RunTarget = RunTarget::Clarity;
    let mut out_dir: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--target" | "-t" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --target".to_string())?;
                target = match val.trim().to_ascii_lowercase().as_str() {
                    "clarity" | "vm" | "interpret" => RunTarget::Clarity,
                    "native" | "elf" | "x86_64" => RunTarget::Native,
                    "wasm" | "wasm32" => RunTarget::Wasm,
                    _ => {
                        let t = Target::parse_name(val).ok_or_else(|| {
                            format!(
                                "Invalid target '{}'. 'clarity run' expects one of: clarity, native, wasm, ts, go, rust.",
                                val
                            )
                        })?;
                        RunTarget::Transpile(t)
                    }
                };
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

    let input = path.unwrap_or_else(|| PathBuf::from("."));

    match target {
        RunTarget::Clarity => {
            let (_, program) = crate::compile_path(&input, &[Target::Rust])
                .map_err(|(sources, diags)| render_diagnostics(&diags, &sources))?;
            let (_, code) = crate::runtime::run_program_main_with_exit(&program, false)?;
            Ok((code & 0xff) as u8)
        }
        RunTarget::Native => {
            let (_, program) = crate::compile_path(&input, &[Target::Rust])
                .map_err(|(sources, diags)| render_diagnostics(&diags, &sources))?;
            let mut ir = crate::ir::lower_program(&program)?;
            let _ = crate::ir::opt::optimize_program(&mut ir, crate::formal::smt::SolverMode::Builtin);
            let entry_returns_int = ir
                .entry
                .is_some_and(|id| ir.func(id).return_type == crate::ir::IrType::Int);
            let compiled = crate::backend::x86_64::compile_x86_64(&ir)?;
            let elf_bytes = crate::backend::elf::emit_elf64(&compiled, None);
            let run_dir = out_dir.unwrap_or_else(|| {
                env::temp_dir()
                    .join("clarity-run-native")
                    .join(&program.config.name)
            });
            fs::create_dir_all(&run_dir)
                .map_err(|e| format!("Failed to create native run dir: {}", e))?;
            let bin_path = run_dir.join(format!("{}-{}", program.config.name, std::process::id()));
            fs::write(&bin_path, &elf_bytes)
                .map_err(|e| format!("Failed to write native binary: {}", e))?;
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                fs::set_permissions(&bin_path, fs::Permissions::from_mode(0o755))
                    .map_err(|e| format!("Failed to chmod native binary: {}", e))?;
            }
            let status = Command::new(&bin_path)
                .status()
                .map_err(|e| format!("Failed to execute native binary '{}': {}", bin_path.display(), e))?;
            let _ = fs::remove_file(&bin_path);
            if entry_returns_int && let Some(code) = status.code() {
                return Ok((code & 0xff) as u8);
            }
            if !status.success() {
                return Err(format!("Native binary exited with status {}", status));
            }
            Ok(0)
        }
        RunTarget::Wasm => {
            let (_, program) = crate::compile_path(&input, &[Target::Rust])
                .map_err(|(sources, diags)| render_diagnostics(&diags, &sources))?;
            let mut ir = crate::ir::lower_program(&program)?;
            let _ = crate::ir::opt::optimize_program(&mut ir, crate::formal::smt::SolverMode::Builtin);
            let entry_returns_int = ir
                .entry
                .is_some_and(|id| ir.func(id).return_type == crate::ir::IrType::Int);
            let wasm_bytes = crate::backend::wasm::compile_wasm(&ir, None)?;
            let js = r#"
const fs = require('node:fs');
const bytes = fs.readFileSync(0);
const mod = new WebAssembly.Module(bytes);
let instance;
WebAssembly.instantiate(mod, {env: {
    print_str(ptr, len) {
        process.stdout.write(new Uint8Array(instance.exports.memory.buffer, ptr, len));
        process.stdout.write('\n');
    },
    write_file(pp, pl, dp, dl) {
        const mem = new Uint8Array(instance.exports.memory.buffer);
        const path = Buffer.from(mem.subarray(pp, pp + pl)).toString('utf8');
        fs.writeFileSync(path, Buffer.from(mem.subarray(dp, dp + dl)));
    },
    read_file(pp, pl, bp, cap) {
        const mem = new Uint8Array(instance.exports.memory.buffer);
        const path = Buffer.from(mem.subarray(pp, pp + pl)).toString('utf8');
        try {
            const data = fs.readFileSync(path);
            const n = Math.min(data.length, cap);
            mem.set(data.subarray(0, n), bp);
            return n;
        } catch {
            return 0;
        }
    },
    clock_ms() {
        return BigInt(Date.now());
    },
    serve_http_once() {
        return -1n;
    }
}}).then(v => {
    instance = v;
    const ret = instance.exports.main();
    if (typeof ret === 'bigint') {
        process.exit(Number(ret & 0xffn));
    }
}).catch(err => {
    console.error(err);
    process.exit(1);
});
"#;
            let mut child = Command::new("node")
                .args(["-e", js])
                .stdin(std::process::Stdio::piped())
                .spawn()
                .map_err(|e| format!("Failed to launch 'node' for Wasm execution: {}", e))?;
            if let Some(mut stdin) = child.stdin.take() {
                stdin
                    .write_all(&wasm_bytes)
                    .map_err(|e| format!("Failed to pipe Wasm module to node: {}", e))?;
            }
            let status = child
                .wait()
                .map_err(|e| format!("Failed while waiting for Wasm execution: {}", e))?;
            if entry_returns_int && let Some(code) = status.code() {
                return Ok((code & 0xff) as u8);
            }
            if !status.success() {
                return Err(format!("Wasm execution failed with status {}", status));
            }
            Ok(0)
        }
        RunTarget::Transpile(t) => {
            let (_, program) = crate::compile_path(&input, &[t])
                .map_err(|(sources, diags)| render_diagnostics(&diags, &sources))?;
            let base_out = out_dir.unwrap_or_else(|| {
                env::temp_dir()
                    .join("clarity-run")
                    .join(&program.config.name)
            });
            let target_dir = base_out.join(t.as_str());
            let generated = codegen::generate_for_target(&program, t);
            generated
                .write_to_dir(&target_dir)
                .map_err(|e| format!("Failed to write {} output: {}", t.as_str(), e))?;
            execute_target_project(&target_dir, t).map(|()| 0)
        }
    }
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

fn cmd_transpile(args: &[String]) -> Result<(), String> {
    let mut path: Option<PathBuf> = None;
    let mut package_spec: Option<String> = None;
    let mut from_dir: Option<PathBuf> = None;
    let mut target = Target::TypeScript;
    let mut in_place = false;
    let mut no_main = false;
    let mut json_output = false;
    let mut allow_wasm_flag = false;
    let mut allow_native_flag = false;
    let mut runtime_only: Option<Target> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--target" | "-t" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --target".to_string())?;
                target = Target::parse_name(val).ok_or_else(|| {
                    format!(
                        "Invalid target '{}'. Expected 'ts', 'typescript', 'go', or 'rust'.",
                        val
                    )
                })?;
            }
            "--package" | "-p" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --package".to_string())?;
                package_spec = Some(val.clone());
            }
            "--from-dir" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --from-dir".to_string())?;
                from_dir = Some(PathBuf::from(val));
            }
            "--allow-wasm" | "--wasm" => allow_wasm_flag = true,
            "--allow-native" | "--native" => allow_native_flag = true,
            "--in-place" => in_place = true,
            "--no-main" => no_main = true,
            "--json" => json_output = true,
            "--runtime-ts" => runtime_only = Some(Target::TypeScript),
            "--runtime-go" => runtime_only = Some(Target::Go),
            "--runtime-rs" | "--runtime-rust" => runtime_only = Some(Target::Rust),
            arg if arg.starts_with('-') => {
                return Err(format!("Unknown option '{}'", arg));
            }
            arg => {
                path = Some(PathBuf::from(arg));
            }
        }
        i += 1;
    }

    if let Some(rt_target) = runtime_only {
        match rt_target {
            Target::TypeScript => print!("{}", codegen::typescript::runtime_ts_source()),
            Target::Go => print!("{}", codegen::go::runtime_go_source()),
            Target::Rust => print!("{}", codegen::rust::runtime_rs_source()),
        }
        return Ok(());
    }

    let search_dir = match from_dir {
        Some(d) => d,
        None => env::current_dir().unwrap_or_else(|_| PathBuf::from(".")),
    };

    let (input, src_target_hint, pkg_label) = if let Some(spec) = &package_spec {
        let (src_target, pkg_name) = if let Some((prefix, rest)) = spec.split_once(':')
            && let Some(parsed) = Target::parse_name(prefix)
        {
            (Some(parsed), rest.to_string())
        } else {
            (None, spec.clone())
        };
        let resolved =
            crate::project::resolve_source_package(src_target, &pkg_name, &search_dir, &search_dir)?;
        let effective_src = src_target
            .or_else(|| crate::ast::infer_target_from_file_ext(&resolved.to_string_lossy()));
        (resolved, effective_src, pkg_name)
    } else {
        let p = path.ok_or_else(|| {
            "Missing file path or --package for 'clarity transpile'. Usage: clarity transpile <file | --package lang:pkg> [--target ts|go|rust] [--allow-wasm] [--in-place] [--no-main] [--json]"
                .to_string()
        })?;
        let effective_src = crate::ast::infer_target_from_file_ext(&p.to_string_lossy());
        let label = p.to_string_lossy().into_owned();
        (p, effective_src, label)
    };

    let wasm_opted_in = allow_wasm_flag
        || crate::project::is_package_wasm_opted_in_from_dir(
            &search_dir,
            src_target_hint,
            &pkg_label,
        );
    let native_opted_in = allow_native_flag
        || crate::project::is_package_native_opted_in_from_dir(
            &search_dir,
            src_target_hint,
            &pkg_label,
        );

    // Tier 1 (native source-to-source transpiling) ALWAYS runs first!
    let program = match crate::compile_path(&input, &[target]) {
        Ok((_, prog)) => prog,
        Err((sources, diags)) => {
            if let Some(src_target) = src_target_hint {
                let mut fallback_errs: Vec<String> = Vec::new();
                if wasm_opted_in {
                    match crate::wasm_bridge::compile_wasm_package(
                        src_target,
                        &pkg_label,
                        &input,
                        &search_dir,
                        &search_dir,
                    ) {
                        Ok(artifact) => {
                            return emit_single_wasm_transpile_output(
                                &artifact,
                                target,
                                in_place,
                                json_output,
                            );
                        }
                        Err(wasm_err) => {
                            fallback_errs.push(format!("WebAssembly fallback: {}", wasm_err));
                        }
                    }
                }
                if native_opted_in {
                    match crate::native_bridge::compile_native_bridge_package(
                        src_target,
                        &pkg_label,
                        &input,
                        &search_dir,
                        &search_dir,
                    ) {
                        Ok(artifact) => {
                            return emit_single_native_bridge_transpile_output(
                                &artifact,
                                target,
                                in_place,
                                json_output,
                            );
                        }
                        Err(native_err) => {
                            fallback_errs.push(format!("Native bridge fallback: {}", native_err));
                        }
                    }
                }
                if !fallback_errs.is_empty() {
                    return Err(format!(
                        "Native transpiling failed and opted-in fallback also failed for '{}':\n{}",
                        pkg_label,
                        fallback_errs.join("\n")
                    ));
                }
            }
            let mut rendered = render_diagnostics(&diags, &sources);
            if let Some(src_target) = src_target_hint
                && !rendered.contains("Opt in per package:")
            {
                rendered.push_str(&format!(
                    "\nhint: {} (Or pass --allow-wasm / --allow-native, '?wasm' / '?native' in Node, or add_wasm_package / add_native_package in clarity-build.)\n",
                    crate::project::wasm_opt_in_hint(src_target, &pkg_label)
                ));
            }
            return Err(rendered);
        }
    };

    let used_wasm = program.has_wasm_modules();
    let used_native_bridge = program.has_native_bridges();
    let mode_str = if used_native_bridge {
        "\"native-bridge\""
    } else if used_wasm {
        "\"wasm\""
    } else {
        "\"native\""
    };

    if target == Target::TypeScript && (in_place || json_output) {
        let emitted = codegen::typescript::generate_in_place_modules(&program, !no_main);
        if json_output {
            let entry_path = program.modules[program.entry_module_index]
                .source_path
                .to_string_lossy()
                .into_owned();
            let mut out = String::new();
            out.push_str("{\"mode\":");
            out.push_str(mode_str);
            out.push_str(",\"needs_wasm_runtime\":");
            out.push_str(if used_wasm { "true" } else { "false" });
            out.push_str(",\"needs_native_bridge_runtime\":");
            out.push_str(if used_native_bridge { "true" } else { "false" });
            out.push_str(",\"runtime\":");
            out.push_str(&json_escape_string(codegen::typescript::runtime_ts_source()));
            out.push_str(",\"entry\":");
            out.push_str(&json_escape_string(&entry_path));
            out.push_str(",\"modules\":{");
            for (idx, (mod_path, code)) in emitted.iter().enumerate() {
                if idx > 0 {
                    out.push(',');
                }
                out.push_str(&json_escape_string(&mod_path.to_string_lossy()));
                out.push(':');
                out.push_str(&json_escape_string(code));
            }
            out.push_str("}}\n");
            print!("{}", out);
        } else {
            let (_, entry_code) = &emitted[program.entry_module_index];
            print!("{}", entry_code);
        }
        return Ok(());
    }

    if target == Target::Rust && (in_place || json_output) {
        let (emitted, native_mods) = codegen::rust::generate_in_place_modules(&program, no_main);
        if json_output {
            let entry_mod = &emitted[program.entry_module_index];
            let mut out = String::new();
            out.push_str("{\"mode\":");
            out.push_str(mode_str);
            out.push_str(",\"needs_wasm_runtime\":");
            out.push_str(if used_wasm { "true" } else { "false" });
            if used_wasm {
                out.push_str(",\"wasm_runtime\":");
                out.push_str(&json_escape_string(crate::wasm_bridge::runtime_rs_wasm_source()));
            }
            out.push_str(",\"needs_native_bridge_runtime\":");
            out.push_str(if used_native_bridge { "true" } else { "false" });
            if used_native_bridge {
                out.push_str(",\"native_bridge_runtime\":");
                out.push_str(&json_escape_string(
                    crate::native_bridge::runtime_rs_native_bridge_source(),
                ));
            }
            out.push_str(",\"runtime\":");
            out.push_str(&json_escape_string(codegen::rust::runtime_rs_source()));
            out.push_str(",\"entry\":");
            out.push_str(&json_escape_string(&entry_mod.mod_ident));
            out.push_str(",\"entry_path\":");
            out.push_str(&json_escape_string(&entry_mod.source_path.to_string_lossy()));
            out.push_str(",\"modules\":[");
            for (idx, m) in emitted.iter().enumerate() {
                if idx > 0 {
                    out.push(',');
                }
                out.push_str("{\"mod_ident\":");
                out.push_str(&json_escape_string(&m.mod_ident));
                out.push_str(",\"source_path\":");
                out.push_str(&json_escape_string(&m.source_path.to_string_lossy()));
                out.push_str(",\"content\":");
                out.push_str(&json_escape_string(&m.content));
                out.push('}');
            }
            out.push_str("],\"native_mods\":[");
            for (idx, (mod_ident, src_path)) in native_mods.iter().enumerate() {
                if idx > 0 {
                    out.push(',');
                }
                out.push_str("{\"mod_ident\":");
                out.push_str(&json_escape_string(mod_ident));
                out.push_str(",\"source_path\":");
                out.push_str(&json_escape_string(&src_path.to_string_lossy()));
                out.push('}');
            }
            out.push_str("]}\n");
            print!("{}", out);
        } else {
            print!("{}", emitted[program.entry_module_index].content);
        }
        return Ok(());
    }

    if target == Target::Go && (in_place || json_output) {
        let layout = codegen::go::GoInPlaceLayout {
            runtime_import_path: "clarity.local/clarityrt".to_string(),
            module_targets: std::collections::BTreeMap::new(),
            native_pkg_remap: std::collections::BTreeMap::new(),
            skip_main: no_main,
        };
        let emitted = codegen::go::generate_in_place_modules(&program, &layout);
        if json_output {
            let entry_mod = &emitted[program.entry_module_index];
            let mut out = String::new();
            out.push_str("{\"mode\":");
            out.push_str(mode_str);
            out.push_str(",\"needs_wasm_runtime\":");
            out.push_str(if used_wasm { "true" } else { "false" });
            if used_wasm {
                out.push_str(",\"wasm_runtime\":");
                out.push_str(&json_escape_string(crate::wasm_bridge::runtime_go_wasm_source()));
            }
            out.push_str(",\"needs_native_bridge_runtime\":");
            out.push_str(if used_native_bridge { "true" } else { "false" });
            if used_native_bridge {
                out.push_str(",\"native_bridge_runtime\":");
                out.push_str(&json_escape_string(
                    crate::native_bridge::runtime_go_native_bridge_source(),
                ));
            }
            out.push_str(",\"runtime\":");
            out.push_str(&json_escape_string(codegen::go::runtime_go_source()));
            out.push_str(",\"entry\":");
            out.push_str(&json_escape_string(&entry_mod.pkg_name));
            out.push_str(",\"entry_path\":");
            out.push_str(&json_escape_string(&entry_mod.source_path.to_string_lossy()));
            out.push_str(",\"modules\":[");
            for (idx, m) in emitted.iter().enumerate() {
                if idx > 0 {
                    out.push(',');
                }
                out.push_str("{\"pkg_name\":");
                out.push_str(&json_escape_string(&m.pkg_name));
                out.push_str(",\"import_path\":");
                out.push_str(&json_escape_string(&m.import_path));
                out.push_str(",\"source_path\":");
                out.push_str(&json_escape_string(&m.source_path.to_string_lossy()));
                out.push_str(",\"is_transpiled_source\":");
                out.push_str(if m.is_transpiled_source { "true" } else { "false" });
                out.push_str(",\"content\":");
                out.push_str(&json_escape_string(&m.content));
                out.push('}');
            }
            out.push_str("]}\n");
            print!("{}", out);
        } else {
            print!("{}", emitted[program.entry_module_index].content);
        }
        return Ok(());
    }

    let generated = codegen::generate_for_target(&program, target);
    let entry_mod = &program.modules[program.entry_module_index];
    let entry_rel = match target {
        Target::TypeScript => {
            if program.has_main() {
                PathBuf::from("src/main.ts")
            } else {
                PathBuf::from(format!("src/{}.ts", entry_mod.name))
            }
        }
        Target::Go => {
            if program.has_main() {
                PathBuf::from("main.go")
            } else {
                PathBuf::from(format!("{}.go", entry_mod.name))
            }
        }
        Target::Rust => {
            if program.has_main() {
                PathBuf::from("src/main.rs")
            } else {
                PathBuf::from("src/lib.rs")
            }
        }
    };
    let entry_file = generated
        .find_file(&entry_rel)
        .or_else(|| generated.files.last())
        .ok_or_else(|| "No generated source file produced".to_string())?;
    print!("{}", entry_file.content);
    Ok(())
}

fn emit_single_wasm_transpile_output(
    artifact: &crate::wasm_bridge::WasmModuleArtifact,
    target: Target,
    in_place: bool,
    json_output: bool,
) -> Result<(), String> {
    match target {
        Target::TypeScript => {
            let code = crate::wasm_bridge::emit_ts_wasm_module(artifact, in_place || json_output);
            if json_output {
                let entry_path = artifact.source_path.to_string_lossy().into_owned();
                let mut out = String::new();
                out.push_str("{\"mode\":\"wasm\",\"needs_wasm_runtime\":true,\"wasm_path\":");
                out.push_str(&json_escape_string(&artifact.wasm_path.to_string_lossy()));
                out.push_str(",\"runtime\":");
                out.push_str(&json_escape_string(codegen::typescript::runtime_ts_source()));
                out.push_str(",\"entry\":");
                out.push_str(&json_escape_string(&entry_path));
                out.push_str(",\"modules\":{");
                out.push_str(&json_escape_string(&entry_path));
                out.push(':');
                out.push_str(&json_escape_string(&code));
                out.push_str("}}\n");
                print!("{}", out);
            } else {
                print!("{}", code);
            }
        }
        Target::Rust => {
            let code = crate::wasm_bridge::emit_rs_wasm_module(artifact);
            if json_output {
                let mut out = String::new();
                out.push_str("{\"mode\":\"wasm\",\"needs_wasm_runtime\":true,\"wasm_path\":");
                out.push_str(&json_escape_string(&artifact.wasm_path.to_string_lossy()));
                out.push_str(",\"wasm_runtime\":");
                out.push_str(&json_escape_string(crate::wasm_bridge::runtime_rs_wasm_source()));
                out.push_str(",\"runtime\":");
                out.push_str(&json_escape_string(codegen::rust::runtime_rs_source()));
                out.push_str(",\"entry\":");
                out.push_str(&json_escape_string(&artifact.module_name));
                out.push_str(",\"entry_path\":");
                out.push_str(&json_escape_string(&artifact.source_path.to_string_lossy()));
                out.push_str(",\"modules\":[{\"mod_ident\":");
                out.push_str(&json_escape_string(&artifact.module_name));
                out.push_str(",\"source_path\":");
                out.push_str(&json_escape_string(&artifact.source_path.to_string_lossy()));
                out.push_str(",\"content\":");
                out.push_str(&json_escape_string(&code));
                out.push_str("}],\"native_mods\":[]}\n");
                print!("{}", out);
            } else {
                print!("{}", code);
            }
        }
        Target::Go => {
            let rt_import = "clarity.local/clarityrt";
            let code = crate::wasm_bridge::emit_go_wasm_module(artifact, &artifact.module_name, rt_import);
            if json_output {
                let mut out = String::new();
                out.push_str("{\"mode\":\"wasm\",\"needs_wasm_runtime\":true,\"wasm_path\":");
                out.push_str(&json_escape_string(&artifact.wasm_path.to_string_lossy()));
                out.push_str(",\"wasm_runtime\":");
                out.push_str(&json_escape_string(crate::wasm_bridge::runtime_go_wasm_source()));
                out.push_str(",\"runtime\":");
                out.push_str(&json_escape_string(codegen::go::runtime_go_source()));
                out.push_str(",\"entry\":");
                out.push_str(&json_escape_string(&artifact.module_name));
                out.push_str(",\"entry_path\":");
                out.push_str(&json_escape_string(&artifact.source_path.to_string_lossy()));
                out.push_str(",\"modules\":[{\"pkg_name\":");
                out.push_str(&json_escape_string(&artifact.module_name));
                out.push_str(",\"import_path\":");
                out.push_str(&json_escape_string(&format!("{}/{}", rt_import, artifact.module_name)));
                out.push_str(",\"source_path\":");
                out.push_str(&json_escape_string(&artifact.source_path.to_string_lossy()));
                out.push_str(",\"is_transpiled_source\":true,\"content\":");
                out.push_str(&json_escape_string(&code));
                out.push_str("}]}\n");
                print!("{}", out);
            } else {
                print!("{}", code);
            }
        }
    }
    Ok(())
}

fn emit_single_native_bridge_transpile_output(
    artifact: &crate::native_bridge::NativeBridgeArtifact,
    target: Target,
    in_place: bool,
    json_output: bool,
) -> Result<(), String> {
    match target {
        Target::TypeScript => {
            let code =
                crate::native_bridge::emit_ts_native_bridge_module(artifact, in_place || json_output);
            if json_output {
                let entry_path = artifact.source_path.to_string_lossy().into_owned();
                let mut out = String::new();
                out.push_str("{\"mode\":\"native-bridge\",\"needs_native_bridge_runtime\":true,\"runtime\":");
                out.push_str(&json_escape_string(codegen::typescript::runtime_ts_source()));
                out.push_str(",\"entry\":");
                out.push_str(&json_escape_string(&entry_path));
                out.push_str(",\"modules\":{");
                out.push_str(&json_escape_string(&entry_path));
                out.push(':');
                out.push_str(&json_escape_string(&code));
                out.push_str("}}\n");
                print!("{}", out);
            } else {
                print!("{}", code);
            }
        }
        Target::Rust => {
            let code = crate::native_bridge::emit_rs_native_bridge_module(artifact);
            if json_output {
                let mut out = String::new();
                out.push_str(
                    "{\"mode\":\"native-bridge\",\"needs_native_bridge_runtime\":true,\"native_bridge_runtime\":",
                );
                out.push_str(&json_escape_string(
                    crate::native_bridge::runtime_rs_native_bridge_source(),
                ));
                out.push_str(",\"runtime\":");
                out.push_str(&json_escape_string(codegen::rust::runtime_rs_source()));
                out.push_str(",\"entry\":");
                out.push_str(&json_escape_string(&artifact.module_name));
                out.push_str(",\"entry_path\":");
                out.push_str(&json_escape_string(&artifact.source_path.to_string_lossy()));
                out.push_str(",\"modules\":[{\"mod_ident\":");
                out.push_str(&json_escape_string(&artifact.module_name));
                out.push_str(",\"source_path\":");
                out.push_str(&json_escape_string(&artifact.source_path.to_string_lossy()));
                out.push_str(",\"content\":");
                out.push_str(&json_escape_string(&code));
                out.push_str("}],\"native_mods\":[]}\n");
                print!("{}", out);
            } else {
                print!("{}", code);
            }
        }
        Target::Go => {
            let rt_import = "clarity.local/clarityrt";
            let code = crate::native_bridge::emit_go_native_bridge_module(
                artifact,
                &artifact.module_name,
                rt_import,
            );
            if json_output {
                let mut out = String::new();
                out.push_str(
                    "{\"mode\":\"native-bridge\",\"needs_native_bridge_runtime\":true,\"native_bridge_runtime\":",
                );
                out.push_str(&json_escape_string(
                    crate::native_bridge::runtime_go_native_bridge_source(),
                ));
                out.push_str(",\"runtime\":");
                out.push_str(&json_escape_string(codegen::go::runtime_go_source()));
                out.push_str(",\"entry\":");
                out.push_str(&json_escape_string(&artifact.module_name));
                out.push_str(",\"entry_path\":");
                out.push_str(&json_escape_string(&artifact.source_path.to_string_lossy()));
                out.push_str(",\"modules\":[{\"pkg_name\":");
                out.push_str(&json_escape_string(&artifact.module_name));
                out.push_str(",\"import_path\":");
                out.push_str(&json_escape_string(&format!(
                    "{}/{}",
                    rt_import, artifact.module_name
                )));
                out.push_str(",\"source_path\":");
                out.push_str(&json_escape_string(&artifact.source_path.to_string_lossy()));
                out.push_str(",\"is_transpiled_source\":true,\"content\":");
                out.push_str(&json_escape_string(&code));
                out.push_str("}]}\n");
                print!("{}", out);
            } else {
                print!("{}", code);
            }
        }
    }
    Ok(())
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

fn parse_seed_range(val: &str) -> Result<(u64, u64), String> {
    let (start_s, count_s) = val
        .split_once(':')
        .ok_or_else(|| format!("Invalid --seeds '{}': expected '<start>:<count>'", val))?;
    let start = start_s
        .trim()
        .parse::<u64>()
        .map_err(|_| format!("Invalid --seeds start '{}': expected unsigned integer", start_s))?;
    let count = count_s
        .trim()
        .parse::<u64>()
        .map_err(|_| format!("Invalid --seeds count '{}': expected positive integer", count_s))?;
    if count == 0 {
        return Err("--seeds count must be at least 1".to_string());
    }
    Ok((start, count))
}

fn default_store_dir(input: &Path) -> PathBuf {
    let base = if input.is_dir() {
        input.to_path_buf()
    } else {
        input
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .map(Path::to_path_buf)
            .unwrap_or_else(|| PathBuf::from("."))
    };
    base.join(crate::store::DEFAULT_STORE_DIR)
}

#[derive(Debug, Clone)]
struct JunitCase {
    classname: String,
    name: String,
    time_secs: f64,
    failure: Option<String>,
    skipped: bool,
}

fn xml_escape(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
        .replace('\'', "&apos;")
}

fn render_junit_xml(suite_name: &str, cases: &[JunitCase], elapsed_secs: f64) -> String {
    let failures = cases.iter().filter(|c| c.failure.is_some()).count();
    let skipped = cases.iter().filter(|c| c.skipped).count();
    let mut out = String::new();
    out.push_str("<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n");
    let _ = writeln!(
        out,
        "<testsuites name=\"{}\" tests=\"{}\" failures=\"{}\" skipped=\"{}\" time=\"{:.4}\">",
        xml_escape(suite_name),
        cases.len(),
        failures,
        skipped,
        elapsed_secs
    );
    let _ = writeln!(
        out,
        "  <testsuite name=\"{}\" tests=\"{}\" failures=\"{}\" skipped=\"{}\" time=\"{:.4}\">",
        xml_escape(suite_name),
        cases.len(),
        failures,
        skipped,
        elapsed_secs
    );
    for c in cases {
        if let Some(ref msg) = c.failure {
            let _ = writeln!(
                out,
                "    <testcase classname=\"{}\" name=\"{}\" time=\"{:.4}\"><failure message=\"{}\">{}</failure></testcase>",
                xml_escape(&c.classname),
                xml_escape(&c.name),
                c.time_secs,
                xml_escape(msg.lines().next().unwrap_or(msg)),
                xml_escape(msg)
            );
        } else if c.skipped {
            let _ = writeln!(
                out,
                "    <testcase classname=\"{}\" name=\"{}\" time=\"{:.4}\"><skipped /></testcase>",
                xml_escape(&c.classname),
                xml_escape(&c.name),
                c.time_secs
            );
        } else {
            let _ = writeln!(
                out,
                "    <testcase classname=\"{}\" name=\"{}\" time=\"{:.4}\" />",
                xml_escape(&c.classname),
                xml_escape(&c.name),
                c.time_secs
            );
        }
    }
    out.push_str("  </testsuite>\n</testsuites>\n");
    out
}

fn parse_test_targets(val: &str) -> Result<(bool, Vec<Target>), String> {
    let lower = val.trim().to_ascii_lowercase();
    if lower == "all" {
        return Ok((true, Target::all().to_vec()));
    }
    let mut run_clarity = false;
    let mut host_targets = Vec::new();
    for part in lower.split(',') {
        let p = part.trim();
        match p {
            "clarity" | "vm" => run_clarity = true,
            _ => {
                let t = Target::parse_name(p).ok_or_else(|| {
                    format!(
                        "Invalid --target '{}'. Expected 'clarity', 'ts', 'go', 'rust', or 'all'.",
                        p
                    )
                })?;
                if !host_targets.contains(&t) {
                    host_targets.push(t);
                }
            }
        }
    }
    if !run_clarity && host_targets.is_empty() {
        return Err("No test target specified.".to_string());
    }
    Ok((run_clarity, host_targets))
}

fn run_host_target_tests(input: &Path, target: Target) -> Result<(String, f64), String> {
    let t0 = std::time::Instant::now();
    let (_, program) = crate::compile_path(input, &[target])
        .map_err(|(sources, diags)| render_diagnostics(&diags, &sources))?;
    let generated = codegen::generate_for_target(&program, target);
    let manifest_name = match target {
        Target::TypeScript => "package.json",
        Target::Go => "go.mod",
        Target::Rust => "Cargo.toml",
    };
    let manifest_content = generated
        .find_file(Path::new(manifest_name))
        .map(|f| f.content.as_str())
        .unwrap_or("");
    let hash = crate::formal::cas::blake3_hex(
        format!("{}|{}|{}", program.config.name, target.as_str(), manifest_content).as_bytes(),
    );
    let dir = env::temp_dir()
        .join("clarity-test-host")
        .join(format!("{}-{}", sanitize_snake(&program.config.name), &hash[..12]))
        .join(target.as_str());
    let _ = fs::remove_dir_all(dir.join("src"));
    let _ = fs::remove_dir_all(dir.join("dist"));
    generated
        .write_to_dir_incremental(&dir)
        .map_err(|e| format!("Failed to stage {} test project: {}", target.as_str(), e))?;

    let output = match target {
        Target::TypeScript => {
            if !dir.join("node_modules").exists() {
                let inst = Command::new("pnpm")
                    .args(["install", "--silent"])
                    .current_dir(&dir)
                    .output()
                    .map_err(|e| format!("[ts] Failed to run 'pnpm install': {}", e))?;
                if !inst.status.success() {
                    return Err(format!(
                        "[ts] 'pnpm install' failed:\n{}{}",
                        String::from_utf8_lossy(&inst.stdout),
                        String::from_utf8_lossy(&inst.stderr)
                    ));
                }
            }
            let tsc = Command::new("pnpm")
                .args(["exec", "tsc"])
                .current_dir(&dir)
                .output()
                .map_err(|e| format!("[ts] Failed to run 'tsc': {}", e))?;
            if !tsc.status.success() {
                return Err(format!(
                    "[ts] 'tsc' failed:\n{}{}",
                    String::from_utf8_lossy(&tsc.stdout),
                    String::from_utf8_lossy(&tsc.stderr)
                ));
            }
            let mut test_files: Vec<String> = generated
                .files
                .iter()
                .filter_map(|f| {
                    let s = f.relative_path.to_string_lossy();
                    if s.starts_with("src/") && s.ends_with(".test.ts") {
                        Some(format!("dist/{}.js", &s[4..s.len() - 3]))
                    } else {
                        None
                    }
                })
                .collect();
            if test_files.is_empty() {
                return Ok(("tsc ok (0 unit tests)".to_string(), t0.elapsed().as_secs_f64()));
            }
            test_files.sort();
            let mut cmd = Command::new("node");
            cmd.arg("--test");
            for tf in &test_files {
                cmd.arg(tf);
            }
            cmd.current_dir(&dir)
                .output()
                .map_err(|e| format!("[ts] Failed to run 'node --test': {}", e))?
        }
        Target::Go => {
            let has_require = manifest_content.contains("require");
            if has_require && !dir.join("go.sum").exists() {
                let tidy = Command::new("go")
                    .args(["mod", "tidy"])
                    .current_dir(&dir)
                    .output()
                    .map_err(|e| format!("[go] Failed to run 'go mod tidy': {}", e))?;
                if !tidy.status.success() {
                    return Err(format!(
                        "[go] 'go mod tidy' failed:\n{}{}",
                        String::from_utf8_lossy(&tidy.stdout),
                        String::from_utf8_lossy(&tidy.stderr)
                    ));
                }
            }
            Command::new("go")
                .args(["test", "-v", "-count=1", "./..."])
                .current_dir(&dir)
                .output()
                .map_err(|e| format!("[go] Failed to run 'go test': {}", e))?
        }
        Target::Rust => Command::new("cargo")
            .args(["test", "--quiet"])
            .current_dir(&dir)
            .output()
            .map_err(|e| format!("[rust] Failed to run 'cargo test': {}", e))?,
    };

    let elapsed = t0.elapsed().as_secs_f64();
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    if !output.status.success() {
        return Err(format!(
            "[{}] host tests failed:\n{}",
            target.as_str(),
            combined.trim()
        ));
    }
    let test_count = program.modules.iter().map(|m| m.tests.len()).sum::<usize>();
    Ok((
        format!("{} test(s) passed in {:.2}s", test_count, elapsed),
        elapsed,
    ))
}

fn cmd_test(args: &[String]) -> Result<(), String> {
    let mut path: Option<PathBuf> = None;
    let mut filter: Option<String> = None;
    let mut run_clarity_runtime = true;
    let mut host_targets: Vec<Target> = Vec::new();
    let mut junit_path: Option<PathBuf> = None;
    let mut solver = crate::formal::smt::SolverMode::Auto;
    let mut seed: u64 = 0;
    let mut seed_range: Option<(u64, u64)> = None;
    let mut trials: usize = 200;
    let mut fuzz_duration_ms: Option<u64> = None;
    let mut replay: Option<String> = None;
    let mut store_dir: Option<PathBuf> = None;
    let mut no_cache = false;
    let mut json_output = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-k" | "--filter" => {
                i += 1;
                filter = Some(
                    args.get(i)
                        .ok_or_else(|| "Missing value for -k/--filter".to_string())?
                        .clone(),
                );
            }
            "--target" | "-t" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --target".to_string())?;
                let (rc, ht) = parse_test_targets(val)?;
                run_clarity_runtime = rc;
                host_targets = ht;
            }
            "--junit" => {
                i += 1;
                junit_path = Some(PathBuf::from(
                    args.get(i)
                        .ok_or_else(|| "Missing value for --junit".to_string())?,
                ));
            }
            "--solver" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --solver".to_string())?;
                solver = crate::formal::smt::SolverMode::parse_name(val).ok_or_else(|| {
                    format!("Invalid --solver '{}': expected dvc4|auto|z3|cvc5", val)
                })?;
            }
            "--seed" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --seed".to_string())?;
                seed = val
                    .parse::<u64>()
                    .map_err(|_| format!("Invalid --seed '{}'", val))?;
            }
            "--seeds" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --seeds".to_string())?;
                seed_range = Some(parse_seed_range(val)?);
            }
            "--trials" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --trials".to_string())?;
                trials = val
                    .parse::<usize>()
                    .map_err(|_| format!("Invalid --trials '{}'", val))?;
            }
            "--fuzz" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --fuzz".to_string())?;
                if let Some(secs_s) = val.strip_suffix('s') {
                    let secs = secs_s
                        .parse::<f64>()
                        .map_err(|_| format!("Invalid --fuzz '{}'", val))?;
                    fuzz_duration_ms = Some((secs.max(0.05) * 1000.0) as u64);
                } else {
                    trials = val
                        .parse::<usize>()
                        .map_err(|_| format!("Invalid --fuzz '{}'", val))?;
                }
            }
            "--replay" => {
                i += 1;
                replay = Some(
                    args.get(i)
                        .ok_or_else(|| "Missing value for --replay".to_string())?
                        .clone(),
                );
            }
            "--store" => {
                i += 1;
                store_dir = Some(PathBuf::from(
                    args.get(i)
                        .ok_or_else(|| "Missing value for --store".to_string())?,
                ));
            }
            "--no-cache" => no_cache = true,
            "--json" => json_output = true,
            arg if arg.starts_with('-') => {
                return Err(format!("Unknown option '{}'", arg));
            }
            arg => path = Some(PathBuf::from(arg)),
        }
        i += 1;
    }

    let started = std::time::Instant::now();
    let input = path.unwrap_or_else(|| PathBuf::from("."));
    let (sources, program) = crate::compile_path(&input, &[Target::Rust])
        .map_err(|(sources, diags)| render_diagnostics(&diags, &sources))?;

    let sdir = store_dir.unwrap_or_else(|| default_store_dir(&input));
    let mut store = if no_cache {
        None
    } else {
        Some(crate::store::ClarityStore::open(&sdir)?)
    };
    let hashes = crate::store::compute_transitive_hashes(&program);
    let mut stats = crate::store::IncrementalStats::default();

    let contract_opts_key = format!(
        "solver={}:{}",
        solver.as_str(),
        crate::store::solver_fingerprint(solver)
    );
    let model_opts_key = crate::store::MODEL_OPTIONS_KEY;
    let seeds_to_run: Vec<u64> = if let Some((start, count)) = seed_range {
        (start..start.saturating_add(count)).collect()
    } else {
        vec![seed]
    };
    let prop_opts_key =
        crate::store::property_options_key(&seeds_to_run, trials, replay.as_deref());
    let matches_filter = |name: &str| -> bool {
        filter
            .as_ref()
            .is_none_or(|f| name.to_ascii_lowercase().contains(&f.to_ascii_lowercase()))
    };
    let matches_test_filter = |name: &str, tags: &[String]| -> bool {
        let Some(ref f) = filter else { return true; };
        let fl = f.to_ascii_lowercase();
        let tag_query = fl.strip_prefix('#').unwrap_or(&fl);
        name.to_ascii_lowercase().contains(&fl)
            || tags
                .iter()
                .any(|t| t.to_ascii_lowercase().contains(tag_query))
    };

    let mut total_proved = 0usize;
    let mut total_skipped = 0usize;
    let mut total_failed = 0usize;
    let mut lines: Vec<String> = Vec::new();
    let mut failure_diags: Vec<crate::diagnostics::Diagnostic> = Vec::new();
    let mut junit_cases: Vec<JunitCase> = Vec::new();

    if run_clarity_runtime {
    // 0. First-class unit `test "..."` blocks (with BLAKE3 incremental caching).
    for module in &program.modules {
        for test in &module.tests {
            if !matches_test_filter(&test.name, &test.tags) {
                continue;
            }
            let tag_suffix = if test.tags.is_empty() {
                String::new()
            } else {
                format!(
                    " [{}]",
                    test.tags
                        .iter()
                        .map(|t| format!("#{t}"))
                        .collect::<Vec<_>>()
                        .join(" ")
                )
            };
            if test.skip {
                total_skipped += 1;
                lines.push(format!("  [SKIP] test \"{}\"{}", test.name, tag_suffix));
                junit_cases.push(JunitCase {
                    classname: format!("{}.unit", module.name),
                    name: test.name.clone(),
                    time_secs: 0.0,
                    failure: None,
                    skipped: true,
                });
                continue;
            }
            let key = format!("{}::{}", module.name, test.name);
            let thash = hashes.tests.get(&key).map(String::as_str).unwrap_or("");
            if let Some(ref st) = store
                && let Some(cached) =
                    st.get_test(&key, thash, crate::store::UNIT_TEST_OPTIONS_KEY)
                && cached.passed
            {
                stats.tests_cached += 1;
                total_proved += 1;
                lines.push(format!("  [CACHED] test \"{}\"{}", test.name, tag_suffix));
                junit_cases.push(JunitCase {
                    classname: format!("{}.unit", module.name),
                    name: test.name.clone(),
                    time_secs: 0.0,
                    failure: None,
                    skipped: false,
                });
                continue;
            }
            stats.tests_executed += 1;
            let outcome = crate::runtime::run_single_unit_test(&program, module, test);
            match &outcome.verdict {
                crate::runtime::UnitTestVerdict::Passed { elapsed_ms } => {
                    total_proved += 1;
                    lines.push(format!(
                        "  [PASS] test \"{}\"{} ({:.2} ms)",
                        test.name, tag_suffix, elapsed_ms
                    ));
                    junit_cases.push(JunitCase {
                        classname: format!("{}.unit", module.name),
                        name: test.name.clone(),
                        time_secs: elapsed_ms / 1000.0,
                        failure: None,
                        skipped: false,
                    });
                    if let Some(ref mut st) = store {
                        st.put_test(
                            &key,
                            thash,
                            crate::store::UNIT_TEST_OPTIONS_KEY,
                            crate::store::CachedTestVerdict::passed(),
                        );
                    }
                }
                crate::runtime::UnitTestVerdict::Skipped => {
                    total_skipped += 1;
                    lines.push(format!("  [SKIP] test \"{}\"{}", test.name, tag_suffix));
                }
                crate::runtime::UnitTestVerdict::Failed { detail, elapsed_ms } => {
                    total_failed += 1;
                    lines.push(format!(
                        "  [FAIL] test \"{}\"{} ({:.2} ms): {}",
                        test.name, tag_suffix, elapsed_ms, detail
                    ));
                    junit_cases.push(JunitCase {
                        classname: format!("{}.unit", module.name),
                        name: test.name.clone(),
                        time_secs: elapsed_ms / 1000.0,
                        failure: Some(detail.clone()),
                        skipped: false,
                    });
                    if let Some(d) = outcome.to_diagnostic() {
                        failure_diags.push(d);
                    }
                }
            }
        }
    }

    // 1. Incremental per-function contracts & termination proofs.
    let c_opts = crate::formal::contracts::ContractVerifyOptions {
        solver,
        emit_smtlib: false,
        check_js_safe_int: false,
    };
    for module in &program.modules {
        for func in &module.functions {
            if !matches_filter(&func.name) {
                continue;
            }
            let key = crate::store::qualified_fn_key(&module.name, &func.name);
            let thash = hashes
                .functions
                .get(&key)
                .map(String::as_str)
                .unwrap_or("");
            if let Some(ref st) = store
                && let Some(cached) = st.get_contract(&key, thash, &contract_opts_key)
            {
                stats.contracts_cached += 1;
                total_proved += cached.proved;
                total_failed += cached.disproved;
                if cached.proved > 0 || cached.disproved > 0 {
                    lines.push(format!(
                        "  [CACHED] fn {} ({} proved, {} disproved)",
                        func.name, cached.proved, cached.disproved
                    ));
                }
                continue;
            }
            stats.contracts_executed += 1;
            let rep = crate::formal::contracts::verify_single_function_contracts(
                &program, module, func, &c_opts,
            );
            let proved = rep.proved_count();
            let disproved = rep.disproved_count();
            let unknown = rep.unknown_count();
            total_proved += proved;
            total_failed += disproved;
            if proved > 0 || disproved > 0 {
                let tag = if disproved > 0 { "FAIL" } else { "PASS" };
                lines.push(format!(
                    "  [{}] fn {} ({} proved, {} disproved)",
                    tag, func.name, proved, disproved
                ));
            }
            if disproved > 0 {
                failure_diags.extend(rep.to_diagnostics());
            } else if let Some(ref mut st) = store {
                st.put_contract(
                    &key,
                    thash,
                    &contract_opts_key,
                    crate::store::CachedContractVerdict {
                        proved,
                        disproved,
                        unknown,
                        summary_lines: Vec::new(),
                    },
                );
            }
        }
    }

    // 2. Incremental model checking (with symmetry canonicalization!).
    for module in &program.modules {
        for model in &module.models {
            if !matches_filter(&model.name) {
                continue;
            }
            let key = format!("{}::{}", module.name, model.name);
            let mhash = hashes.models.get(&key).map(String::as_str).unwrap_or("");
            if let Some(ref st) = store
                && let Some(cached) = st.get_model(&key, mhash, model_opts_key)
            {
                stats.models_cached += 1;
                if cached.status == "proved" {
                    total_proved += 1;
                    lines.push(format!(
                        "  [CACHED] model {} ({} states, {} transitions)",
                        model.name, cached.states, cached.transitions
                    ));
                } else {
                    total_failed += 1;
                    lines.push(format!("  [FAIL] model {}: {}", model.name, cached.detail));
                }
                continue;
            }
            stats.models_executed += 1;
            let outcome = crate::formal::model::verify_single_model(module, model);
            match &outcome.report.verdict {
                crate::formal::model_engine::ModelVerdict::Proved { stats: ms } => {
                    total_proved += 1;
                    lines.push(format!(
                        "  [PASS] model {} ({} states, {} transitions)",
                        model.name, ms.states_explored, ms.transitions_explored
                    ));
                    if let Some(ref mut st) = store {
                        st.put_model(
                            &key,
                            mhash,
                            model_opts_key,
                            crate::store::CachedModelVerdict::proved(ms),
                        );
                    }
                }
                _ => {
                    total_failed += 1;
                    if let Some(d) = outcome.to_diagnostic() {
                        lines.push(format!("  [FAIL] model {}: {}", model.name, d.message));
                        failure_diags.push(d);
                    }
                }
            }
        }
    }

    // 3. Incremental deterministic property testing (with multi-seed / time-bounded fuzzing).
    let deadline = fuzz_duration_ms
        .map(|ms| std::time::Instant::now() + std::time::Duration::from_millis(ms));
    for module in &program.modules {
        for prop in &module.properties {
            if !matches_filter(&prop.name) {
                continue;
            }
            let key = format!("{}::{}", module.name, prop.name);
            let phash = hashes
                .properties
                .get(&key)
                .map(String::as_str)
                .unwrap_or("");
            if fuzz_duration_ms.is_none()
                && let Some(ref st) = store
                && let Some(cached) = st.get_property(&key, phash, &prop_opts_key)
                && cached.passed
            {
                stats.properties_cached += 1;
                total_proved += 1;
                lines.push(format!(
                    "  [CACHED] property \"{}\" ({} trials, seed {})",
                    prop.name, cached.trials, cached.seed
                ));
                continue;
            }
            stats.properties_executed += 1;
            let mut failed_outcome = None;
            let mut last_trials = trials;
            let mut last_seed = seeds_to_run[0];
            for &s in &seeds_to_run {
                let p_opts = crate::formal::property::PropertyRunOptions {
                    default_seed: s,
                    default_trials: trials,
                    replay: replay.clone(),
                };
                let outcome =
                    crate::formal::property::run_single_property(&program, module, prop, &p_opts);
                match &outcome.verdict {
                    crate::formal::property::PropertyVerdict::Passed {
                        trials: tr,
                        seed: sd,
                    } => {
                        last_trials = *tr;
                        last_seed = *sd;
                    }
                    crate::formal::property::PropertyVerdict::Failed { .. } => {
                        failed_outcome = Some(outcome);
                        break;
                    }
                }
                if let Some(dl) = deadline
                    && std::time::Instant::now() >= dl
                {
                    break;
                }
            }
            if let Some(outcome) = failed_outcome {
                total_failed += 1;
                if let Some(d) = outcome.to_diagnostic() {
                    lines.push(format!("  [FAIL] property \"{}\": {}", prop.name, d.message));
                    failure_diags.push(d);
                }
            } else {
                total_proved += 1;
                lines.push(format!(
                    "  [PASS] property \"{}\" ({} trials, seed {})",
                    prop.name, last_trials, last_seed
                ));
                if fuzz_duration_ms.is_none()
                    && let Some(ref mut st) = store
                {
                    st.put_property(
                        &key,
                        phash,
                        &prop_opts_key,
                        crate::store::CachedPropertyVerdict::passed(last_trials, last_seed),
                    );
                }
            }
        }
    }

    // 4. Static declared resource budgets (zero runtime overhead).
    let mut declared_budgets = std::collections::BTreeMap::new();
    for module in &program.modules {
        for func in &module.functions {
            if matches_filter(&func.name)
                && let Some(ref b) = func.budget
            {
                declared_budgets.insert(
                    func.name.clone(),
                    crate::formal::budget::BudgetSpec {
                        max_allocs: b.max_allocs,
                        max_steps: b.max_steps,
                        max_stack_depth: b.max_stack,
                    },
                );
            }
        }
    }
    if !declared_budgets.is_empty()
        && let Ok(mut ir) = crate::ir::lower_program(&program)
    {
        let opt = crate::ir::opt::optimize_program(&mut ir, solver);
        let profile = crate::formal::budget::analyze_ir_profile(&ir, &opt, &declared_budgets);
        for b in &profile.budget_outcomes {
            match &b.verdict {
                crate::formal::budget::BudgetVerdict::Proved {
                    actual_bound,
                    limit,
                } => {
                    total_proved += 1;
                    lines.push(format!(
                        "  [PASS] budget {} {}: bound {} <= limit {}",
                        b.function_name, b.resource, actual_bound, limit
                    ));
                }
                crate::formal::budget::BudgetVerdict::Exceeded { reason, .. } => {
                    total_failed += 1;
                    lines.push(format!(
                        "  [FAIL] budget {} {}: {}",
                        b.function_name, b.resource, reason
                    ));
                }
            }
        }
    }
    } // end if run_clarity_runtime

    // 5. Optional multi-target host test runners (--target ts|go|rust|all).
    for &ht in &host_targets {
        match run_host_target_tests(&input, ht) {
            Ok((summary, secs)) => {
                total_proved += 1;
                lines.push(format!("  [PASS] target {} ({})", ht.as_str(), summary));
                junit_cases.push(JunitCase {
                    classname: format!("target.{}", ht.as_str()),
                    name: format!("{} test suite", ht.as_str()),
                    time_secs: secs,
                    failure: None,
                    skipped: false,
                });
            }
            Err(err) => {
                total_failed += 1;
                lines.push(format!("  [FAIL] target {}: {}", ht.as_str(), err));
                junit_cases.push(JunitCase {
                    classname: format!("target.{}", ht.as_str()),
                    name: format!("{} test suite", ht.as_str()),
                    time_secs: 0.0,
                    failure: Some(err.clone()),
                    skipped: false,
                });
                failure_diags.push(crate::diagnostics::Diagnostic::global("E615", err));
            }
        }
    }

    if let Some(ref st) = store {
        st.save()?;
    }

    let elapsed_ms = started.elapsed().as_secs_f64() * 1000.0;
    if let Some(ref jpath) = junit_path {
        if let Some(parent) = jpath.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent)
                .map_err(|e| format!("Failed to create JUnit output directory: {}", e))?;
        }
        let xml = render_junit_xml(&program.config.name, &junit_cases, elapsed_ms / 1000.0);
        fs::write(jpath, xml)
            .map_err(|e| format!("Failed to write JUnit report '{}': {}", jpath.display(), e))?;
    }

    if json_output {
        println!(
            "{{\"project\":{},\"ok\":{},\"proved\":{},\"skipped\":{},\"failed\":{},\"cached\":{},\"executed\":{},\"elapsedMs\":{:.2}}}",
            json_escape_string(&program.config.name),
            total_failed == 0,
            total_proved,
            total_skipped,
            total_failed,
            stats.total_cached(),
            stats.total_executed(),
            elapsed_ms
        );
    } else {
        println!(
            "Clarity Test: '{}' ({:.2} ms | cached: {}, executed: {})",
            program.config.name,
            elapsed_ms,
            stats.total_cached(),
            stats.total_executed()
        );
        for line in &lines {
            println!("{}", line);
        }
        let skip_part = if total_skipped > 0 {
            format!(", {} skipped", total_skipped)
        } else {
            String::new()
        };
        println!(
            "  Summary: {} passed/proved{}, {} failed (BLAKE3 store: {})",
            total_proved,
            skip_part,
            total_failed,
            if no_cache {
                "disabled".to_string()
            } else {
                sdir.display().to_string()
            }
        );
    }

    if total_failed > 0 {
        if !failure_diags.is_empty() {
            return Err(render_diagnostics(&failure_diags, &sources));
        }
        return Err(format!("clarity test failed with {} failure(s).", total_failed));
    }
    Ok(())
}

fn compile_native_temp_binary(
    program: &crate::types::CheckedProgram,
    solver: crate::formal::smt::SolverMode,
    tag: &str,
) -> Result<(PathBuf, crate::ir::IrProgram, crate::ir::opt::OptimizationReport), String> {
    let mut ir = crate::ir::lower_program(program)?;
    let opt = crate::ir::opt::optimize_program(&mut ir, solver);
    let compiled = crate::backend::x86_64::compile_x86_64(&ir)?;
    let elf = crate::backend::elf::emit_elf64(&compiled, None);
    let path = env::temp_dir().join(format!(
        "clarity_{}_{}_{}",
        tag,
        sanitize_snake(&program.config.name),
        std::process::id()
    ));
    fs::write(&path, &elf).map_err(|e| format!("Failed to write temp binary: {}", e))?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&path, fs::Permissions::from_mode(0o755))
            .map_err(|e| format!("Failed to chmod temp binary: {}", e))?;
    }
    Ok((path, ir, opt))
}

fn median_f64(vals: &mut [f64]) -> f64 {
    vals.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    if vals.is_empty() {
        0.0
    } else if vals.len() % 2 == 1 {
        vals[vals.len() / 2]
    } else {
        0.5 * (vals[vals.len() / 2 - 1] + vals[vals.len() / 2])
    }
}

fn cmd_profile(args: &[String]) -> Result<(), String> {
    let mut path: Option<PathBuf> = None;
    let mut against_cmd: Option<String> = None;
    let mut runs: usize = 5;
    let mut solver = crate::formal::smt::SolverMode::Auto;
    let mut json_output = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--static" => {}
            "--against" => {
                i += 1;
                against_cmd = Some(
                    args.get(i)
                        .ok_or_else(|| "Missing command for --against".to_string())?
                        .clone(),
                );
            }
            "--runs" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --runs".to_string())?;
                runs = val
                    .parse::<usize>()
                    .map_err(|_| format!("Invalid --runs '{}'", val))?
                    .max(1);
            }
            "--solver" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --solver".to_string())?;
                solver = crate::formal::smt::SolverMode::parse_name(val).ok_or_else(|| {
                    format!("Invalid --solver '{}'", val)
                })?;
            }
            "--json" => json_output = true,
            arg if arg.starts_with('-') => return Err(format!("Unknown option '{}'", arg)),
            arg => path = Some(PathBuf::from(arg)),
        }
        i += 1;
    }

    let input = path.unwrap_or_else(|| PathBuf::from("."));
    let (_sources, program) = crate::compile_path(&input, &[Target::Rust])
        .map_err(|(sources, diags)| render_diagnostics(&diags, &sources))?;

    if let Some(ref rival) = against_cmd {
        let (bin_path, _ir, _opt) = compile_native_temp_binary(&program, solver, "profile")?;
        let mut clarity_ms = Vec::with_capacity(runs);
        let mut rival_ms = Vec::with_capacity(runs);
        let mut clarity_out_ref: Option<Vec<u8>> = None;
        let mut rival_out_ref: Option<Vec<u8>> = None;

        for r in 0..runs {
            let run_clarity_first = r % 2 == 0;
            for step in 0..2 {
                let is_clarity = (step == 0) == run_clarity_first;
                if is_clarity {
                    let t0 = std::time::Instant::now();
                    let out = Command::new(&bin_path)
                        .output()
                        .map_err(|e| format!("Failed to run Clarity binary: {}", e))?;
                    let dt = t0.elapsed().as_secs_f64() * 1000.0;
                    if !out.status.success() {
                        let _ = fs::remove_file(&bin_path);
                        return Err(format!("Clarity binary exited with {}", out.status));
                    }
                    clarity_ms.push(dt);
                    if clarity_out_ref.is_none() {
                        clarity_out_ref = Some(out.stdout);
                    }
                } else {
                    let t0 = std::time::Instant::now();
                    let out = Command::new("sh")
                        .arg("-c")
                        .arg(rival)
                        .output()
                        .map_err(|e| format!("Failed to run rival command '{}': {}", rival, e))?;
                    let dt = t0.elapsed().as_secs_f64() * 1000.0;
                    if !out.status.success() {
                        let _ = fs::remove_file(&bin_path);
                        return Err(format!("Rival command exited with {}", out.status));
                    }
                    rival_ms.push(dt);
                    if rival_out_ref.is_none() {
                        rival_out_ref = Some(out.stdout);
                    }
                }
            }
        }
        let _ = fs::remove_file(&bin_path);

        let c_med = median_f64(&mut clarity_ms);
        let r_med = median_f64(&mut rival_ms);
        let speedup = if c_med > 0.0 { r_med / c_med } else { 0.0 };
        let stdout_match = clarity_out_ref == rival_out_ref;

        if json_output {
            println!(
                "{{\"project\":{},\"runs\":{},\"clarityMedianMs\":{:.3},\"rivalMedianMs\":{:.3},\"speedup\":{:.2},\"stdoutMatch\":{}}}",
                json_escape_string(&program.config.name),
                runs,
                c_med,
                r_med,
                speedup,
                stdout_match
            );
        } else {
            println!(
                "Clarity Interleaved A/B Profile: '{}' ({} runs)",
                program.config.name, runs
            );
            println!(
                "  Clarity Native:  {:.3} ms median [{:.3}..{:.3}]",
                c_med,
                clarity_ms.first().copied().unwrap_or(0.0),
                clarity_ms.last().copied().unwrap_or(0.0)
            );
            println!(
                "  Rival Command:   {:.3} ms median [{:.3}..{:.3}] ({})",
                r_med,
                rival_ms.first().copied().unwrap_or(0.0),
                rival_ms.last().copied().unwrap_or(0.0),
                rival
            );
            println!(
                "  Speedup:         {:.2}x | Stdout parity: {}",
                speedup,
                if stdout_match { "EXACT MATCH" } else { "DIFFERS" }
            );
        }
        return Ok(());
    }

    let mut ir = crate::ir::lower_program(&program)?;
    let opt = crate::ir::opt::optimize_program(&mut ir, solver);
    let mut budgets = std::collections::BTreeMap::new();
    for module in &program.modules {
        for func in &module.functions {
            if let Some(ref b) = func.budget {
                budgets.insert(
                    func.name.clone(),
                    crate::formal::budget::BudgetSpec {
                        max_allocs: b.max_allocs,
                        max_steps: b.max_steps,
                        max_stack_depth: b.max_stack,
                    },
                );
            }
        }
    }
    let report = crate::formal::budget::analyze_ir_profile(&ir, &opt, &budgets);
    if json_output {
        println!("{}", crate::formal::budget::format_static_profile_json(&report));
    } else {
        print!("{}", crate::formal::budget::format_static_profile(&report));
    }
    if report.has_budget_failures() {
        return Err("One or more declared static resource budgets were exceeded.".to_string());
    }
    Ok(())
}

fn cmd_bench(args: &[String]) -> Result<(), String> {
    let mut path: Option<PathBuf> = None;
    let mut samples: usize = 5;
    let mut store_dir: Option<PathBuf> = None;
    let mut save_tag: Option<String> = None;
    let mut compare_tag: Option<String> = None;
    let mut max_regression_pct: f64 = 20.0;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--samples" | "-n" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --samples".to_string())?;
                samples = val
                    .parse::<usize>()
                    .map_err(|_| format!("Invalid --samples '{}'", val))?
                    .max(1);
            }
            "--store" => {
                i += 1;
                store_dir = Some(PathBuf::from(
                    args.get(i)
                        .ok_or_else(|| "Missing value for --store".to_string())?,
                ));
            }
            "--save" => {
                i += 1;
                save_tag = Some(
                    args.get(i)
                        .ok_or_else(|| "Missing value for --save".to_string())?
                        .clone(),
                );
            }
            "--compare" => {
                i += 1;
                compare_tag = Some(
                    args.get(i)
                        .ok_or_else(|| "Missing value for --compare".to_string())?
                        .clone(),
                );
            }
            "--max-regression" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --max-regression".to_string())?;
                max_regression_pct = val
                    .parse::<f64>()
                    .map_err(|_| format!("Invalid --max-regression '{}'", val))?;
            }
            arg if arg.starts_with('-') => return Err(format!("Unknown option '{}'", arg)),
            arg => path = Some(PathBuf::from(arg)),
        }
        i += 1;
    }

    let input = path.unwrap_or_else(|| PathBuf::from("."));
    let (_sources, program) = crate::compile_path(&input, &[Target::Rust])
        .map_err(|(sources, diags)| render_diagnostics(&diags, &sources))?;
    let (bin_path, _ir, _opt) =
        compile_native_temp_binary(&program, crate::formal::smt::SolverMode::Auto, "bench")?;

    // Warmup run + timed samples.
    let warm = Command::new(&bin_path)
        .output()
        .map_err(|e| format!("Failed to run Clarity benchmark binary: {}", e))?;
    if !warm.status.success() {
        let _ = fs::remove_file(&bin_path);
        return Err(format!("Benchmark binary exited with {}", warm.status));
    }

    let mut timings_ms = Vec::with_capacity(samples);
    for _ in 0..samples {
        let t0 = std::time::Instant::now();
        let out = Command::new(&bin_path)
            .output()
            .map_err(|e| format!("Failed to run Clarity benchmark binary: {}", e))?;
        let dt = t0.elapsed().as_secs_f64() * 1000.0;
        if !out.status.success() {
            let _ = fs::remove_file(&bin_path);
            return Err(format!("Benchmark binary exited with {}", out.status));
        }
        timings_ms.push(dt);
    }
    let _ = fs::remove_file(&bin_path);

    let med = median_f64(&mut timings_ms);
    let min = timings_ms.first().copied().unwrap_or(0.0);
    let max = timings_ms.last().copied().unwrap_or(0.0);
    let metric_name = program.config.name.clone();

    println!(
        "Clarity Native Benchmark: '{}' ({} samples)",
        metric_name, samples
    );
    println!("  median: {:.3} ms | min: {:.3} ms | max: {:.3} ms", med, min, max);

    let sdir = store_dir.unwrap_or_else(|| default_store_dir(&input));
    let mut store = crate::store::ClarityStore::open(&sdir)?;

    if let Some(ref ctag) = compare_tag {
        if let Some(base) = store.load_bench_baseline(ctag)
            && let Some(&prev_ms) = base.metrics_ms.get(&metric_name)
        {
            let delta_pct = if prev_ms > 0.0 {
                ((med - prev_ms) / prev_ms) * 100.0
            } else {
                0.0
            };
            println!(
                "  vs baseline '{}': {:.3} ms -> {:.3} ms ({:+.1}%)",
                ctag, prev_ms, med, delta_pct
            );
            if delta_pct > max_regression_pct {
                return Err(format!(
                    "Benchmark '{}' regressed by {:.1}% (exceeds max allowed {:.1}%)",
                    metric_name, delta_pct, max_regression_pct
                ));
            }
        } else {
            return Err(format!(
                "No saved benchmark baseline '{}' found in {}",
                ctag,
                sdir.display()
            ));
        }
    }

    if let Some(ref stag) = save_tag {
        let mut map = std::collections::BTreeMap::new();
        map.insert(metric_name, med);
        store.save_bench_baseline(stag, map);
        store.save()?;
        println!("  Saved baseline '{}' to {}", stag, sdir.display());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const SOURCE: &str = "pure function next(n: Integer) returns Integer\n    ensure result > n\n{\n    return n + 1\n}\nfunction main() { print(\"{next(1)}\") }\n";

    fn scratch_dir(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("clarity-cli-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    fn args(values: &[&Path], flags: &[&str]) -> Vec<String> {
        let paths = values.iter().map(|path| path.display().to_string());
        paths.chain(flags.iter().map(|flag| flag.to_string())).collect()
    }

    #[test]
    fn compile_writes_only_the_requested_binaries() {
        let dir = scratch_dir("compile");
        let source = dir.join("app.clarity");
        fs::write(&source, SOURCE).unwrap();
        let (wasm, elf) = (dir.join("app.wasm"), dir.join("app.elf"));

        let mut wasm_only = args(&[&source], &["--emit-wasm"]);
        wasm_only.push(wasm.display().to_string());
        cmd_compile(&wasm_only).unwrap();
        let mut names: Vec<_> =
            fs::read_dir(&dir).unwrap().map(|entry| entry.unwrap().file_name()).collect();
        names.sort();
        assert_eq!(names, ["app.clarity", "app.wasm"]);

        fs::remove_file(&wasm).unwrap();
        let mut both = wasm_only.clone();
        both.extend(["-o".to_string(), elf.display().to_string()]);
        cmd_compile(&both).unwrap();
        assert!(wasm.exists() && elf.exists());
        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn verify_reports_a_failure_introduced_after_a_remembered_success() {
        let dir = scratch_dir("verify");
        let source = dir.join("app.clarity");
        let store = dir.join("cache");
        fs::write(&source, SOURCE).unwrap();
        let mut command = args(&[&source], &["--solver", "dvc4", "--store"]);
        command.push(store.display().to_string());
        cmd_verify(&command).unwrap();
        let runs = || fs::read_dir(store.join("runs")).unwrap().count();
        assert_eq!(runs(), 1);
        cmd_verify(&command).unwrap();

        fs::write(&source, SOURCE.replace("n + 1", "n")).unwrap();
        for _ in 0..2 {
            assert!(cmd_verify(&command).is_err(), "a failing run must never be remembered");
        }
        fs::remove_dir_all(&store).unwrap();
        fs::write(&source, SOURCE).unwrap();
        let mut uncached = command.clone();
        uncached.push("--no-cache".to_string());
        cmd_verify(&uncached).unwrap();
        assert!(!store.exists());
        fs::remove_dir_all(&dir).unwrap();
    }
}
