use std::env;
use std::fs;
use std::io::{self, IsTerminal, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use crate::ast::Target;
use crate::codegen;
use crate::diagnostics::render_diagnostics;
use crate::migrate::{MigrateOptions, SourceLanguage};
use crate::project::{sanitize_kebab, sanitize_snake};
use crate::review::{
    ReviewFormat, ReviewOptions, render_diff_reviews, render_reviews, review_file_pair,
    review_git_diff, review_path, review_source,
};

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
        "migrate" => cmd_migrate(&args[1..]),
        "review" => cmd_review(&args[1..]),
        "diff" => cmd_diff(&args[1..]),
        "lsp" => crate::lsp::run_stdio(),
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
        "Clarity compiler (transpiles Clarity to TypeScript, Go, and Rust)\n\n\
USAGE:\n  \
  clarity init    <dir>\n  \
  clarity migrate <path> [--from ts|go|rust|auto] [--out <dir>] [--entry <file>] [--dry-run] [--verify] [--report]\n  \
  clarity diff    [<range> | <old-file> <new-file>] [--staged] [--repo <dir>] [--from ts|go|rust] [--format text|markdown|html] [--out <file>] [--context <n>] [--prod-only] [--no-imports] [--full]\n  \
  clarity review  <path|-> [--from ts|go|rust|auto] [--side-by-side] [--format text|markdown|html] [--out <file>] [--no-color]\n  \
  clarity lsp\n  \
  clarity check   <path> [--target ts|go|rust|all] [--clarity-only]\n  \
  clarity build   <path> [--target ts|go|rust|all] [--out <dir>] [--verify]\n  \
  clarity run     <path> --target ts|go|rust [--out <dir>]"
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

    let starter = r#"fn greet(name: Text) -> Text ! Text {
    if name is empty => fail "Name cannot be empty"
    succeed "Hello, {name}!"
}

fn main() {
    message = greet("Clarity")
        then transform with (text) { text + " Welcome aboard." }
        or default "Hello, friend!"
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

    let diffs = if positionals.len() == 2 {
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
