#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::io::{self, Read};
use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.iter().any(|a| a == "-h" || a == "--help") {
        println!(
            "dvc4 0.1.0 - Dovo Verification Core 4 (zero-dependency safe-Rust SMT-LIB2 solver)\n\n\
USAGE:\n  \
  dvc4 <file.smt2>\n  \
  dvc4 --in          (read SMT-LIB2 commands from stdin)\n  \
  dvc4 --version"
        );
        return ExitCode::SUCCESS;
    }
    if args.iter().any(|a| a == "-V" || a == "--version") {
        println!("dvc4 0.1.0 (Clarity Formal Verification Core)");
        return ExitCode::SUCCESS;
    }

    let script = if args.is_empty() || args.iter().any(|a| a == "--in" || a == "-in" || a == "-") {
        let mut buf = String::new();
        if let Err(err) = io::stdin().read_to_string(&mut buf) {
            eprintln!("dvc4: failed to read stdin: {}", err);
            return ExitCode::FAILURE;
        }
        buf
    } else {
        let path = args
            .iter()
            .find(|a| !a.starts_with('-'))
            .expect("path argument present");
        match fs::read_to_string(path) {
            Ok(s) => s,
            Err(err) => {
                eprintln!("dvc4: failed to read '{}': {}", path, err);
                return ExitCode::FAILURE;
            }
        }
    };

    match clarity::dvc4::run_smtlib2(&script) {
        Ok(out) => {
            if !out.is_empty() {
                println!("{}", out);
            }
            ExitCode::SUCCESS
        }
        Err(err) => {
            eprintln!("(error {:?})", err);
            ExitCode::FAILURE
        }
    }
}
