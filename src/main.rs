#![forbid(unsafe_code)]

use std::process::ExitCode;

fn main() -> ExitCode {
    clarity::cli::run_from_env()
}
