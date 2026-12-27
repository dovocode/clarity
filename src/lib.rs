#![forbid(unsafe_code)]

pub mod ast;
pub mod backend;
pub mod checker;
pub mod cli;
pub mod codegen;
pub mod diagnostics;
pub mod docs;
pub mod dvc4;
pub mod formal;
pub mod go_runner;
pub mod gui_host;
pub mod host_go;
pub mod ir;
pub mod learn;
pub mod lexer;
pub mod lsp;
pub mod migrate;
pub mod native_bridge;
pub mod native_rt;
pub mod node_compat;
pub mod parser;
pub mod project;
pub mod review;
pub mod runtime;
pub mod std_pkgs;
pub mod stdlib;
pub mod stdlib_batteries;
pub mod store;
pub mod tui_host;
pub mod types;
pub mod verify;
pub mod wasm_bridge;

use std::path::Path;

use crate::ast::Target;
use crate::codegen::GeneratedProject;
use crate::diagnostics::{Diagnostic, SourceMap};
use crate::types::CheckedProgram;

pub fn compile_path(
    input_path: &Path,
    targets: &[Target],
) -> Result<(SourceMap, CheckedProgram), (SourceMap, Vec<Diagnostic>)> {
    let loaded = project::load_project(input_path)?;
    match checker::check_project(&loaded, targets) {
        Ok(checked) => Ok((loaded.sources, checked)),
        Err(diags) => Err((loaded.sources, diags)),
    }
}

pub fn check_path_with_host(
    input_path: &Path,
    targets: &[Target],
) -> Result<(SourceMap, CheckedProgram), (SourceMap, Vec<Diagnostic>)> {
    let (sources, program) = compile_path(input_path, targets)?;
    let mut host_diags = Vec::new();
    for &target in targets {
        let generated = codegen::generate_for_target(&program, target);
        host_diags.extend(verify::verify_target_project(&program, target, &generated));
    }
    if host_diags.is_empty() {
        Ok((sources, program))
    } else {
        Err((sources, host_diags))
    }
}

pub fn compile_source(
    name: &str,
    source: &str,
    targets: &[Target],
) -> Result<(SourceMap, CheckedProgram), (SourceMap, Vec<Diagnostic>)> {
    let loaded = project::load_single_source(name, source)?;
    match checker::check_project(&loaded, targets) {
        Ok(checked) => Ok((loaded.sources, checked)),
        Err(diags) => Err((loaded.sources, diags)),
    }
}

pub fn check_source_with_host(
    name: &str,
    source: &str,
    targets: &[Target],
) -> Result<(SourceMap, CheckedProgram), (SourceMap, Vec<Diagnostic>)> {
    let (sources, program) = compile_source(name, source, targets)?;
    let mut host_diags = Vec::new();
    for &target in targets {
        let generated = codegen::generate_for_target(&program, target);
        host_diags.extend(verify::verify_target_project(&program, target, &generated));
    }
    if host_diags.is_empty() {
        Ok((sources, program))
    } else {
        Err((sources, host_diags))
    }
}

pub fn build_targets(
    program: &CheckedProgram,
    targets: &[Target],
) -> Vec<GeneratedProject> {
    targets
        .iter()
        .map(|&target| codegen::generate_for_target(program, target))
        .collect()
}

pub fn verify_path(
    input_path: &Path,
    targets: &[Target],
    options: &formal::FormalVerifyOptions,
) -> Result<(SourceMap, CheckedProgram, formal::FormalVerifyReport), (SourceMap, Vec<Diagnostic>)> {
    let (sources, program) = compile_path(input_path, targets)?;
    let report = formal::verify_program(&program, options);
    Ok((sources, program, report))
}

pub fn verify_source(
    name: &str,
    source: &str,
    targets: &[Target],
    options: &formal::FormalVerifyOptions,
) -> Result<(SourceMap, CheckedProgram, formal::FormalVerifyReport), (SourceMap, Vec<Diagnostic>)> {
    let (sources, program) = compile_source(name, source, targets)?;
    let report = formal::verify_program(&program, options);
    Ok((sources, program, report))
}
