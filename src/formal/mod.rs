//! Clarity Formal Verification Engine (powered by DVC4 + optional Z3/CVC5).
//!
//! Combines four verification pillars in pure safe Rust (`#![forbid(unsafe_code)]`, zero deps):
//! 1. Static deductive proofs for refinement types, `require`/`ensure` contracts, record invariants,
//!    and `prove` assertions (`contracts`).
//! 2. Exhaustive finite-state BFS + iterative Tarjan SCC liveness model checking (`model_engine`, `model`).
//! 3. Formal semantic diff equivalence and regression proving (`diff`).
//! 4. Deterministic seeded property-based testing with shrinking and replay tokens (`property`).

pub mod budget;
pub mod cas;
pub mod conformance;
pub mod contracts;
pub mod diff;
pub mod differential;
pub mod linearizability;
pub mod model;
pub mod model_engine;
pub mod property;
pub mod sim;
pub mod smt;

use std::collections::BTreeMap;

use crate::diagnostics::{Diagnostic, Span};
use crate::ir::IrProgram;
use crate::ir::opt::{OptimizationReport, optimize_program};
use crate::store::{
    CachedContractVerdict, CachedModelVerdict, CachedPropertyVerdict, ClarityStore,
    MODEL_OPTIONS_KEY, compute_transitive_hashes, escape_field, property_options_key,
    qualified_fn_key, unescape_field,
};
use crate::types::{CheckedFunction, CheckedModule, CheckedProgram};

use self::budget::{BudgetCheckOutcome, BudgetSpec, BudgetVerdict, analyze_ir_profile};
use self::contracts::{
    ContractVerifyOptions, ContractVerifyReport, ObligationKind, ProofObligation,
    verify_program_contracts, verify_single_function_contracts,
};
use self::model::{ModelVerificationOutcome, verify_program_models, verify_single_model};
use self::model_engine::{ModelReport, ModelVerdict};
use self::property::{
    PropertyOutcome, PropertyRunOptions, PropertyVerdict, run_program_properties,
    run_single_property,
};
use self::smt::{ProofResult, SolverMode};

#[derive(Debug, Clone)]
pub struct FormalVerifyOptions {
    pub solver: SolverMode,
    pub emit_smtlib: bool,
    pub check_js_safe_int: bool,
    pub seed: u64,
    pub trials: usize,
    pub replay: Option<String>,
}

impl Default for FormalVerifyOptions {
    fn default() -> Self {
        Self {
            solver: SolverMode::Auto,
            emit_smtlib: false,
            check_js_safe_int: false,
            seed: 0,
            trials: 200,
            replay: None,
        }
    }
}

pub struct FormalVerifyReport {
    pub contracts: ContractVerifyReport,
    pub models: Vec<ModelVerificationOutcome>,
    pub properties: Vec<PropertyOutcome>,
    pub budgets: Vec<(BudgetCheckOutcome, Span)>,
}

impl FormalVerifyReport {
    pub fn budgets_proved_count(&self) -> usize {
        self.budgets
            .iter()
            .filter(|(b, _)| matches!(b.verdict, BudgetVerdict::Proved { .. }))
            .count()
    }

    pub fn termination_proved_count(&self) -> usize {
        self.contracts
            .obligations
            .iter()
            .filter(|o| {
                o.kind == ObligationKind::Termination
                    && matches!(o.result, ProofResult::Proved)
            })
            .count()
    }

    pub fn has_failures(&self) -> bool {
        self.contracts.disproved_count() > 0
            || self
                .models
                .iter()
                .any(|m| !matches!(m.report.verdict, ModelVerdict::Proved { .. }))
            || self
                .properties
                .iter()
                .any(|p| matches!(p.verdict, PropertyVerdict::Failed { .. }))
            || self
                .budgets
                .iter()
                .any(|(b, _)| !matches!(b.verdict, BudgetVerdict::Proved { .. }))
    }

    pub fn to_diagnostics(&self) -> Vec<Diagnostic> {
        let mut diags = self.contracts.to_diagnostics();
        for m in &self.models {
            if let Some(d) = m.to_diagnostic() {
                diags.push(d);
            }
        }
        for p in &self.properties {
            if let Some(d) = p.to_diagnostic() {
                diags.push(d);
            }
        }
        for (b, span) in &self.budgets {
            match &b.verdict {
                BudgetVerdict::Proved { .. } => {}
                BudgetVerdict::Exceeded { reason, .. } => {
                    diags.push(Diagnostic::error(
                        "E612",
                        format!(
                            "Static budget '{}' on '{}' failed: {}",
                            b.resource, b.function_name, reason
                        ),
                        *span,
                    ));
                }
            }
        }
        diags
    }
}

/// IR that budget checks lowered and optimized, for a caller that needs the same IR next.
pub struct OptimizedIr {
    pub ir: IrProgram,
    pub report: OptimizationReport,
}

/// Runs all formal verification engines (contracts, models, properties, static budgets)
/// on a checked program.
pub fn verify_program(
    program: &CheckedProgram,
    options: &FormalVerifyOptions,
) -> FormalVerifyReport {
    verify_program_with_ir(program, options).0
}

/// `verify_program` that also returns the optimized IR when a declared budget required it.
pub fn verify_program_with_ir(
    program: &CheckedProgram,
    options: &FormalVerifyOptions,
) -> (FormalVerifyReport, Option<OptimizedIr>) {
    let models = verify_program_models(program);
    let properties = run_program_properties(program, &property_options(options));
    let (budgets, ir) = verify_budgets(program, options);
    let report = FormalVerifyReport {
        contracts: verify_program_contracts(program, &contract_options(options)),
        models,
        properties,
        budgets,
    };
    (report, ir)
}

/// `verify_program` that reuses proved functions and models and passed properties from `store`, and
/// adds new ones. Failures and undecided obligations always run again.
///
/// A reused model has no Mermaid diagram, and a reused obligation carries the span of its function.
pub fn verify_program_incremental(
    program: &CheckedProgram,
    options: &FormalVerifyOptions,
    store: &mut ClarityStore,
) -> FormalVerifyReport {
    let hashes = compute_transitive_hashes(program);
    let contract_options = contract_options(options);
    let property_options = property_options(options);
    let contract_key = format!(
        "obligations:solver={}:js_safe_int={}",
        options.solver.as_str(),
        options.check_js_safe_int
    );
    let property_key =
        property_options_key(&[options.seed], options.trials, options.replay.as_deref());

    let mut contracts = ContractVerifyReport::default();
    let mut models = Vec::new();
    let mut properties = Vec::new();
    for module in &program.modules {
        for func in &module.functions {
            let name = qualified_fn_key(&module.name, &func.name);
            let hash = &hashes.functions[&name];
            let reused = store
                .get_contract(&name, hash, &contract_key)
                .filter(|_| !options.emit_smtlib)
                .and_then(|verdict| decode_proved(verdict, module, func));
            if let Some(obligations) = reused {
                contracts.obligations.extend(obligations);
                continue;
            }
            let report = verify_single_function_contracts(program, module, func, &contract_options);
            if !report.obligations.is_empty()
                && report.proved_count() == report.obligations.len()
            {
                store.put_contract(&name, hash, &contract_key, encode_proved(&report));
            }
            contracts.obligations.extend(report.obligations);
        }
        for model in &module.models {
            let name = format!("{}::{}", module.name, model.name);
            let hash = &hashes.models[&name];
            if let Some(verdict) = store.get_model(&name, hash, MODEL_OPTIONS_KEY)
                && verdict.status == "proved"
            {
                models.push(ModelVerificationOutcome {
                    module_name: module.name.clone(),
                    model_name: model.name.clone(),
                    span: model.span,
                    report: ModelReport {
                        verdict: ModelVerdict::Proved {
                            stats: verdict.stats(),
                        },
                        mermaid: String::new(),
                    },
                });
                continue;
            }
            let outcome = verify_single_model(module, model);
            if let ModelVerdict::Proved { stats } = &outcome.report.verdict {
                let verdict = CachedModelVerdict::proved(stats);
                store.put_model(&name, hash, MODEL_OPTIONS_KEY, verdict);
            }
            models.push(outcome);
        }
        for property in &module.properties {
            let name = format!("{}::{}", module.name, property.name);
            let hash = &hashes.properties[&name];
            if let Some(verdict) = store.get_property(&name, hash, &property_key)
                && verdict.passed
            {
                properties.push(PropertyOutcome {
                    module_name: module.name.clone(),
                    property_name: property.name.clone(),
                    span: property.span,
                    verdict: PropertyVerdict::Passed {
                        trials: verdict.trials,
                        seed: verdict.seed,
                    },
                });
                continue;
            }
            let outcome = run_single_property(program, module, property, &property_options);
            if let PropertyVerdict::Passed { trials, seed } = outcome.verdict {
                let verdict = CachedPropertyVerdict::passed(trials, seed);
                store.put_property(&name, hash, &property_key, verdict);
            }
            properties.push(outcome);
        }
    }
    FormalVerifyReport {
        contracts,
        models,
        properties,
        budgets: verify_budgets(program, options).0,
    }
}

fn contract_options(options: &FormalVerifyOptions) -> ContractVerifyOptions {
    ContractVerifyOptions {
        solver: options.solver,
        emit_smtlib: options.emit_smtlib,
        check_js_safe_int: options.check_js_safe_int,
    }
}

fn property_options(options: &FormalVerifyOptions) -> PropertyRunOptions {
    PropertyRunOptions {
        default_seed: options.seed,
        default_trials: options.trials,
        replay: options.replay.clone(),
    }
}

/// Store line for one proved obligation: its kind label, a tab, and its description.
fn encode_proved(report: &ContractVerifyReport) -> CachedContractVerdict {
    CachedContractVerdict {
        proved: report.obligations.len(),
        disproved: 0,
        unknown: 0,
        summary_lines: report
            .obligations
            .iter()
            .map(|o| format!("{}\t{}", o.kind.label(), escape_field(&o.description)))
            .collect(),
    }
}

/// Returns `None` for an entry that does not describe every obligation, which means a cache miss.
fn decode_proved(
    verdict: &CachedContractVerdict,
    module: &CheckedModule,
    func: &CheckedFunction,
) -> Option<Vec<ProofObligation>> {
    if verdict.proved != verdict.summary_lines.len() {
        return None;
    }
    verdict
        .summary_lines
        .iter()
        .map(|line| {
            let (label, description) = line.split_once('\t')?;
            let kind = OBLIGATION_KINDS.into_iter().find(|kind| kind.label() == label)?;
            Some(ProofObligation {
                module_name: module.name.clone(),
                function_name: func.name.clone(),
                kind,
                description: unescape_field(description),
                span: func.span,
                result: ProofResult::Proved,
                smtlib2: None,
            })
        })
        .collect()
}

const OBLIGATION_KINDS: [ObligationKind; 10] = [
    ObligationKind::Postcondition,
    ObligationKind::ReturnRefinement,
    ObligationKind::CallPrecondition,
    ObligationKind::ParamRefinement,
    ObligationKind::RecordInvariant,
    ObligationKind::ProveStmt,
    ObligationKind::DivisionByZero,
    ObligationKind::SafeIntegerBounds,
    ObligationKind::LoopInvariant,
    ObligationKind::Termination,
];

/// Checks declared budgets. Lowers and optimizes the program only when it declares one.
fn verify_budgets(
    program: &CheckedProgram,
    options: &FormalVerifyOptions,
) -> (Vec<(BudgetCheckOutcome, Span)>, Option<OptimizedIr>) {
    let mut declared_budgets: BTreeMap<String, BudgetSpec> = BTreeMap::new();
    let mut budget_spans: BTreeMap<String, Span> = BTreeMap::new();
    for module in &program.modules {
        for func in &module.functions {
            if let Some(ref b) = func.budget {
                declared_budgets.insert(
                    func.name.clone(),
                    BudgetSpec {
                        max_allocs: b.max_allocs,
                        max_steps: b.max_steps,
                        max_stack_depth: b.max_stack,
                    },
                );
                budget_spans.insert(func.name.clone(), b.span);
            }
        }
    }
    if declared_budgets.is_empty() {
        return (Vec::new(), None);
    }
    let Ok(mut ir) = crate::ir::lower_program(program) else {
        return (Vec::new(), None);
    };
    let report = optimize_program(&mut ir, options.solver);
    let budgets = analyze_ir_profile(&ir, &report, &declared_budgets)
        .budget_outcomes
        .into_iter()
        .map(|c| {
            let span = budget_spans
                .get(&c.function_name)
                .copied()
                .unwrap_or_else(Span::dummy);
            (c, span)
        })
        .collect();
    (budgets, Some(OptimizedIr { ir, report }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::Target;

    const SOURCE: &str = r#"
record Span { low: Integer, high: Integer, invariant "ordered": low <= high }
pure function widen(n: Integer) returns Integer
    require n >= 0
    ensure result > n
    budget { max allocs: 0 }
{
    return n + 1
}
model Toggle {
    state { on: Boolean = false }
    always "ok": on or not on
    transition flip { set on to not on }
}
property "widen grows" trials 10 seed 1 for (n: Integer in 0..=9) { prove widen(n) > n }
function main() { print("{widen(1)}") }
"#;

    fn check(source: &str) -> CheckedProgram {
        crate::compile_source("incremental", source, &[Target::Rust])
            .unwrap_or_else(|(_, diags)| panic!("{diags:?}"))
            .1
    }

    /// Everything a report shows, except spans and diagrams of proved items.
    fn describe(report: &FormalVerifyReport) -> Vec<String> {
        let mut lines: Vec<String> = report
            .contracts
            .obligations
            .iter()
            .map(|o| {
                format!("{} {} {:?} {} {:?}", o.module_name, o.function_name, o.kind, o.description, o.result)
            })
            .collect();
        lines.extend(report.models.iter().map(|m| format!("{} {:?}", m.model_name, m.report.verdict)));
        lines.extend(report.properties.iter().map(|p| format!("{} {:?}", p.property_name, p.verdict)));
        lines.extend(report.budgets.iter().map(|(b, _)| format!("{b:?}")));
        lines
    }

    #[test]
    fn incremental_reports_match_full_reports_before_and_after_an_edit() {
        let dir = std::env::temp_dir().join(format!("clarity-incremental-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let mut store = ClarityStore::open(&dir).unwrap();
        let options = FormalVerifyOptions {
            solver: SolverMode::Builtin,
            ..Default::default()
        };
        let program = check(SOURCE);
        let full = describe(&verify_program(&program, &options));
        assert!(full.len() >= 4, "{full:?}");
        assert_eq!(describe(&verify_program_incremental(&program, &options, &mut store)), full);
        store.save().unwrap();
        let mut store = ClarityStore::open(&dir).unwrap();
        assert_eq!(store.entry_count(), 4, "widen, main, Toggle, and the property");
        assert_eq!(describe(&verify_program_incremental(&program, &options, &mut store)), full);

        let broken = check(&SOURCE.replace("return n + 1", "return n"));
        let report = verify_program_incremental(&broken, &options, &mut store);
        assert!(report.has_failures());
        assert_eq!(describe(&report), describe(&verify_program(&broken, &options)));
        let again = verify_program_incremental(&broken, &options, &mut store);
        assert_eq!(describe(&again), describe(&report), "a failure is never reused");
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn only_a_declared_budget_makes_verification_lower_the_program() {
        let options = FormalVerifyOptions::default();
        assert!(verify_program_with_ir(&check(SOURCE), &options).1.is_some());
        let plain = check(&SOURCE.replace("    budget { max allocs: 0 }\n", ""));
        assert!(verify_program_with_ir(&plain, &options).1.is_none());
    }
}
