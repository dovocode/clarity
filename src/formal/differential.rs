//! Proof-first differential equivalence prover and deterministic shrinking fuzzer.
//!
//! Surpasses Blood's `verify.compare` by attempting a full mathematical SMT equivalence proof
//! (`forall inputs. pre(inputs) => left(inputs) == right(inputs)`) via `dvc4` FIRST.
//! When SMT proves equivalence, zero sampling gaps remain. When SMT disproves or returns Unknown
//! (e.g., loops or heap values), Clarity falls back seamlessly to deterministic SplitMix64
//! differential testing with binary/delta shrinking and `clr1_diff_...` replay tokens.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use crate::ast::{BinaryOp, StateCheckKind, UnaryOp};
use crate::formal::property::PropValue;
use crate::formal::smt::{
    Counterexample, CounterexampleValue, Formula, ProofResult, SolverMode, Term, VarSort,
    prove_valid, to_smtlib2,
};
use crate::types::{
    CallTarget, CheckedExpr, CheckedExprKind, CheckedFunction, CheckedFunctionBody, CheckedModule,
    CheckedProgram, CheckedStmt, CheckedStmtKind, Type,
};

#[derive(Debug, Clone)]
pub struct DiffOptions {
    pub solver: SolverMode,
    pub emit_smtlib: bool,
    pub seed: u64,
    pub trials: usize,
    pub replay: Option<String>,
}

impl Default for DiffOptions {
    fn default() -> Self {
        Self {
            solver: SolverMode::Auto,
            emit_smtlib: false,
            seed: 0,
            trials: 256,
            replay: None,
        }
    }
}

#[derive(Debug, Clone)]
pub enum DiffVerdict {
    /// Mathematically proved equivalent for ALL valid inputs by `dvc4` / SMT.
    ProvedEquivalent {
        solver: String,
        smtlib2: Option<String>,
    },
    /// No divergence found across `trials` deterministic inputs (SMT was inconclusive).
    PassedSampled {
        trials: usize,
        seed: u64,
        smt_reason: String,
    },
    /// Concrete counterexample found where `left` and `right` produce different results.
    Diverged {
        proof_method: String,
        original_inputs: BTreeMap<String, PropValue>,
        shrunk_inputs: BTreeMap<String, PropValue>,
        left_output: String,
        right_output: String,
        shrink_steps: usize,
        replay_token: String,
    },
    /// Functions cannot be compared (missing function or signature mismatch).
    Incompatible(String),
}

#[derive(Debug, Clone)]
pub struct DiffReport {
    pub left_fn: String,
    pub right_fn: String,
    pub verdict: DiffVerdict,
}

impl DiffReport {
    pub fn is_ok(&self) -> bool {
        matches!(
            self.verdict,
            DiffVerdict::ProvedEquivalent { .. } | DiffVerdict::PassedSampled { .. }
        )
    }

    pub fn format_summary(&self) -> String {
        match &self.verdict {
            DiffVerdict::ProvedEquivalent { solver, .. } => format!(
                "[PROVED EQUIVALENT] '{}' == '{}' for ALL valid inputs (solver: {})",
                self.left_fn, self.right_fn, solver
            ),
            DiffVerdict::PassedSampled {
                trials,
                seed,
                smt_reason,
            } => format!(
                "[PASSED SAMPLED] '{}' == '{}' across {} trials (seed {}; SMT: {})",
                self.left_fn, self.right_fn, trials, seed, smt_reason
            ),
            DiffVerdict::Diverged {
                proof_method,
                shrunk_inputs,
                left_output,
                right_output,
                shrink_steps,
                replay_token,
                ..
            } => {
                let inputs = shrunk_inputs
                    .iter()
                    .map(|(k, v)| format!("{k} = {v}"))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!(
                    "[DIVERGED via {}] '{}' ({}) != '{}' ({}) on [{}] (shrunk in {} step(s), replay: {})",
                    proof_method,
                    self.left_fn,
                    left_output,
                    self.right_fn,
                    right_output,
                    inputs,
                    shrink_steps,
                    replay_token
                )
            }
            DiffVerdict::Incompatible(msg) => format!(
                "[INCOMPATIBLE] '{}' vs '{}': {}",
                self.left_fn, self.right_fn, msg
            ),
        }
    }
}

fn find_function<'a>(
    program: &'a CheckedProgram,
    name: &str,
) -> Option<(&'a CheckedModule, &'a CheckedFunction)> {
    if let Some((mod_name, fn_name)) = name.split_once("::").or_else(|| name.split_once('.')) {
        for m in &program.modules {
            if m.name == mod_name
                && let Some(f) = m.functions.iter().find(|f| f.name == fn_name)
            {
                return Some((m, f));
            }
        }
    }
    for m in &program.modules {
        if let Some(f) = m.functions.iter().find(|f| f.name == name) {
            return Some((m, f));
        }
    }
    None
}

/// Compares two Clarity functions in `program` for functional equivalence:
/// 1. Attempts a mathematical SMT proof over all inputs.
/// 2. Falls back to deterministic differential testing + shrinking when needed.
pub fn compare_functions(
    program: &CheckedProgram,
    left_name: &str,
    right_name: &str,
    options: &DiffOptions,
) -> DiffReport {
    let Some((left_mod, left_fn)) = find_function(program, left_name) else {
        return DiffReport {
            left_fn: left_name.to_string(),
            right_fn: right_name.to_string(),
            verdict: DiffVerdict::Incompatible(format!("function '{left_name}' not found")),
        };
    };
    let Some((right_mod, right_fn)) = find_function(program, right_name) else {
        return DiffReport {
            left_fn: left_name.to_string(),
            right_fn: right_name.to_string(),
            verdict: DiffVerdict::Incompatible(format!("function '{right_name}' not found")),
        };
    };

    if left_fn.params.len() != right_fn.params.len() {
        return DiffReport {
            left_fn: left_name.to_string(),
            right_fn: right_name.to_string(),
            verdict: DiffVerdict::Incompatible(format!(
                "parameter count mismatch ({} vs {})",
                left_fn.params.len(),
                right_fn.params.len()
            )),
        };
    }
    for (idx, ((_, lt), (_, rt))) in left_fn.params.iter().zip(&right_fn.params).enumerate() {
        if lt != rt {
            return DiffReport {
                left_fn: left_name.to_string(),
                right_fn: right_name.to_string(),
                verdict: DiffVerdict::Incompatible(format!(
                    "parameter {idx} type mismatch ('{lt}' vs '{rt}')"
                )),
            };
        }
    }
    if left_fn.return_type != right_fn.return_type {
        return DiffReport {
            left_fn: left_name.to_string(),
            right_fn: right_name.to_string(),
            verdict: DiffVerdict::Incompatible(format!(
                "return type mismatch ('{}' vs '{}')",
                left_fn.return_type, right_fn.return_type
            )),
        };
    }

    // If explicit replay token was supplied, replay directly.
    if let Some(ref token) = options.replay {
        if let Some(inputs) = decode_diff_replay_token(token) {
            let verdict = verify_or_shrink_divergence(
                program,
                left_mod,
                left_fn,
                right_mod,
                right_fn,
                inputs,
                "replay",
            );
            return DiffReport {
                left_fn: left_name.to_string(),
                right_fn: right_name.to_string(),
                verdict,
            };
        }
    }

    // Phase 1: Attempt static SMT equivalence proof with dvc4.
    let smt_reason = match try_prove_smt_equivalence(program, left_fn, right_fn, options) {
        Ok((ProofResult::Proved, smtlib2)) => {
            return DiffReport {
                left_fn: left_name.to_string(),
                right_fn: right_name.to_string(),
                verdict: DiffVerdict::ProvedEquivalent {
                    solver: options.solver.as_str().to_string(),
                    smtlib2,
                },
            };
        }
        Ok((ProofResult::Disproved(ce), _)) => {
            let inputs = counterexample_to_inputs(left_fn, &ce);
            let verdict = verify_or_shrink_divergence(
                program,
                left_mod,
                left_fn,
                right_mod,
                right_fn,
                inputs,
                "dvc4-smt",
            );
            if matches!(verdict, DiffVerdict::Diverged { .. }) {
                return DiffReport {
                    left_fn: left_name.to_string(),
                    right_fn: right_name.to_string(),
                    verdict,
                };
            }
            "SMT counterexample did not reproduce concretely; falling back to sampling".to_string()
        }
        Ok((ProofResult::Unknown(reason), _)) => reason,
        Err(reason) => reason,
    };

    // Phase 2: Deterministic SplitMix64 differential testing + shrinking fallback.
    let mut rng = SplitMix64::new(options.seed);
    let trials = options.trials.max(1);
    for trial in 0..trials {
        let mut inputs = BTreeMap::new();
        for (idx, (pname, pty)) in left_fn.params.iter().enumerate() {
            let bounds = left_fn
                .param_refinements
                .get(idx)
                .and_then(|r| r.as_ref())
                .and_then(|r| r.int_bounds)
                .unwrap_or((-500, 500));
            let val = gen_value(pty, bounds, &mut rng, trial);
            inputs.insert(pname.clone(), val);
        }
        if !satisfies_requires(program, left_mod, left_fn, &inputs)
            || !satisfies_requires(program, right_mod, right_fn, &inputs)
        {
            continue;
        }
        let l_out = eval_function(program, left_mod, left_fn, &inputs, 0);
        let r_out = eval_function(program, right_mod, right_fn, &inputs, 0);
        if l_out != r_out {
            let verdict = verify_or_shrink_divergence(
                program,
                left_mod,
                left_fn,
                right_mod,
                right_fn,
                inputs,
                "differential-fuzzer",
            );
            return DiffReport {
                left_fn: left_name.to_string(),
                right_fn: right_name.to_string(),
                verdict,
            };
        }
    }

    DiffReport {
        left_fn: left_name.to_string(),
        right_fn: right_name.to_string(),
        verdict: DiffVerdict::PassedSampled {
            trials,
            seed: options.seed,
            smt_reason,
        },
    }
}

// ============================================================================
// Phase 1: Symbolic SMT Lowering for Straight-Line & Branching Functions
// ============================================================================

#[derive(Debug, Clone)]
enum SymExpr {
    Int(Term),
    Bool(Formula),
}

struct SymEnv {
    vars: BTreeMap<String, VarSort>,
    bindings: BTreeMap<String, SymExpr>,
    assumptions: Vec<Formula>,
}

fn try_prove_smt_equivalence(
    program: &CheckedProgram,
    left: &CheckedFunction,
    right: &CheckedFunction,
    options: &DiffOptions,
) -> Result<(ProofResult, Option<String>), String> {
    if !matches!(left.return_type, Type::Whole | Type::Flag) {
        return Err(format!(
            "SMT equivalence currently handles Integer/Boolean returns (found '{}')",
            left.return_type
        ));
    }
    if left
        .params
        .iter()
        .any(|(_, t)| !matches!(t, Type::Whole | Type::Flag))
    {
        return Err("SMT equivalence requires Integer/Boolean parameters".to_string());
    }

    let mut vars = BTreeMap::new();
    let mut left_bindings = BTreeMap::new();
    let mut right_bindings = BTreeMap::new();
    for (idx, ((lname, ty), (rname, _))) in left.params.iter().zip(&right.params).enumerate() {
        let canonical = format!("__arg_{idx}");
        match ty {
            Type::Whole => {
                vars.insert(canonical.clone(), VarSort::Int);
                left_bindings.insert(lname.clone(), SymExpr::Int(Term::Var(canonical.clone())));
                right_bindings.insert(rname.clone(), SymExpr::Int(Term::Var(canonical)));
            }
            Type::Flag => {
                vars.insert(canonical.clone(), VarSort::Bool);
                left_bindings.insert(lname.clone(), SymExpr::Bool(Formula::BoolVar(canonical.clone())));
                right_bindings.insert(rname.clone(), SymExpr::Bool(Formula::BoolVar(canonical)));
            }
            _ => unreachable!(),
        }
    }

    let mut assumptions = Vec::new();
    // Collect preconditions & parameter refinement intervals from both functions.
    for (f, bindings) in [(left, &left_bindings), (right, &right_bindings)] {
        for (idx, pref) in f.param_refinements.iter().enumerate() {
            if let Some(r) = pref
                && let Some((lo, hi)) = r.int_bounds
            {
                let v = Term::Var(format!("__arg_{idx}"));
                assumptions.push(Formula::Gte(v.clone(), Term::IntConst(lo as i128)));
                assumptions.push(Formula::Lte(v, Term::IntConst(hi as i128)));
            }
        }
        let env = SymEnv {
            vars: vars.clone(),
            bindings: bindings.clone(),
            assumptions: Vec::new(),
        };
        for req in &f.requires {
            if let Ok(SymExpr::Bool(formula)) = sym_eval_expr(program, &req.expr, &env, 0) {
                assumptions.push(formula);
            }
        }
    }

    let mut l_env = SymEnv {
        vars: vars.clone(),
        bindings: left_bindings,
        assumptions: assumptions.clone(),
    };
    let l_ret = sym_eval_fn_body(program, left, &mut l_env, 0)?;

    let mut r_env = SymEnv {
        vars: l_env.vars.clone(),
        bindings: right_bindings,
        assumptions: l_env.assumptions.clone(),
    };
    let r_ret = sym_eval_fn_body(program, right, &mut r_env, 0)?;

    let goal = match (l_ret, r_ret) {
        (SymExpr::Int(a), SymExpr::Int(b)) => Formula::Eq(a, b),
        (SymExpr::Bool(a), SymExpr::Bool(b)) => Formula::Iff(Box::new(a), Box::new(b)),
        _ => return Err("mismatched symbolic return sorts".to_string()),
    };

    let result = prove_valid(&r_env.assumptions, &goal, &r_env.vars, options.solver);
    let smtlib2 = if options.emit_smtlib {
        let mut parts = r_env.assumptions.clone();
        parts.push(Formula::Not(Box::new(goal)));
        Some(to_smtlib2(&Formula::And(parts), &r_env.vars))
    } else {
        None
    };
    Ok((result, smtlib2))
}

fn sym_eval_fn_body(
    program: &CheckedProgram,
    func: &CheckedFunction,
    env: &mut SymEnv,
    depth: usize,
) -> Result<SymExpr, String> {
    if depth > 6 {
        return Err("recursion depth exceeded in symbolic equivalence".to_string());
    }
    let stmts = match &func.body {
        CheckedFunctionBody::Portable(s) => s.as_slice(),
        CheckedFunctionBody::TargetSpecific(_) => {
            return Err("target-specific body requires sampling".to_string());
        }
    };
    sym_eval_stmts(program, stmts, env, depth)?
        .ok_or_else(|| "function does not return along symbolic path".to_string())
}

fn sym_eval_stmts(
    program: &CheckedProgram,
    stmts: &[CheckedStmt],
    env: &mut SymEnv,
    depth: usize,
) -> Result<Option<SymExpr>, String> {
    for stmt in stmts {
        match &stmt.kind {
            CheckedStmtKind::Let { name, value, .. } | CheckedStmtKind::Set { name, value } => {
                let v = sym_eval_expr(program, value, env, depth)?;
                env.bindings.insert(name.clone(), v);
            }
            CheckedStmtKind::Return(Some(expr)) => {
                return Ok(Some(sym_eval_expr(program, expr, env, depth)?));
            }
            CheckedStmtKind::If {
                condition,
                then_stmts,
                else_stmts,
            } => {
                let SymExpr::Bool(cond_f) = sym_eval_expr(program, condition, env, depth)? else {
                    return Err("non-boolean if condition".to_string());
                };
                let mut then_env = SymEnv {
                    vars: env.vars.clone(),
                    bindings: env.bindings.clone(),
                    assumptions: env.assumptions.clone(),
                };
                let then_ret = sym_eval_stmts(program, then_stmts, &mut then_env, depth)?;

                let mut else_env = SymEnv {
                    vars: then_env.vars.clone(),
                    bindings: env.bindings.clone(),
                    assumptions: env.assumptions.clone(),
                };
                let else_ret = if let Some(es) = else_stmts {
                    sym_eval_stmts(program, es, &mut else_env, depth)?
                } else {
                    None
                };

                env.vars = else_env.vars.clone();
                match (then_ret, else_ret) {
                    (Some(tr), Some(er)) => {
                        return Ok(Some(merge_sym(&cond_f, tr, er)?));
                    }
                    (Some(tr), None) => {
                        // Early-return in `then`; remaining statements run under `!cond`.
                        // Handle simple trailing return cleanly by evaluating rest on else_env.
                        let idx = stmts
                            .iter()
                            .position(|s| std::ptr::eq(s, stmt))
                            .unwrap_or(stmts.len());
                        if let Some(rest_ret) =
                            sym_eval_stmts(program, &stmts[idx + 1..], &mut else_env, depth)?
                        {
                            env.vars = else_env.vars;
                            return Ok(Some(merge_sym(&cond_f, tr, rest_ret)?));
                        }
                        return Err("partial return path in if".to_string());
                    }
                    (None, Some(er)) => {
                        let idx = stmts
                            .iter()
                            .position(|s| std::ptr::eq(s, stmt))
                            .unwrap_or(stmts.len());
                        if let Some(rest_ret) =
                            sym_eval_stmts(program, &stmts[idx + 1..], &mut then_env, depth)?
                        {
                            env.vars = then_env.vars;
                            return Ok(Some(merge_sym(&cond_f, rest_ret, er)?));
                        }
                        return Err("partial return path in else".to_string());
                    }
                    (None, None) => {
                        let keys: Vec<String> = env.bindings.keys().cloned().collect();
                        for k in keys {
                            if let (Some(tv), Some(ev)) =
                                (then_env.bindings.get(&k), else_env.bindings.get(&k))
                            {
                                env.bindings
                                    .insert(k, merge_sym(&cond_f, tv.clone(), ev.clone())?);
                            }
                        }
                    }
                }
            }
            CheckedStmtKind::Prove(_) => {}
            CheckedStmtKind::While { .. }
            | CheckedStmtKind::ForRange { .. }
            | CheckedStmtKind::ForEachList { .. } => {
                return Err("loops fall back to deterministic differential testing".to_string());
            }
            _ => {
                return Err(
                    "unsupported statement for SMT equivalence; falling back to sampling"
                        .to_string(),
                );
            }
        }
    }
    Ok(None)
}

fn merge_sym(cond: &Formula, then_v: SymExpr, else_v: SymExpr) -> Result<SymExpr, String> {
    match (then_v, else_v) {
        (SymExpr::Int(a), SymExpr::Int(b)) => Ok(SymExpr::Int(Term::Ite(
            Box::new(cond.clone()),
            Box::new(a),
            Box::new(b),
        ))),
        (SymExpr::Bool(a), SymExpr::Bool(b)) => Ok(SymExpr::Bool(Formula::Or(vec![
            Formula::And(vec![cond.clone(), a]),
            Formula::And(vec![Formula::Not(Box::new(cond.clone())), b]),
        ]))),
        _ => Err("incompatible symbolic branch types".to_string()),
    }
}

fn sym_eval_expr(
    program: &CheckedProgram,
    expr: &CheckedExpr,
    env: &SymEnv,
    depth: usize,
) -> Result<SymExpr, String> {
    match &expr.kind {
        CheckedExprKind::IntLit(n) => Ok(SymExpr::Int(Term::IntConst(*n as i128))),
        CheckedExprKind::BoolLit(b) => {
            Ok(SymExpr::Bool(if *b { Formula::True } else { Formula::False }))
        }
        CheckedExprKind::LocalVar(name) => env
            .bindings
            .get(name)
            .cloned()
            .ok_or_else(|| format!("unbound symbolic var '{name}'")),
        CheckedExprKind::Unary { op, expr: inner } => {
            match (op, sym_eval_expr(program, inner, env, depth)?) {
                (UnaryOp::Neg, SymExpr::Int(t)) => Ok(SymExpr::Int(Term::Neg(Box::new(t)))),
                (UnaryOp::Not, SymExpr::Bool(f)) => Ok(SymExpr::Bool(Formula::Not(Box::new(f)))),
                _ => Err("unsupported unary op".to_string()),
            }
        }
        CheckedExprKind::Binary { op, left, right } => {
            let lv = sym_eval_expr(program, left, env, depth)?;
            let rv = sym_eval_expr(program, right, env, depth)?;
            match (op, lv, rv) {
                (BinaryOp::Add, SymExpr::Int(a), SymExpr::Int(b)) => {
                    Ok(SymExpr::Int(Term::Add(Box::new(a), Box::new(b))))
                }
                (BinaryOp::Sub, SymExpr::Int(a), SymExpr::Int(b)) => {
                    Ok(SymExpr::Int(Term::Sub(Box::new(a), Box::new(b))))
                }
                (BinaryOp::Mul, SymExpr::Int(a), SymExpr::Int(b)) => {
                    Ok(SymExpr::Int(Term::Mul(Box::new(a), Box::new(b))))
                }
                (BinaryOp::Div, SymExpr::Int(a), SymExpr::Int(b)) => {
                    Ok(SymExpr::Int(Term::Div(Box::new(a), Box::new(b))))
                }
                (BinaryOp::Mod, SymExpr::Int(a), SymExpr::Int(b)) => {
                    Ok(SymExpr::Int(Term::Mod(Box::new(a), Box::new(b))))
                }
                (BinaryOp::Eq, SymExpr::Int(a), SymExpr::Int(b)) => Ok(SymExpr::Bool(Formula::Eq(a, b))),
                (BinaryOp::Neq, SymExpr::Int(a), SymExpr::Int(b)) => {
                    Ok(SymExpr::Bool(Formula::Neq(a, b)))
                }
                (BinaryOp::Lt, SymExpr::Int(a), SymExpr::Int(b)) => Ok(SymExpr::Bool(Formula::Lt(a, b))),
                (BinaryOp::Lte, SymExpr::Int(a), SymExpr::Int(b)) => {
                    Ok(SymExpr::Bool(Formula::Lte(a, b)))
                }
                (BinaryOp::Gt, SymExpr::Int(a), SymExpr::Int(b)) => Ok(SymExpr::Bool(Formula::Gt(a, b))),
                (BinaryOp::Gte, SymExpr::Int(a), SymExpr::Int(b)) => {
                    Ok(SymExpr::Bool(Formula::Gte(a, b)))
                }
                (BinaryOp::And, SymExpr::Bool(a), SymExpr::Bool(b)) => {
                    Ok(SymExpr::Bool(Formula::And(vec![a, b])))
                }
                (BinaryOp::Or, SymExpr::Bool(a), SymExpr::Bool(b)) => {
                    Ok(SymExpr::Bool(Formula::Or(vec![a, b])))
                }
                (BinaryOp::Eq, SymExpr::Bool(a), SymExpr::Bool(b)) => {
                    Ok(SymExpr::Bool(Formula::Iff(Box::new(a), Box::new(b))))
                }
                (BinaryOp::Neq, SymExpr::Bool(a), SymExpr::Bool(b)) => Ok(SymExpr::Bool(
                    Formula::Not(Box::new(Formula::Iff(Box::new(a), Box::new(b)))),
                )),
                _ => Err("unsupported binary op in SMT equivalence".to_string()),
            }
        }
        CheckedExprKind::Between {
            value,
            low,
            high,
            negated,
        } => {
            let SymExpr::Int(v) = sym_eval_expr(program, value, env, depth)? else {
                return Err("non-int between".to_string());
            };
            let SymExpr::Int(lo) = sym_eval_expr(program, low, env, depth)? else {
                return Err("non-int between low".to_string());
            };
            let SymExpr::Int(hi) = sym_eval_expr(program, high, env, depth)? else {
                return Err("non-int between high".to_string());
            };
            let f = Formula::And(vec![Formula::Gte(v.clone(), lo), Formula::Lte(v, hi)]);
            Ok(SymExpr::Bool(if *negated {
                Formula::Not(Box::new(f))
            } else {
                f
            }))
        }
        CheckedExprKind::Clamp { value, low, high } => {
            let SymExpr::Int(v) = sym_eval_expr(program, value, env, depth)? else {
                return Err("non-int clamp".to_string());
            };
            let SymExpr::Int(lo) = sym_eval_expr(program, low, env, depth)? else {
                return Err("non-int clamp low".to_string());
            };
            let SymExpr::Int(hi) = sym_eval_expr(program, high, env, depth)? else {
                return Err("non-int clamp high".to_string());
            };
            Ok(SymExpr::Int(Term::Clamp {
                value: Box::new(v),
                low: Box::new(lo),
                high: Box::new(hi),
            }))
        }
        CheckedExprKind::Percent {
            value,
            rate,
            subtract,
        } => {
            let SymExpr::Int(v) = sym_eval_expr(program, value, env, depth)? else {
                return Err("non-int percent".to_string());
            };
            let SymExpr::Int(r) = sym_eval_expr(program, rate, env, depth)? else {
                return Err("non-int percent rate".to_string());
            };
            Ok(SymExpr::Int(Term::PercentRound {
                value: Box::new(v),
                rate: Box::new(r),
                subtract: *subtract,
            }))
        }
        CheckedExprKind::IfExpr {
            condition,
            then_expr,
            else_expr,
        } => {
            let SymExpr::Bool(c) = sym_eval_expr(program, condition, env, depth)? else {
                return Err("non-bool if expr".to_string());
            };
            let tv = sym_eval_expr(program, then_expr, env, depth)?;
            let ev = sym_eval_expr(program, else_expr, env, depth)?;
            merge_sym(&c, tv, ev)
        }
        CheckedExprKind::Call {
            callee: CallTarget::ModuleFunc { module_id, name },
            args,
        } => {
            let target_mod = program
                .modules
                .get(*module_id)
                .ok_or_else(|| "missing callee module".to_string())?;
            let callee = target_mod
                .functions
                .iter()
                .find(|f| f.name == *name)
                .ok_or_else(|| format!("missing callee '{name}'"))?;
            let mut sub_bindings = BTreeMap::new();
            for ((pname, _), arg) in callee.params.iter().zip(args) {
                sub_bindings.insert(pname.clone(), sym_eval_expr(program, arg, env, depth)?);
            }
            let mut sub_env = SymEnv {
                vars: env.vars.clone(),
                bindings: sub_bindings,
                assumptions: env.assumptions.clone(),
            };
            sym_eval_fn_body(program, callee, &mut sub_env, depth + 1)
        }
        _ => Err("unsupported expression for SMT equivalence".to_string()),
    }
}

fn counterexample_to_inputs(
    func: &CheckedFunction,
    ce: &Counterexample,
) -> BTreeMap<String, PropValue> {
    let mut out = BTreeMap::new();
    for (idx, (pname, pty)) in func.params.iter().enumerate() {
        let key = format!("__arg_{idx}");
        let val = match (pty, ce.values.get(&key)) {
            (Type::Whole, Some(CounterexampleValue::Int(n))) => {
                PropValue::Int((*n).clamp(i64::MIN as i128, i64::MAX as i128) as i64)
            }
            (Type::Flag, Some(CounterexampleValue::Bool(b))) => PropValue::Bool(*b),
            (Type::Whole, _) => PropValue::Int(0),
            (Type::Flag, _) => PropValue::Bool(false),
            _ => PropValue::Nothing,
        };
        out.insert(pname.clone(), val);
    }
    out
}

// ============================================================================
// Phase 2: Concrete Interpreter, Shrinking, and Replay Tokens
// ============================================================================

#[derive(Debug, Clone)]
struct SplitMix64(u64);

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self(seed.wrapping_add(0x9e37_79b9_7f4a_7c15))
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn range_i64(&mut self, lo: i64, hi: i64) -> i64 {
        if hi <= lo {
            return lo;
        }
        let span = (hi as i128 - lo as i128 + 1) as u128;
        (lo as i128 + (self.next_u64() as u128 % span) as i128) as i64
    }
}

fn gen_value(ty: &Type, bounds: (i64, i64), rng: &mut SplitMix64, trial: usize) -> PropValue {
    match ty {
        Type::Whole => {
            let (lo, hi) = bounds;
            let probes = [0, 1, -1, lo, hi, 2, -2, 10, 100];
            if let Some(&p) = probes.get(trial)
                && (lo..=hi).contains(&p)
            {
                return PropValue::Int(p);
            }
            PropValue::Int(rng.range_i64(lo, hi))
        }
        Type::Flag => PropValue::Bool(match trial {
            0 => false,
            1 => true,
            _ => rng.next_u64() & 1 == 1,
        }),
        Type::Text => {
            let probes = ["", "a", "clarity", "0", "hello world"];
            if let Some(&s) = probes.get(trial) {
                return PropValue::Text(s.to_string());
            }
            let len = (rng.next_u64() % 12) as usize;
            let s: String = (0..len)
                .map(|_| (b'a' + (rng.next_u64() % 26) as u8) as char)
                .collect();
            PropValue::Text(s)
        }
        Type::List(elem) => {
            let len = if trial == 0 {
                0
            } else {
                (rng.next_u64() % 8) as usize
            };
            let elems = (0..len)
                .map(|i| gen_value(elem, (-50, 50), rng, trial + i))
                .collect();
            PropValue::List(elems)
        }
        _ => PropValue::Nothing,
    }
}

fn satisfies_requires(
    program: &CheckedProgram,
    module: &CheckedModule,
    func: &CheckedFunction,
    inputs: &BTreeMap<String, PropValue>,
) -> bool {
    let mut env = inputs.clone();
    for (idx, pref) in func.param_refinements.iter().enumerate() {
        if let Some(r) = pref
            && let Some((lo, hi)) = r.int_bounds
            && let Some((pname, _)) = func.params.get(idx)
            && let Some(PropValue::Int(n)) = env.get(pname)
            && !(*n >= lo && *n <= hi)
        {
            return false;
        }
    }
    for req in &func.requires {
        if !matches!(
            eval_expr(program, module, &req.expr, &mut env, 0),
            Ok(PropValue::Bool(true))
        ) {
            return false;
        }
    }
    true
}

fn verify_or_shrink_divergence(
    program: &CheckedProgram,
    left_mod: &CheckedModule,
    left_fn: &CheckedFunction,
    right_mod: &CheckedModule,
    right_fn: &CheckedFunction,
    original_inputs: BTreeMap<String, PropValue>,
    proof_method: &str,
) -> DiffVerdict {
    let map_right = |ins: &BTreeMap<String, PropValue>| -> BTreeMap<String, PropValue> {
        let mut r = BTreeMap::new();
        for ((ln, _), (rn, _)) in left_fn.params.iter().zip(&right_fn.params) {
            if let Some(v) = ins.get(ln) {
                r.insert(rn.clone(), v.clone());
            }
        }
        r
    };

    let diverges = |ins: &BTreeMap<String, PropValue>| -> Option<(String, String)> {
        let r_ins = map_right(ins);
        if !satisfies_requires(program, left_mod, left_fn, ins)
            || !satisfies_requires(program, right_mod, right_fn, &r_ins)
        {
            return None;
        }
        let l = eval_function(program, left_mod, left_fn, ins, 0);
        let r = eval_function(program, right_mod, right_fn, &r_ins, 0);
        if l != r {
            Some((format_eval_result(&l), format_eval_result(&r)))
        } else {
            None
        }
    };

    let Some((mut left_out, mut right_out)) = diverges(&original_inputs) else {
        return DiffVerdict::PassedSampled {
            trials: 1,
            seed: 0,
            smt_reason: "candidate inputs produced identical concrete output".to_string(),
        };
    };

    let mut shrunk = original_inputs.clone();
    let mut shrink_steps = 0usize;
    let keys: Vec<String> = shrunk.keys().cloned().collect();
    for _round in 0..32 {
        let mut improved = false;
        for k in &keys {
            let cur = shrunk[k].clone();
            for cand in shrink_candidates(&cur) {
                let mut next = shrunk.clone();
                next.insert(k.clone(), cand);
                if let Some((lo, ro)) = diverges(&next) {
                    shrunk = next;
                    left_out = lo;
                    right_out = ro;
                    shrink_steps += 1;
                    improved = true;
                    break;
                }
            }
        }
        if !improved {
            break;
        }
    }

    let replay_token = encode_diff_replay_token(&shrunk);
    DiffVerdict::Diverged {
        proof_method: proof_method.to_string(),
        original_inputs,
        shrunk_inputs: shrunk,
        left_output: left_out,
        right_output: right_out,
        shrink_steps,
        replay_token,
    }
}

fn shrink_candidates(v: &PropValue) -> Vec<PropValue> {
    match v {
        PropValue::Int(n) => {
            if *n == 0 {
                return Vec::new();
            }
            let mut out = vec![PropValue::Int(0)];
            if *n < 0 {
                out.push(PropValue::Int(n.saturating_neg()));
            }
            let half = *n / 2;
            if half != 0 && half != *n {
                out.push(PropValue::Int(half));
            }
            let toward_zero = if *n > 0 { *n - 1 } else { *n + 1 };
            if toward_zero != 0 && toward_zero != half {
                out.push(PropValue::Int(toward_zero));
            }
            out
        }
        PropValue::Bool(true) => vec![PropValue::Bool(false)],
        PropValue::Text(s) => {
            if s.is_empty() {
                Vec::new()
            } else {
                vec![PropValue::Text(String::new()), PropValue::Text(s[..s.len() - 1].to_string())]
            }
        }
        PropValue::List(xs) => {
            if xs.is_empty() {
                Vec::new()
            } else {
                let mut out = vec![PropValue::List(Vec::new())];
                if xs.len() > 1 {
                    out.push(PropValue::List(xs[..xs.len() / 2].to_vec()));
                    out.push(PropValue::List(xs[..xs.len() - 1].to_vec()));
                }
                out
            }
        }
        _ => Vec::new(),
    }
}

pub fn encode_diff_replay_token(inputs: &BTreeMap<String, PropValue>) -> String {
    let mut out = String::from("clr1_diff_");
    for (idx, (k, v)) in inputs.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        match v {
            PropValue::Int(n) => {
                let _ = write!(out, "{k}:i:{n}");
            }
            PropValue::Bool(b) => {
                let _ = write!(out, "{k}:b:{}", u8::from(*b));
            }
            PropValue::Text(s) => {
                let _ = write!(out, "{k}:s:");
                for byte in s.as_bytes() {
                    let _ = write!(out, "{byte:02x}");
                }
            }
            _ => {
                let _ = write!(out, "{k}:n:0");
            }
        }
    }
    out
}

pub fn decode_diff_replay_token(token: &str) -> Option<BTreeMap<String, PropValue>> {
    let rest = token.strip_prefix("clr1_diff_")?;
    let mut map = BTreeMap::new();
    if rest.is_empty() {
        return Some(map);
    }
    for item in rest.split(',') {
        let mut parts = item.splitn(3, ':');
        let key = parts.next()?.to_string();
        let kind = parts.next()?;
        let payload = parts.next()?;
        let val = match kind {
            "i" => PropValue::Int(payload.parse::<i64>().ok()?),
            "b" => PropValue::Bool(payload == "1"),
            "s" => {
                let bytes: Vec<u8> = (0..payload.len())
                    .step_by(2)
                    .map(|i| u8::from_str_radix(payload.get(i..i + 2)?, 16).ok())
                    .collect::<Option<Vec<u8>>>()?;
                PropValue::Text(String::from_utf8(bytes).ok()?)
            }
            "n" => PropValue::Nothing,
            _ => return None,
        };
        map.insert(key, val);
    }
    Some(map)
}

fn format_eval_result(res: &Result<PropValue, String>) -> String {
    match res {
        Ok(v) => v.to_string(),
        Err(e) => format!("trap({e})"),
    }
}

enum Flow {
    Continue,
    Return(PropValue),
    Break,
    Skip,
}

fn eval_function(
    program: &CheckedProgram,
    module: &CheckedModule,
    func: &CheckedFunction,
    inputs: &BTreeMap<String, PropValue>,
    depth: usize,
) -> Result<PropValue, String> {
    if depth > 64 {
        return Err("recursion limit".to_string());
    }
    let stmts = match &func.body {
        CheckedFunctionBody::Portable(s) => s.as_slice(),
        CheckedFunctionBody::TargetSpecific(m) => m
            .get(&crate::ast::Target::Rust)
            .or_else(|| m.values().next())
            .map(Vec::as_slice)
            .unwrap_or(&[]),
    };
    let mut env = inputs.clone();
    let mut steps = 0usize;
    match eval_stmts(program, module, stmts, &mut env, depth, &mut steps)? {
        Flow::Return(v) => Ok(v),
        _ => Ok(PropValue::Nothing),
    }
}

fn eval_stmts(
    program: &CheckedProgram,
    module: &CheckedModule,
    stmts: &[CheckedStmt],
    env: &mut BTreeMap<String, PropValue>,
    depth: usize,
    steps: &mut usize,
) -> Result<Flow, String> {
    for stmt in stmts {
        *steps += 1;
        if *steps > 50_000 {
            return Err("step limit".to_string());
        }
        match &stmt.kind {
            CheckedStmtKind::Let { name, value, .. } | CheckedStmtKind::Set { name, value } => {
                let v = eval_expr(program, module, value, env, depth)?;
                env.insert(name.clone(), v);
            }
            CheckedStmtKind::Return(Some(e)) => {
                return Ok(Flow::Return(eval_expr(program, module, e, env, depth)?));
            }
            CheckedStmtKind::Return(None) => return Ok(Flow::Return(PropValue::Nothing)),
            CheckedStmtKind::Stop => return Ok(Flow::Break),
            CheckedStmtKind::Skip => return Ok(Flow::Skip),
            CheckedStmtKind::If {
                condition,
                then_stmts,
                else_stmts,
            } => {
                let cond = eval_expr(program, module, condition, env, depth)?;
                let branch = if cond == PropValue::Bool(true) {
                    Some(then_stmts.as_slice())
                } else {
                    else_stmts.as_deref()
                };
                if let Some(b) = branch {
                    match eval_stmts(program, module, b, env, depth, steps)? {
                        Flow::Continue => {}
                        other => return Ok(other),
                    }
                }
            }
            CheckedStmtKind::While {
                condition, body, ..
            } => {
                while eval_expr(program, module, condition, env, depth)? == PropValue::Bool(true) {
                    match eval_stmts(program, module, body, env, depth, steps)? {
                        Flow::Continue | Flow::Skip => {}
                        Flow::Break => break,
                        Flow::Return(v) => return Ok(Flow::Return(v)),
                    }
                }
            }
            CheckedStmtKind::ForRange {
                var,
                start,
                end,
                inclusive,
                body,
                ..
            } => {
                let PropValue::Int(s) = eval_expr(program, module, start, env, depth)? else {
                    return Err("range start not int".to_string());
                };
                let PropValue::Int(e) = eval_expr(program, module, end, env, depth)? else {
                    return Err("range end not int".to_string());
                };
                let mut i = s;
                while if *inclusive { i <= e } else { i < e } {
                    env.insert(var.clone(), PropValue::Int(i));
                    match eval_stmts(program, module, body, env, depth, steps)? {
                        Flow::Continue | Flow::Skip => {}
                        Flow::Break => break,
                        Flow::Return(v) => return Ok(Flow::Return(v)),
                    }
                    i = i.wrapping_add(1);
                }
            }
            CheckedStmtKind::Append { target, value, .. } => {
                let v = eval_expr(program, module, value, env, depth)?;
                if let Some(PropValue::List(xs)) = env.get_mut(target) {
                    xs.push(v);
                }
            }
            CheckedStmtKind::Expr(e)
            | CheckedStmtKind::Discard(e)
            | CheckedStmtKind::Consume(e) => {
                let _ = eval_expr(program, module, e, env, depth)?;
            }
            CheckedStmtKind::Prove(e) => {
                if eval_expr(program, module, e, env, depth)? != PropValue::Bool(true) {
                    return Err("prove assertion failed".to_string());
                }
            }
            _ => {}
        }
    }
    Ok(Flow::Continue)
}

fn eval_expr(
    program: &CheckedProgram,
    module: &CheckedModule,
    expr: &CheckedExpr,
    env: &mut BTreeMap<String, PropValue>,
    depth: usize,
) -> Result<PropValue, String> {
    match &expr.kind {
        CheckedExprKind::IntLit(n) => Ok(PropValue::Int(*n)),
        CheckedExprKind::BoolLit(b) => Ok(PropValue::Bool(*b)),
        CheckedExprKind::StringLit(s) => Ok(PropValue::Text(s.clone())),
        CheckedExprKind::NoneLit => Ok(PropValue::None),
        CheckedExprKind::LocalVar(n) => env
            .get(n)
            .cloned()
            .ok_or_else(|| format!("unbound local '{n}'")),
        CheckedExprKind::ListLit(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(eval_expr(program, module, item, env, depth)?);
            }
            Ok(PropValue::List(out))
        }
        CheckedExprKind::LengthOf(inner) => match eval_expr(program, module, inner, env, depth)? {
            PropValue::List(xs) => Ok(PropValue::Int(xs.len() as i64)),
            PropValue::Text(s) => Ok(PropValue::Int(s.len() as i64)),
            _ => Err("length of non-collection".to_string()),
        },
        CheckedExprKind::Unary { op, expr: inner } => {
            match (op, eval_expr(program, module, inner, env, depth)?) {
                (UnaryOp::Neg, PropValue::Int(n)) => Ok(PropValue::Int(n.wrapping_neg())),
                (UnaryOp::Not, PropValue::Bool(b)) => Ok(PropValue::Bool(!b)),
                _ => Err("invalid unary op".to_string()),
            }
        }
        CheckedExprKind::Binary { op, left, right } => {
            if *op == BinaryOp::And {
                let l = eval_expr(program, module, left, env, depth)?;
                return if l == PropValue::Bool(false) {
                    Ok(PropValue::Bool(false))
                } else {
                    eval_expr(program, module, right, env, depth)
                };
            }
            if *op == BinaryOp::Or {
                let l = eval_expr(program, module, left, env, depth)?;
                return if l == PropValue::Bool(true) {
                    Ok(PropValue::Bool(true))
                } else {
                    eval_expr(program, module, right, env, depth)
                };
            }
            let l = eval_expr(program, module, left, env, depth)?;
            let r = eval_expr(program, module, right, env, depth)?;
            match (op, l, r) {
                (BinaryOp::Add, PropValue::Int(a), PropValue::Int(b)) => {
                    Ok(PropValue::Int(a.wrapping_add(b)))
                }
                (BinaryOp::Sub, PropValue::Int(a), PropValue::Int(b)) => {
                    Ok(PropValue::Int(a.wrapping_sub(b)))
                }
                (BinaryOp::Mul, PropValue::Int(a), PropValue::Int(b)) => {
                    Ok(PropValue::Int(a.wrapping_mul(b)))
                }
                (BinaryOp::Div, PropValue::Int(a), PropValue::Int(b)) => {
                    if b == 0 {
                        Err("division by zero".to_string())
                    } else {
                        Ok(PropValue::Int(a.wrapping_div(b)))
                    }
                }
                (BinaryOp::Mod, PropValue::Int(a), PropValue::Int(b)) => {
                    if b == 0 {
                        Err("modulo by zero".to_string())
                    } else {
                        Ok(PropValue::Int(a.wrapping_rem(b)))
                    }
                }
                (BinaryOp::Eq, a, b) => Ok(PropValue::Bool(a == b)),
                (BinaryOp::Neq, a, b) => Ok(PropValue::Bool(a != b)),
                (BinaryOp::Lt, PropValue::Int(a), PropValue::Int(b)) => Ok(PropValue::Bool(a < b)),
                (BinaryOp::Lte, PropValue::Int(a), PropValue::Int(b)) => Ok(PropValue::Bool(a <= b)),
                (BinaryOp::Gt, PropValue::Int(a), PropValue::Int(b)) => Ok(PropValue::Bool(a > b)),
                (BinaryOp::Gte, PropValue::Int(a), PropValue::Int(b)) => Ok(PropValue::Bool(a >= b)),
                _ => Err("unsupported binary op".to_string()),
            }
        }
        CheckedExprKind::Between {
            value,
            low,
            high,
            negated,
        } => {
            let PropValue::Int(v) = eval_expr(program, module, value, env, depth)? else {
                return Err("between non-int".to_string());
            };
            let PropValue::Int(lo) = eval_expr(program, module, low, env, depth)? else {
                return Err("between low non-int".to_string());
            };
            let PropValue::Int(hi) = eval_expr(program, module, high, env, depth)? else {
                return Err("between high non-int".to_string());
            };
            let in_range = v >= lo && v <= hi;
            Ok(PropValue::Bool(if *negated { !in_range } else { in_range }))
        }
        CheckedExprKind::Clamp { value, low, high } => {
            let PropValue::Int(v) = eval_expr(program, module, value, env, depth)? else {
                return Err("clamp non-int".to_string());
            };
            let PropValue::Int(lo) = eval_expr(program, module, low, env, depth)? else {
                return Err("clamp low".to_string());
            };
            let PropValue::Int(hi) = eval_expr(program, module, high, env, depth)? else {
                return Err("clamp high".to_string());
            };
            Ok(PropValue::Int(v.max(lo).min(hi)))
        }
        CheckedExprKind::Percent {
            value,
            rate,
            subtract,
        } => {
            let PropValue::Int(v) = eval_expr(program, module, value, env, depth)? else {
                return Err("percent non-int".to_string());
            };
            let PropValue::Int(r) = eval_expr(program, module, rate, env, depth)? else {
                return Err("percent rate".to_string());
            };
            let mult = if *subtract { 100i128 - r as i128 } else { 100i128 + r as i128 };
            let num = (v as i128) * mult + 50;
            Ok(PropValue::Int(num.div_euclid(100) as i64))
        }
        CheckedExprKind::IfExpr {
            condition,
            then_expr,
            else_expr,
        } => {
            if eval_expr(program, module, condition, env, depth)? == PropValue::Bool(true) {
                eval_expr(program, module, then_expr, env, depth)
            } else {
                eval_expr(program, module, else_expr, env, depth)
            }
        }
        CheckedExprKind::StateCheck { expr: inner, check } => {
            let v = eval_expr(program, module, inner, env, depth)?;
            let b = match (check, v) {
                (StateCheckKind::IsSome, PropValue::Some(_)) => true,
                (StateCheckKind::IsNone, PropValue::None) => true,
                (StateCheckKind::IsOk, PropValue::Ok(_)) => true,
                (StateCheckKind::IsError, PropValue::Err(_)) => true,
                _ => false,
            };
            Ok(PropValue::Bool(b))
        }
        CheckedExprKind::Call {
            callee: CallTarget::ModuleFunc { module_id, name },
            args,
        } => {
            let target_mod = &program.modules[*module_id];
            let callee = target_mod
                .functions
                .iter()
                .find(|f| f.name == *name)
                .ok_or_else(|| format!("unknown function '{name}'"))?;
            let mut sub = BTreeMap::new();
            for ((pname, _), arg) in callee.params.iter().zip(args) {
                sub.insert(pname.clone(), eval_expr(program, module, arg, env, depth)?);
            }
            eval_function(program, target_mod, callee, &sub, depth + 1)
        }
        _ => Err("unsupported expression in differential evaluator".to_string()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::Target;

    #[test]
    fn smt_proves_algebraically_different_functions_equivalent() {
        let src = r#"
pure function specClamp(x: Integer) returns Integer {
    if x < 0 {
        return 0
    }
    if x > 100 {
        return 100
    }
    return x
}

pure function fastClamp(v: Integer) returns Integer {
    return clamp v between 0 and 100
}
"#;
        let (_, program) = crate::compile_source("diff_eq.clarity", src, &[Target::Rust]).unwrap();
        let report = compare_functions(&program, "specClamp", "fastClamp", &DiffOptions::default());
        assert!(
            matches!(report.verdict, DiffVerdict::ProvedEquivalent { .. }),
            "expected mathematical SMT equivalence proof, got {}",
            report.format_summary()
        );
    }

    #[test]
    fn smt_disproves_and_shrinks_off_by_one_bug_with_replay() {
        let src = r#"
pure function specClamp(x: Integer) returns Integer {
    return clamp x between 0 and 100
}

pure function buggyClamp(x: Integer) returns Integer {
    if x < 0 {
        return 0
    }
    if x >= 100 {
        return 99
    }
    return x
}
"#;
        let (_, program) =
            crate::compile_source("diff_bug.clarity", src, &[Target::Rust]).unwrap();
        let report =
            compare_functions(&program, "specClamp", "buggyClamp", &DiffOptions::default());
        match &report.verdict {
            DiffVerdict::Diverged {
                shrunk_inputs,
                left_output,
                right_output,
                replay_token,
                ..
            } => {
                assert_eq!(shrunk_inputs.get("x"), Some(&PropValue::Int(100)));
                assert_eq!(left_output, "100");
                assert_eq!(right_output, "99");
                assert!(replay_token.starts_with("clr1_diff_"));
                // Replay token deterministically reproduces exact divergence.
                let replay_opts = DiffOptions {
                    replay: Some(replay_token.clone()),
                    ..DiffOptions::default()
                };
                let replayed = compare_functions(&program, "specClamp", "buggyClamp", &replay_opts);
                assert!(matches!(replayed.verdict, DiffVerdict::Diverged { .. }));
            }
            other => panic!("expected Diverged, got {other:?}"),
        }
    }

    #[test]
    fn loop_functions_fall_back_to_shrinking_differential_testing() {
        let src = r#"
pure function sumLoop(n: Integer) returns Integer
    require n >= 0 and n <= 50
{
    var acc = 0
    var i = 1
    while i <= n {
        set acc to acc + i
        set i to i + 1
    }
    return acc
}

pure function sumClosed(n: Integer) returns Integer
    require n >= 0 and n <= 50
{
    return (n * (n + 1)) / 2
}

pure function sumBuggy(n: Integer) returns Integer
    require n >= 0 and n <= 50
{
    if n > 10 {
        return (n * (n + 1)) / 2 + 1
    }
    return (n * (n + 1)) / 2
}
"#;
        let (_, program) =
            crate::compile_source("diff_loop.clarity", src, &[Target::Rust]).unwrap();
        let ok_report =
            compare_functions(&program, "sumLoop", "sumClosed", &DiffOptions::default());
        assert!(ok_report.is_ok(), "got {}", ok_report.format_summary());

        let bug_report =
            compare_functions(&program, "sumLoop", "sumBuggy", &DiffOptions::default());
        match bug_report.verdict {
            DiffVerdict::Diverged { shrunk_inputs, .. } => {
                assert_eq!(shrunk_inputs.get("n"), Some(&PropValue::Int(11)));
            }
            other => panic!("expected Diverged on n=11, got {other:?}"),
        }
    }
}
