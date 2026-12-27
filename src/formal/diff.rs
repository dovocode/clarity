//! Formal Semantic Diff Verification (`clarity diff --prove`).
//!
//! Compares `before` and `after` versions of Clarity functions (or migrated TS/Go/Rust functions)
//! symbolically using DVC4/SMT:
//! - `ProvedEquivalent`: Mathematically proved that `before(args) == after(args)` for ALL valid inputs.
//! - `BehaviorChanged`: Found a concrete minimal counterexample input showing exact `before` vs `after` outputs.
//! - `Unknown`: Function uses constructs outside the decidable symbolic fragment.

use std::collections::BTreeMap;

use crate::ast::Target;
use crate::formal::contracts::{
    SymState, SymVal, eval_formula, eval_pure_expr, make_symbolic_param,
};
use crate::formal::smt::{
    Counterexample, CounterexampleValue, Formula, ProofResult, SolverMode, Term, prove_valid,
};
use crate::types::{
    CheckedFunction, CheckedFunctionBody, CheckedProgram, CheckedStmt, CheckedStmtKind, Type,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SemanticDiffVerdict {
    ProvedEquivalent,
    BehaviorChanged {
        inputs: Counterexample,
        before_output: Option<String>,
        after_output: Option<String>,
    },
    Unknown(String),
}

#[derive(Debug, Clone)]
pub struct FunctionDiffProof {
    pub function_name: String,
    pub verdict: SemanticDiffVerdict,
}

impl FunctionDiffProof {
    pub fn format_summary(&self) -> String {
        match &self.verdict {
            SemanticDiffVerdict::ProvedEquivalent => {
                format!(
                    "[PROVED EQUIVALENT] '{}': outputs match for all valid inputs.",
                    self.function_name
                )
            }
            SemanticDiffVerdict::BehaviorChanged {
                inputs,
                before_output,
                after_output,
            } => {
                let mut s = format!(
                    "[BEHAVIOR CHANGED] '{}': differs for {}",
                    self.function_name,
                    inputs.format_inline()
                );
                if let (Some(b), Some(a)) = (before_output, after_output) {
                    s.push_str(&format!(" (before: {}, after: {})", b, a));
                }
                s
            }
            SemanticDiffVerdict::Unknown(reason) => {
                format!("[UNPROVED] '{}': {}", self.function_name, reason)
            }
        }
    }
}

/// Formally proves equivalence or finds exact diverging inputs between two Clarity source strings.
pub fn prove_clarity_source_diff(
    before_source: &str,
    after_source: &str,
    mode: SolverMode,
) -> Vec<FunctionDiffProof> {
    let Ok((_, before_prog)) =
        crate::compile_source("before.clarity", before_source, &[Target::TypeScript])
    else {
        return Vec::new();
    };
    let Ok((_, after_prog)) =
        crate::compile_source("after.clarity", after_source, &[Target::TypeScript])
    else {
        return Vec::new();
    };
    prove_program_diff(&before_prog, &after_prog, mode)
}

/// Formally compares every common function between `before` and `after` checked programs.
pub fn prove_program_diff(
    before: &CheckedProgram,
    after: &CheckedProgram,
    mode: SolverMode,
) -> Vec<FunctionDiffProof> {
    let mut results = Vec::new();
    let Some(before_mod) = before.modules.get(before.entry_module_index) else {
        return results;
    };
    let Some(after_mod) = after.modules.get(after.entry_module_index) else {
        return results;
    };

    for after_fn in &after_mod.functions {
        let Some(before_fn) = before_mod
            .functions
            .iter()
            .find(|f| f.name == after_fn.name)
        else {
            continue;
        };
        if before_fn.params != after_fn.params || before_fn.return_type != after_fn.return_type {
            continue;
        }
        let verdict = prove_function_equivalence(before, before_fn, after, after_fn, mode);
        results.push(FunctionDiffProof {
            function_name: after_fn.name.clone(),
            verdict,
        });
    }
    results
}

fn prove_function_equivalence(
    before_prog: &CheckedProgram,
    before_fn: &CheckedFunction,
    after_prog: &CheckedProgram,
    after_fn: &CheckedFunction,
    mode: SolverMode,
) -> SemanticDiffVerdict {
    if !matches!(before_fn.return_type, Type::Whole | Type::Flag) {
        return SemanticDiffVerdict::Unknown(format!(
            "return type '{}' is outside symbolic diff fragment",
            before_fn.return_type
        ));
    }

    let (CheckedFunctionBody::Portable(before_stmts), CheckedFunctionBody::Portable(after_stmts)) =
        (&before_fn.body, &after_fn.body)
    else {
        return SemanticDiffVerdict::Unknown("target-specific function body".to_string());
    };

    let mut base_state = SymState::new();
    for ((pname, pty), pref) in before_fn.params.iter().zip(&before_fn.param_refinements) {
        let sym = make_symbolic_param(before_prog, pname, pty, &mut base_state);
        base_state.env.insert(pname.clone(), sym.clone());
        if let Some(r) = pref {
            let saved = base_state.env.clone();
            base_state.env.insert(r.binder.clone(), sym.clone());
            base_state.env.insert("value".to_string(), sym.clone());
            base_state.env.insert("self".to_string(), sym.clone());
            if let Some(f) = eval_formula(before_prog, &r.predicate, &mut base_state) {
                base_state.assume(f);
            }
            base_state.env = saved;
        }
    }
    for req in &before_fn.requires {
        if let Some(f) = eval_formula(before_prog, &req.expr, &mut base_state) {
            base_state.assume(f);
        }
    }

    let mut before_state = base_state.clone();
    let Some(before_ret) = symbolically_eval_return(before_prog, before_stmts, &mut before_state)
    else {
        return SemanticDiffVerdict::Unknown(
            "could not symbolically summarize 'before' body".to_string(),
        );
    };

    let mut after_state = base_state.clone();
    after_state.fresh_counter = before_state.fresh_counter + 100;
    let Some(after_ret) = symbolically_eval_return(after_prog, after_stmts, &mut after_state)
    else {
        return SemanticDiffVerdict::Unknown(
            "could not symbolically summarize 'after' body".to_string(),
        );
    };

    let mut all_vars = base_state.vars.clone();
    all_vars.extend(before_state.vars.clone());
    all_vars.extend(after_state.vars.clone());

    let eq_goal = match (&before_ret, &after_ret) {
        (SymVal::Int(a), SymVal::Int(b)) => Formula::Eq(a.clone(), b.clone()),
        (SymVal::Bool(a), SymVal::Bool(b)) => {
            Formula::Iff(Box::new(a.clone()), Box::new(b.clone()))
        }
        _ => {
            return SemanticDiffVerdict::Unknown(
                "incompatible symbolic return representations".to_string(),
            );
        }
    };

    match prove_valid(&base_state.path, &eq_goal, &all_vars, mode) {
        ProofResult::Proved => SemanticDiffVerdict::ProvedEquivalent,
        ProofResult::Disproved(ce) => {
            // Keep only user-visible parameter variables in the reported counterexample.
            let param_names: std::collections::BTreeSet<String> =
                before_fn.params.iter().map(|(n, _)| n.clone()).collect();
            let mut filtered = BTreeMap::new();
            for (k, v) in &ce.values {
                let root = k.split('.').next().unwrap_or(k);
                if param_names.contains(root) {
                    filtered.insert(k.clone(), v.clone());
                }
            }
            let display_ce = if filtered.is_empty() {
                ce.clone()
            } else {
                Counterexample { values: filtered }
            };
            let before_out = eval_sym_under_model(&before_ret, &ce);
            let after_out = eval_sym_under_model(&after_ret, &ce);
            SemanticDiffVerdict::BehaviorChanged {
                inputs: display_ce,
                before_output: before_out,
                after_output: after_out,
            }
        }
        ProofResult::Unknown(reason) => SemanticDiffVerdict::Unknown(reason),
    }
}

fn symbolically_eval_return(
    program: &CheckedProgram,
    stmts: &[CheckedStmt],
    state: &mut SymState,
) -> Option<SymVal> {
    let mut i = 0;
    while i < stmts.len() {
        match &stmts[i].kind {
            CheckedStmtKind::Let { name, value, .. } | CheckedStmtKind::Set { name, value } => {
                let v = eval_pure_expr(program, value, state)?;
                state.env.insert(name.clone(), v);
            }
            CheckedStmtKind::Return(Some(expr)) => {
                return eval_pure_expr(program, expr, state);
            }
            CheckedStmtKind::If {
                condition,
                then_stmts,
                else_stmts,
            } => {
                let cf = eval_formula(program, condition, state)?;
                let mut then_st = state.clone();
                let then_ret = symbolically_eval_return(program, then_stmts, &mut then_st);
                let mut else_st = state.clone();
                else_st.fresh_counter = then_st.fresh_counter + 10;
                let else_ret = if let Some(es) = else_stmts {
                    symbolically_eval_return(program, es, &mut else_st)
                } else {
                    symbolically_eval_return(program, &stmts[i + 1..], &mut else_st)
                };
                if let (Some(tr), Some(er)) = (then_ret, else_ret) {
                    for (k, v) in then_st.vars {
                        state.vars.insert(k, v);
                    }
                    for (k, v) in else_st.vars {
                        state.vars.insert(k, v);
                    }
                    return merge_sym_val(cf, tr, er);
                }
                return None;
            }
            CheckedStmtKind::Provide { body, .. } => {
                if let Some(r) = symbolically_eval_return(program, body, state) {
                    return Some(r);
                }
            }
            CheckedStmtKind::Prove(_) => {}
            _ => return None,
        }
        i += 1;
    }
    None
}

fn merge_sym_val(cond: Formula, t: SymVal, e: SymVal) -> Option<SymVal> {
    match (t, e) {
        (SymVal::Int(a), SymVal::Int(b)) => Some(SymVal::Int(Term::Ite(
            Box::new(cond),
            Box::new(a),
            Box::new(b),
        ))),
        (SymVal::Bool(a), SymVal::Bool(b)) => Some(SymVal::Bool(Formula::Or(vec![
            Formula::And(vec![cond.clone(), a]),
            Formula::And(vec![Formula::Not(Box::new(cond)), b]),
        ]))),
        _ => None,
    }
}

fn eval_sym_under_model(val: &SymVal, ce: &Counterexample) -> Option<String> {
    match val {
        SymVal::Int(t) => eval_term_model(t, ce).map(|n| n.to_string()),
        SymVal::Bool(f) => eval_formula_model(f, ce).map(|b| b.to_string()),
        _ => None,
    }
}

fn eval_term_model(term: &Term, ce: &Counterexample) -> Option<i128> {
    match term {
        Term::IntConst(n) => Some(*n),
        Term::Var(name) => match ce.values.get(name) {
            Some(CounterexampleValue::Int(n)) => Some(*n),
            None => Some(0),
            _ => None,
        },
        Term::Neg(t) => eval_term_model(t, ce).and_then(|v| v.checked_neg()),
        Term::Add(a, b) => eval_term_model(a, ce)?.checked_add(eval_term_model(b, ce)?),
        Term::Sub(a, b) => eval_term_model(a, ce)?.checked_sub(eval_term_model(b, ce)?),
        Term::Mul(a, b) => eval_term_model(a, ce)?.checked_mul(eval_term_model(b, ce)?),
        Term::Div(a, b) => {
            let bv = eval_term_model(b, ce)?;
            if bv == 0 {
                return None;
            }
            eval_term_model(a, ce)?.checked_div(bv)
        }
        Term::Mod(a, b) => {
            let bv = eval_term_model(b, ce)?;
            if bv == 0 {
                return None;
            }
            eval_term_model(a, ce)?.checked_rem(bv)
        }
        Term::Ite(c, t, e) => {
            if eval_formula_model(c, ce)? {
                eval_term_model(t, ce)
            } else {
                eval_term_model(e, ce)
            }
        }
        Term::Clamp { value, low, high } => {
            let v = eval_term_model(value, ce)?;
            let lo = eval_term_model(low, ce)?;
            let hi = eval_term_model(high, ce)?;
            Some(v.clamp(lo, hi))
        }
        Term::PercentRound {
            value,
            rate,
            subtract,
        } => {
            let v = eval_term_model(value, ce)?;
            let r = eval_term_model(rate, ce)?;
            let factor = if *subtract { 100 - r } else { 100 + r };
            let num = v.checked_mul(factor)?.checked_add(50)?;
            Some(num.div_euclid(100))
        }
        Term::Select(arr, idx) => {
            let iv = eval_term_model(idx, ce)?;
            eval_select_model(arr, iv, ce)
        }
        Term::Len(arr) => eval_len_model(arr, ce),
        Term::Store(_, _, _) | Term::App(_, _) => None,
    }
}

fn eval_select_model(arr: &Term, idx_val: i128, ce: &Counterexample) -> Option<i128> {
    match arr {
        Term::Store(base, si, sv) => {
            if eval_term_model(si, ce)? == idx_val {
                eval_term_model(sv, ce)
            } else {
                eval_select_model(base, idx_val, ce)
            }
        }
        Term::Ite(c, a1, a2) => {
            if eval_formula_model(c, ce)? {
                eval_select_model(a1, idx_val, ce)
            } else {
                eval_select_model(a2, idx_val, ce)
            }
        }
        Term::Var(name) => match ce.values.get(&format!("select({}, {})", name, idx_val)) {
            Some(CounterexampleValue::Int(n)) => Some(*n),
            None => Some(0),
            _ => None,
        },
        _ => None,
    }
}

fn eval_len_model(arr: &Term, ce: &Counterexample) -> Option<i128> {
    match arr {
        Term::Store(base, _, _) => eval_len_model(base, ce),
        Term::Ite(c, a1, a2) => {
            if eval_formula_model(c, ce)? {
                eval_len_model(a1, ce)
            } else {
                eval_len_model(a2, ce)
            }
        }
        Term::Var(name) => match ce.values.get(&format!("len({})", name)) {
            Some(CounterexampleValue::Int(n)) => Some(*n),
            None => Some(0),
            _ => None,
        },
        _ => None,
    }
}

fn eval_formula_model(f: &Formula, ce: &Counterexample) -> Option<bool> {
    match f {
        Formula::True => Some(true),
        Formula::False => Some(false),
        Formula::BoolVar(name) => match ce.values.get(name) {
            Some(CounterexampleValue::Bool(b)) => Some(*b),
            None => Some(false),
            _ => None,
        },
        Formula::Eq(a, b) => Some(eval_term_model(a, ce)? == eval_term_model(b, ce)?),
        Formula::Neq(a, b) => Some(eval_term_model(a, ce)? != eval_term_model(b, ce)?),
        Formula::Lt(a, b) => Some(eval_term_model(a, ce)? < eval_term_model(b, ce)?),
        Formula::Lte(a, b) => Some(eval_term_model(a, ce)? <= eval_term_model(b, ce)?),
        Formula::Gt(a, b) => Some(eval_term_model(a, ce)? > eval_term_model(b, ce)?),
        Formula::Gte(a, b) => Some(eval_term_model(a, ce)? >= eval_term_model(b, ce)?),
        Formula::Not(x) => Some(!eval_formula_model(x, ce)?),
        Formula::And(xs) => {
            for x in xs {
                if !eval_formula_model(x, ce)? {
                    return Some(false);
                }
            }
            Some(true)
        }
        Formula::Or(xs) => {
            for x in xs {
                if eval_formula_model(x, ce)? {
                    return Some(true);
                }
            }
            Some(false)
        }
        Formula::Implies(a, b) => Some(!eval_formula_model(a, ce)? || eval_formula_model(b, ce)?),
        Formula::Iff(a, b) => Some(eval_formula_model(a, ce)? == eval_formula_model(b, ce)?),
    }
}
