//! Verification Condition Generator (VCG) and static contract prover for Clarity.
//!
//! Verifies:
//! - Function `ensure` postconditions and return type refinements (`where`)
//! - Call-site `require` preconditions and parameter type refinements
//! - Record `invariant` clauses on record literals and record updates
//! - Inline `prove <expr>` assertions
//! - Division/modulo non-zero divisor safety
//! - Optional JavaScript safe-integer bounds (`|x| <= 2^53 - 1`) for TypeScript target safety

use std::collections::BTreeMap;

use crate::ast::{BinaryOp, StateCheckKind, UnaryOp};
use crate::diagnostics::{Diagnostic, Span};
use crate::formal::smt::{
    Formula, ProofResult, SolverMode, Term, VarSort, prove_valid, to_smtlib2,
};
use crate::types::{
    CallTarget, CheckedExpr, CheckedExprKind, CheckedFunction, CheckedFunctionBody, CheckedModule,
    CheckedProgram, CheckedRecord, CheckedRefinement, CheckedStmt, CheckedStmtKind, Type,
};

pub const JS_MAX_SAFE_INTEGER: i128 = 9_007_199_254_740_991;

#[derive(Debug, Clone)]
pub struct ProofObligation {
    pub module_name: String,
    pub function_name: String,
    pub kind: ObligationKind,
    pub description: String,
    pub span: Span,
    pub result: ProofResult,
    pub smtlib2: Option<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ObligationKind {
    Postcondition,
    ReturnRefinement,
    CallPrecondition,
    ParamRefinement,
    RecordInvariant,
    ProveStmt,
    DivisionByZero,
    SafeIntegerBounds,
    LoopInvariant,
    Termination,
}

impl ObligationKind {
    pub fn label(self) -> &'static str {
        match self {
            Self::Postcondition => "postcondition (ensure)",
            Self::ReturnRefinement => "return refinement",
            Self::CallPrecondition => "call precondition (require)",
            Self::ParamRefinement => "parameter refinement",
            Self::RecordInvariant => "record invariant",
            Self::ProveStmt => "inline proof (prove)",
            Self::DivisionByZero => "non-zero divisor",
            Self::SafeIntegerBounds => "JS safe integer bounds",
            Self::LoopInvariant => "loop invariant",
            Self::Termination => "termination (decreases)",
        }
    }

    pub fn diagnostic_code(self) -> &'static str {
        match self {
            Self::Postcondition | Self::ReturnRefinement => "E601",
            Self::CallPrecondition | Self::ParamRefinement => "E602",
            Self::RecordInvariant => "E603",
            Self::ProveStmt => "E604",
            Self::DivisionByZero => "E605",
            Self::SafeIntegerBounds => "E606",
            Self::LoopInvariant => "E610",
            Self::Termination => "E611",
        }
    }
}

#[derive(Debug, Clone)]
pub struct ContractVerifyOptions {
    pub solver: SolverMode,
    pub emit_smtlib: bool,
    pub check_js_safe_int: bool,
}

impl Default for ContractVerifyOptions {
    fn default() -> Self {
        Self {
            solver: SolverMode::Auto,
            emit_smtlib: false,
            check_js_safe_int: false,
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct ContractVerifyReport {
    pub obligations: Vec<ProofObligation>,
}

impl ContractVerifyReport {
    pub fn proved_count(&self) -> usize {
        self.obligations
            .iter()
            .filter(|o| matches!(o.result, ProofResult::Proved))
            .count()
    }

    pub fn disproved_count(&self) -> usize {
        self.obligations
            .iter()
            .filter(|o| matches!(o.result, ProofResult::Disproved(_)))
            .count()
    }

    pub fn unknown_count(&self) -> usize {
        self.obligations
            .iter()
            .filter(|o| matches!(o.result, ProofResult::Unknown(_)))
            .count()
    }

    pub fn to_diagnostics(&self) -> Vec<Diagnostic> {
        let mut diags = Vec::new();
        for ob in &self.obligations {
            if let ProofResult::Disproved(ce) = &ob.result {
                let ce_str = ce.format_inline();
                let msg = if ce_str.is_empty() {
                    format!(
                        "Failed to prove {} in '{}': {}",
                        ob.kind.label(),
                        ob.function_name,
                        ob.description
                    )
                } else {
                    format!(
                        "Failed to prove {} in '{}': {} (counterexample: {})",
                        ob.kind.label(),
                        ob.function_name,
                        ob.description,
                        ce_str
                    )
                };
                diags.push(Diagnostic::error(ob.kind.diagnostic_code(), msg, ob.span));
            }
        }
        diags
    }
}

/// Runs formal contract, refinement, and invariant verification on every module in `program`.
pub fn verify_program_contracts(
    program: &CheckedProgram,
    options: &ContractVerifyOptions,
) -> ContractVerifyReport {
    let mut report = ContractVerifyReport::default();
    for module in &program.modules {
        for func in &module.functions {
            verify_function(program, module, func, options, &mut report);
        }
    }
    report
}

/// Runs formal contract, refinement, invariant, and termination verification for a single function.
pub fn verify_single_function_contracts(
    program: &CheckedProgram,
    module: &CheckedModule,
    func: &CheckedFunction,
    options: &ContractVerifyOptions,
) -> ContractVerifyReport {
    let mut report = ContractVerifyReport::default();
    verify_function(program, module, func, options, &mut report);
    report
}

/// Symbolic value tracked during path-sensitive verification condition generation.
#[derive(Debug, Clone)]
pub(crate) enum SymVal {
    Int(Term),
    Bool(Formula),
    Array(Term),
    Opt { is_some: Formula, val: Box<SymVal> },
    Record(BTreeMap<String, SymVal>),
    ResultOk(Box<SymVal>),
    ResultErr,
    Opaque(#[allow(dead_code)] Term),
}

#[derive(Debug, Clone)]
pub(crate) struct SymState {
    pub vars: BTreeMap<String, VarSort>,
    pub env: BTreeMap<String, SymVal>,
    pub path: Vec<Formula>,
    pub fresh_counter: usize,
    pub returned: bool,
}

impl SymState {
    pub fn new() -> Self {
        Self {
            vars: BTreeMap::new(),
            env: BTreeMap::new(),
            path: Vec::new(),
            fresh_counter: 0,
            returned: false,
        }
    }

    pub fn fresh_int(&mut self, prefix: &str) -> Term {
        self.fresh_counter += 1;
        let name = format!("__{}_{}", prefix, self.fresh_counter);
        self.vars.insert(name.clone(), VarSort::Int);
        Term::Var(name)
    }

    pub fn fresh_bool(&mut self, prefix: &str) -> Formula {
        self.fresh_counter += 1;
        let name = format!("__{}_{}", prefix, self.fresh_counter);
        self.vars.insert(name.clone(), VarSort::Bool);
        Formula::BoolVar(name)
    }

    pub fn fresh_array(&mut self, prefix: &str) -> Term {
        self.fresh_counter += 1;
        let name = format!("__{}_{}", prefix, self.fresh_counter);
        self.vars.insert(name.clone(), VarSort::Array);
        Term::Var(name)
    }

    pub fn assume(&mut self, f: Formula) {
        if !matches!(f, Formula::True) {
            self.path.push(f);
        }
    }
}

fn verify_function(
    program: &CheckedProgram,
    module: &CheckedModule,
    func: &CheckedFunction,
    options: &ContractVerifyOptions,
    report: &mut ContractVerifyReport,
) {
    let stmts = match &func.body {
        CheckedFunctionBody::Portable(s) => s,
        CheckedFunctionBody::TargetSpecific(_) => return,
    };

    let has_contracts = !func.requires.is_empty()
        || !func.ensures.is_empty()
        || func.decreases.is_some()
        || func.return_refinement.is_some()
        || func.param_refinements.iter().any(Option::is_some)
        || stmts_contain_verification_targets(stmts, program);

    if !has_contracts && !options.check_js_safe_int {
        return;
    }

    let mut state = SymState::new();
    // Bind parameters symbolically and assume parameter refinements + record invariants.
    for ((pname, pty), pref) in func.params.iter().zip(&func.param_refinements) {
        let sym = make_symbolic_param(program, pname, pty, &mut state);
        state.env.insert(pname.clone(), sym.clone());

        if let Some(refinement) = pref {
            if let Some(f) = eval_refinement_formula(program, refinement, &sym, &mut state) {
                state.assume(f);
            }
        }
        if let Type::Record {
            module_id, name, ..
        } = pty
            && let Some(rec) = program.record_def(*module_id, name)
        {
            assume_record_invariants(program, rec, &sym, &mut state);
        }
    }

    // Assume function preconditions (`require`).
    for req in &func.requires {
        if let Some(f) = eval_formula(program, &req.expr, &mut state) {
            state.assume(f);
        }
    }

    let entry_decreases = func.decreases.as_ref().and_then(|dec| {
        if let Some(SymVal::Int(t)) = eval_pure_expr(program, dec, &mut state) {
            Some((t, dec.span))
        } else {
            None
        }
    });

    let mut verifier = FnVerifier {
        program,
        module,
        func,
        options,
        report,
        entry_decreases,
    };
    verifier.verify_stmts(stmts, &mut state);
}

fn stmts_contain_verification_targets(stmts: &[CheckedStmt], program: &CheckedProgram) -> bool {
    for stmt in stmts {
        match &stmt.kind {
            CheckedStmtKind::Prove(_) => return true,
            CheckedStmtKind::While {
                condition,
                invariants,
                decreases,
                body,
            } => {
                if expr_has_targets(condition, program)
                    || !invariants.is_empty()
                    || decreases.is_some()
                    || stmts_contain_verification_targets(body, program)
                {
                    return true;
                }
            }
            CheckedStmtKind::ForRange {
                start,
                end,
                invariants,
                body,
                ..
            } => {
                if expr_has_targets(start, program)
                    || expr_has_targets(end, program)
                    || !invariants.is_empty()
                    || stmts_contain_verification_targets(body, program)
                {
                    return true;
                }
            }
            CheckedStmtKind::ForEachList {
                list,
                invariants,
                body,
                ..
            } => {
                if expr_has_targets(list, program)
                    || !invariants.is_empty()
                    || stmts_contain_verification_targets(body, program)
                {
                    return true;
                }
            }
            CheckedStmtKind::ForEachMap { map, body, .. } => {
                if expr_has_targets(map, program)
                    || stmts_contain_verification_targets(body, program)
                {
                    return true;
                }
            }
            CheckedStmtKind::Provide { body, .. } | CheckedStmtKind::ForEachAwait { body, .. } => {
                if stmts_contain_verification_targets(body, program) {
                    return true;
                }
            }
            CheckedStmtKind::If {
                condition,
                then_stmts,
                else_stmts,
            } => {
                if expr_has_targets(condition, program)
                    || stmts_contain_verification_targets(then_stmts, program)
                    || else_stmts
                        .as_ref()
                        .is_some_and(|e| stmts_contain_verification_targets(e, program))
                {
                    return true;
                }
            }
            CheckedStmtKind::Match { subject, arms } => {
                if expr_has_targets(subject, program)
                    || arms.iter().any(|a| {
                        a.guard.as_ref().is_some_and(|g| expr_has_targets(g, program))
                            || stmts_contain_verification_targets(&a.body, program)
                    })
                {
                    return true;
                }
            }
            CheckedStmtKind::LetMatch { match_stmt, .. } => {
                if stmts_contain_verification_targets(std::slice::from_ref(match_stmt), program) {
                    return true;
                }
            }
            CheckedStmtKind::LetOrReturn { expr, fallback, .. } => {
                if expr_has_targets(expr, program) || expr_has_targets(fallback, program) {
                    return true;
                }
            }
            CheckedStmtKind::Append { value, .. } => {
                if expr_has_targets(value, program) {
                    return true;
                }
            }
            CheckedStmtKind::Put { value, key, .. } => {
                if expr_has_targets(value, program) || expr_has_targets(key, program) {
                    return true;
                }
            }
            CheckedStmtKind::Remove { key, .. } => {
                if expr_has_targets(key, program) {
                    return true;
                }
            }
            CheckedStmtKind::Let { value, .. }
            | CheckedStmtKind::Set { value, .. }
            | CheckedStmtKind::Expr(value)
            | CheckedStmtKind::Discard(value)
            | CheckedStmtKind::Consume(value) => {
                if expr_has_targets(value, program) {
                    return true;
                }
            }
            CheckedStmtKind::Return(Some(e)) => {
                if expr_has_targets(e, program) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn expr_has_targets(expr: &CheckedExpr, program: &CheckedProgram) -> bool {
    match &expr.kind {
        CheckedExprKind::Binary {
            op: BinaryOp::Div | BinaryOp::Mod,
            left,
            right,
        } => {
            (left.ty == Type::Whole && right.ty == Type::Whole)
                || expr_has_targets(left, program)
                || expr_has_targets(right, program)
        }
        CheckedExprKind::RecordLit {
            module_id,
            name,
            fields,
        } => {
            program
                .record_def(*module_id, name)
                .is_some_and(|r| !r.invariants.is_empty())
                || fields.iter().any(|(_, e)| expr_has_targets(e, program))
        }
        CheckedExprKind::RecordUpdate {
            module_id,
            name,
            base,
            updates,
        } => {
            program
                .record_def(*module_id, name)
                .is_some_and(|r| !r.invariants.is_empty())
                || expr_has_targets(base, program)
                || updates.iter().any(|(_, e)| expr_has_targets(e, program))
        }
        CheckedExprKind::Call { callee, args } => {
            let callee_has = if let CallTarget::ModuleFunc { module_id, name } = callee {
                program
                    .modules
                    .get(*module_id)
                    .and_then(|m| m.functions.iter().find(|f| f.name == *name))
                    .is_some_and(|f| {
                        !f.requires.is_empty() || f.param_refinements.iter().any(Option::is_some)
                    })
            } else {
                false
            };
            callee_has || args.iter().any(|a| expr_has_targets(a, program))
        }
        CheckedExprKind::CapabilityCall { args, .. } => {
            args.iter().any(|a| expr_has_targets(a, program))
        }
        CheckedExprKind::Binary { left, right, .. } => {
            expr_has_targets(left, program) || expr_has_targets(right, program)
        }
        CheckedExprKind::Unary { expr, .. }
        | CheckedExprKind::LengthOf(expr)
        | CheckedExprKind::Distinct(expr)
        | CheckedExprKind::Round(expr)
        | CheckedExprKind::LastOf(expr)
        | CheckedExprKind::Await(expr)
        | CheckedExprKind::OrFail { expr, .. }
        | CheckedExprKind::StateCheck { expr, .. }
        | CheckedExprKind::TargetCast { expr, .. }
        | CheckedExprKind::FieldAccess { target: expr, .. }
        | CheckedExprKind::OptionalField { target: expr, .. }
        | CheckedExprKind::SumOf { list: expr, .. } => expr_has_targets(expr, program),
        CheckedExprKind::InterpolatedString(parts) => parts.iter().any(|p| match p {
            crate::types::CheckedStringPart::Expr(e) => expr_has_targets(e, program),
            crate::types::CheckedStringPart::Literal(_) => false,
        }),
        CheckedExprKind::ListLit(items) => items.iter().any(|e| expr_has_targets(e, program)),
        CheckedExprKind::MapLit(pairs) => pairs
            .iter()
            .any(|(k, v)| expr_has_targets(k, program) || expr_has_targets(v, program)),
        CheckedExprKind::ObjectLit(fields)
        | CheckedExprKind::ChoiceConstruct { args: fields, .. } => {
            fields.iter().any(|(_, e)| expr_has_targets(e, program))
        }
        CheckedExprKind::Between {
            value, low, high, ..
        }
        | CheckedExprKind::Clamp { value, low, high } => {
            expr_has_targets(value, program)
                || expr_has_targets(low, program)
                || expr_has_targets(high, program)
        }
        CheckedExprKind::Percent { value, rate, .. } => {
            expr_has_targets(value, program) || expr_has_targets(rate, program)
        }
        CheckedExprKind::OrDefault { expr, fallback, .. } => {
            expr_has_targets(expr, program) || expr_has_targets(fallback, program)
        }
        CheckedExprKind::ItemAt { index, list } => {
            expr_has_targets(index, program) || expr_has_targets(list, program)
        }
        CheckedExprKind::ValueAt { key, map } => {
            expr_has_targets(key, program) || expr_has_targets(map, program)
        }
        CheckedExprKind::JoinText { list, sep } => {
            expr_has_targets(list, program) || expr_has_targets(sep, program)
        }
        CheckedExprKind::FilterList {
            list, predicate, ..
        } => expr_has_targets(list, program) || expr_has_targets(predicate, program),
        CheckedExprKind::MapList {
            list, transform, ..
        } => expr_has_targets(list, program) || expr_has_targets(transform, program),
        CheckedExprKind::Combinator { receiver, arg, .. } => {
            expr_has_targets(receiver, program) || expr_has_targets(arg, program)
        }
        CheckedExprKind::Rows {
            list,
            filters,
            take,
            ..
        } => {
            expr_has_targets(list, program)
                || filters.iter().any(|f| expr_has_targets(f, program))
                || take.as_ref().is_some_and(|t| expr_has_targets(t, program))
        }
        CheckedExprKind::IfExpr {
            condition,
            then_expr,
            else_expr,
        } => {
            expr_has_targets(condition, program)
                || expr_has_targets(then_expr, program)
                || expr_has_targets(else_expr, program)
        }
        CheckedExprKind::IfNarrow {
            subject,
            guard,
            then_expr,
            else_expr,
            ..
        } => {
            expr_has_targets(subject, program)
                || guard.as_ref().is_some_and(|g| expr_has_targets(g, program))
                || expr_has_targets(then_expr, program)
                || expr_has_targets(else_expr, program)
        }
        CheckedExprKind::HostCall { callee, args, .. } => {
            expr_has_targets(callee, program) || args.iter().any(|a| expr_has_targets(a, program))
        }
        CheckedExprKind::HostNew { callee, args, .. } => {
            expr_has_targets(callee, program) || args.iter().any(|a| expr_has_targets(a, program))
        }
        _ => false,
    }
}

pub(crate) fn make_symbolic_param(
    program: &CheckedProgram,
    name: &str,
    ty: &Type,
    state: &mut SymState,
) -> SymVal {
    let mut visiting = std::collections::BTreeSet::new();
    make_symbolic_param_inner(program, name, ty, state, &mut visiting)
}

fn make_symbolic_param_inner(
    program: &CheckedProgram,
    name: &str,
    ty: &Type,
    state: &mut SymState,
    visiting: &mut std::collections::BTreeSet<(usize, String)>,
) -> SymVal {
    match ty {
        Type::Whole => {
            state.vars.insert(name.to_string(), VarSort::Int);
            SymVal::Int(Term::Var(name.to_string()))
        }
        Type::Flag => {
            state.vars.insert(name.to_string(), VarSort::Bool);
            SymVal::Bool(Formula::BoolVar(name.to_string()))
        }
        Type::List(_) => {
            state.vars.insert(name.to_string(), VarSort::Array);
            SymVal::Array(Term::Var(name.to_string()))
        }
        Type::Record {
            module_id,
            name: rec_name,
            ..
        } => {
            if !visiting.insert((*module_id, rec_name.clone())) {
                state.vars.insert(name.to_string(), VarSort::Int);
                return SymVal::Opaque(Term::Var(name.to_string()));
            }
            let mut fields = BTreeMap::new();
            if let Some(rec) = program.record_def(*module_id, rec_name) {
                for (fname, fty) in &rec.fields {
                    let sym_name = format!("{}.{}", name, fname);
                    fields.insert(
                        fname.clone(),
                        make_symbolic_param_inner(program, &sym_name, fty, state, visiting),
                    );
                }
            }
            visiting.remove(&(*module_id, rec_name.clone()));
            SymVal::Record(fields)
        }
        _ => {
            state.vars.insert(name.to_string(), VarSort::Int);
            SymVal::Opaque(Term::Var(name.to_string()))
        }
    }
}

fn assume_record_invariants(
    program: &CheckedProgram,
    rec: &CheckedRecord,
    val: &SymVal,
    state: &mut SymState,
) {
    if rec.invariants.is_empty() {
        return;
    }
    let SymVal::Record(field_map) = val else {
        return;
    };
    let saved_env = state.env.clone();
    for (k, v) in field_map {
        state.env.insert(k.clone(), v.clone());
    }
    for inv in &rec.invariants {
        if let Some(f) = eval_formula(program, &inv.expr, state) {
            state.assume(f);
        }
    }
    state.env = saved_env;
}

fn eval_refinement_formula(
    program: &CheckedProgram,
    refinement: &CheckedRefinement,
    val: &SymVal,
    state: &mut SymState,
) -> Option<Formula> {
    let saved = state.env.clone();
    state.env.insert(refinement.binder.clone(), val.clone());
    state.env.insert("value".to_string(), val.clone());
    state.env.insert("self".to_string(), val.clone());
    let f = eval_formula(program, &refinement.predicate, state);
    state.env = saved;
    f
}

struct FnVerifier<'a> {
    program: &'a CheckedProgram,
    module: &'a CheckedModule,
    func: &'a CheckedFunction,
    options: &'a ContractVerifyOptions,
    report: &'a mut ContractVerifyReport,
    entry_decreases: Option<(Term, Span)>,
}

impl<'a> FnVerifier<'a> {
    fn check_obligation(
        &mut self,
        kind: ObligationKind,
        description: String,
        span: Span,
        goal: &Formula,
        state: &SymState,
    ) {
        let result = prove_valid(&state.path, goal, &state.vars, self.options.solver);
        let smtlib2 = if self.options.emit_smtlib {
            let mut parts = state.path.clone();
            parts.push(Formula::Not(Box::new(goal.clone())));
            Some(to_smtlib2(&Formula::And(parts), &state.vars))
        } else {
            None
        };
        self.report.obligations.push(ProofObligation {
            module_name: self.module.name.clone(),
            function_name: self.func.name.clone(),
            kind,
            description,
            span,
            result,
            smtlib2,
        });
    }

    fn verify_stmts(&mut self, stmts: &[CheckedStmt], state: &mut SymState) {
        for stmt in stmts {
            if state.returned {
                break;
            }
            self.verify_stmt(stmt, state);
        }
    }

    fn verify_stmt(&mut self, stmt: &CheckedStmt, state: &mut SymState) {
        match &stmt.kind {
            CheckedStmtKind::Let { name, value, .. } => {
                let sym = self.eval_and_check_expr(value, state);
                state.env.insert(name.clone(), sym);
            }
            CheckedStmtKind::Set { name, value } => {
                let sym = self.eval_and_check_expr(value, state);
                state.env.insert(name.clone(), sym);
            }
            CheckedStmtKind::Append { target, value, .. } => {
                let val_sym = self.eval_and_check_expr(value, state);
                if let Some(SymVal::Array(old_arr)) = state.env.get(target).cloned() {
                    let new_arr = state.fresh_array(target);
                    state.assume(Formula::Eq(
                        Term::Len(Box::new(new_arr.clone())),
                        Term::Add(
                            Box::new(Term::Len(Box::new(old_arr.clone()))),
                            Box::new(Term::IntConst(1)),
                        ),
                    ));
                    if let SymVal::Int(v) = val_sym {
                        state.assume(Formula::Eq(
                            Term::Select(
                                Box::new(new_arr.clone()),
                                Box::new(Term::Len(Box::new(old_arr))),
                            ),
                            v,
                        ));
                    }
                    state.env.insert(target.clone(), SymVal::Array(new_arr));
                }
            }
            CheckedStmtKind::While {
                condition,
                invariants,
                decreases,
                body,
            } => {
                let mut mutated = std::collections::BTreeSet::new();
                collect_mutated_vars(body, &mut mutated);

                // 1. Base case: prove each invariant holds on entry.
                for inv in invariants {
                    let _ = self.eval_and_check_expr(&inv.expr, state);
                    if let Some(goal) = eval_formula(self.program, &inv.expr, state) {
                        let desc = inv
                            .label
                            .clone()
                            .unwrap_or_else(|| "loop invariant holds on entry".to_string());
                        self.check_obligation(
                            ObligationKind::LoopInvariant,
                            desc,
                            inv.span,
                            &goal,
                            state,
                        );
                    }
                }

                // 2. Inductive step: havoc mutated vars, assume invariants + guard, step body,
                // re-prove invariants and termination (`decreases`) measure!
                let mut ind_state = state.clone();
                havoc_vars(&mut ind_state, &mutated);
                for inv in invariants {
                    if let Some(f) = eval_formula(self.program, &inv.expr, &mut ind_state) {
                        ind_state.assume(f);
                    }
                }
                let _ = self.eval_and_check_expr(condition, &mut ind_state);
                if let Some(cf) = eval_formula(self.program, condition, &mut ind_state) {
                    ind_state.assume(cf);
                }
                let dec_before = decreases.as_ref().and_then(|dec| {
                    let _ = self.eval_and_check_expr(dec, &mut ind_state);
                    if let Some(SymVal::Int(t)) = eval_pure_expr(self.program, dec, &mut ind_state)
                    {
                        let non_neg = Formula::Gte(t.clone(), Term::IntConst(0));
                        self.check_obligation(
                            ObligationKind::Termination,
                            "loop decreases measure is non-negative on active iteration"
                                .to_string(),
                            dec.span,
                            &non_neg,
                            &ind_state,
                        );
                        Some((t, dec.span))
                    } else {
                        None
                    }
                });
                self.verify_stmts(body, &mut ind_state);
                if !ind_state.returned {
                    for inv in invariants {
                        if let Some(goal) = eval_formula(self.program, &inv.expr, &mut ind_state) {
                            let desc = inv.label.clone().unwrap_or_else(|| {
                                "loop invariant preserved by iteration".to_string()
                            });
                            self.check_obligation(
                                ObligationKind::LoopInvariant,
                                desc,
                                inv.span,
                                &goal,
                                &ind_state,
                            );
                        }
                    }
                    if let (Some(dec), Some((before_term, dec_span))) = (decreases, dec_before)
                        && let Some(SymVal::Int(after_term)) =
                            eval_pure_expr(self.program, dec, &mut ind_state)
                    {
                        let strict_dec = Formula::Lt(after_term, before_term);
                        self.check_obligation(
                            ObligationKind::Termination,
                            "loop decreases measure strictly decreases each iteration".to_string(),
                            dec_span,
                            &strict_dec,
                            &ind_state,
                        );
                    }
                }

                // 3. Post-loop state: havoc mutated vars, assume invariants + negated guard.
                havoc_vars(state, &mutated);
                for inv in invariants {
                    if let Some(f) = eval_formula(self.program, &inv.expr, state) {
                        state.assume(f);
                    }
                }
                if let Some(cf) = eval_formula(self.program, condition, state) {
                    state.assume(Formula::Not(Box::new(cf)));
                }
            }
            CheckedStmtKind::ForRange {
                var,
                start,
                end,
                inclusive,
                invariants,
                body,
            } => {
                let start_sym = self.eval_and_check_expr(start, state);
                let end_sym = self.eval_and_check_expr(end, state);
                let mut mutated = std::collections::BTreeSet::new();
                collect_mutated_vars(body, &mut mutated);

                let saved_var = state.env.get(var).cloned();

                // 1. Base case: bind loop var = start and prove each invariant on entry.
                if !invariants.is_empty() {
                    let mut entry_state = state.clone();
                    entry_state.env.insert(var.clone(), start_sym.clone());
                    for inv in invariants {
                        let _ = self.eval_and_check_expr(&inv.expr, &mut entry_state);
                        if let Some(goal) = eval_formula(self.program, &inv.expr, &mut entry_state)
                        {
                            let desc = inv
                                .label
                                .clone()
                                .unwrap_or_else(|| "loop invariant holds on entry".to_string());
                            self.check_obligation(
                                ObligationKind::LoopInvariant,
                                desc,
                                inv.span,
                                &goal,
                                &entry_state,
                            );
                        }
                    }
                }

                // 2. Inductive step: havoc mutated vars + loop var in [start, end], step body, advance var = var + 1.
                let mut ind_state = state.clone();
                havoc_vars(&mut ind_state, &mutated);
                let i_sym = ind_state.fresh_int(var);
                ind_state
                    .env
                    .insert(var.clone(), SymVal::Int(i_sym.clone()));
                if let (SymVal::Int(s_t), SymVal::Int(e_t)) = (&start_sym, &end_sym) {
                    ind_state.assume(Formula::Gte(i_sym.clone(), s_t.clone()));
                    if *inclusive {
                        ind_state.assume(Formula::Lte(i_sym.clone(), e_t.clone()));
                    } else {
                        ind_state.assume(Formula::Lt(i_sym.clone(), e_t.clone()));
                    }
                }
                for inv in invariants {
                    if let Some(f) = eval_formula(self.program, &inv.expr, &mut ind_state) {
                        ind_state.assume(f);
                    }
                }
                self.verify_stmts(body, &mut ind_state);
                if !ind_state.returned && !invariants.is_empty() {
                    ind_state.env.insert(
                        var.clone(),
                        SymVal::Int(Term::Add(Box::new(i_sym), Box::new(Term::IntConst(1)))),
                    );
                    for inv in invariants {
                        if let Some(goal) = eval_formula(self.program, &inv.expr, &mut ind_state) {
                            let desc = inv.label.clone().unwrap_or_else(|| {
                                "loop invariant preserved by iteration".to_string()
                            });
                            self.check_obligation(
                                ObligationKind::LoopInvariant,
                                desc,
                                inv.span,
                                &goal,
                                &ind_state,
                            );
                        }
                    }
                }

                // 3. Post-loop state: havoc mutated vars, assume invariants at exit counter value.
                havoc_vars(state, &mutated);
                if !invariants.is_empty() {
                    let exit_val = match (&start_sym, &end_sym) {
                        (SymVal::Int(s_t), SymVal::Int(e_t)) => {
                            let entered = if *inclusive {
                                Formula::Lte(s_t.clone(), e_t.clone())
                            } else {
                                Formula::Lt(s_t.clone(), e_t.clone())
                            };
                            let after = if *inclusive {
                                Term::Add(Box::new(e_t.clone()), Box::new(Term::IntConst(1)))
                            } else {
                                e_t.clone()
                            };
                            SymVal::Int(Term::Ite(
                                Box::new(entered),
                                Box::new(after),
                                Box::new(s_t.clone()),
                            ))
                        }
                        _ => SymVal::Int(state.fresh_int(var)),
                    };
                    state.env.insert(var.clone(), exit_val);
                    for inv in invariants {
                        if let Some(f) = eval_formula(self.program, &inv.expr, state) {
                            state.assume(f);
                        }
                    }
                }
                match saved_var {
                    Some(prev) => {
                        state.env.insert(var.clone(), prev);
                    }
                    None => {
                        state.env.remove(var);
                    }
                }
            }
            CheckedStmtKind::ForEachList {
                var,
                elem_ty,
                list,
                invariants,
                body,
            } => {
                let list_sym = self.eval_and_check_expr(list, state);
                let mut mutated = std::collections::BTreeSet::new();
                collect_mutated_vars(body, &mut mutated);
                let saved_var = state.env.get(var).cloned();

                // 1. Base case on entry.
                for inv in invariants {
                    let _ = self.eval_and_check_expr(&inv.expr, state);
                    if let Some(goal) = eval_formula(self.program, &inv.expr, state) {
                        let desc = inv
                            .label
                            .clone()
                            .unwrap_or_else(|| "loop invariant holds on entry".to_string());
                        self.check_obligation(
                            ObligationKind::LoopInvariant,
                            desc,
                            inv.span,
                            &goal,
                            state,
                        );
                    }
                }

                // 2. Inductive step.
                let mut ind_state = state.clone();
                havoc_vars(&mut ind_state, &mutated);
                let elem_sym = match (&list_sym, elem_ty) {
                    (SymVal::Array(arr), Type::Whole) => {
                        let idx = ind_state.fresh_int("idx");
                        ind_state.assume(Formula::Gte(idx.clone(), Term::IntConst(0)));
                        ind_state.assume(Formula::Lt(
                            idx.clone(),
                            Term::Len(Box::new(arr.clone())),
                        ));
                        SymVal::Int(Term::Select(Box::new(arr.clone()), Box::new(idx)))
                    }
                    _ => fresh_val_for_type(elem_ty, &mut ind_state),
                };
                ind_state.env.insert(var.clone(), elem_sym);
                for inv in invariants {
                    if let Some(f) = eval_formula(self.program, &inv.expr, &mut ind_state) {
                        ind_state.assume(f);
                    }
                }
                self.verify_stmts(body, &mut ind_state);
                if !ind_state.returned {
                    for inv in invariants {
                        if let Some(goal) = eval_formula(self.program, &inv.expr, &mut ind_state) {
                            let desc = inv.label.clone().unwrap_or_else(|| {
                                "loop invariant preserved by iteration".to_string()
                            });
                            self.check_obligation(
                                ObligationKind::LoopInvariant,
                                desc,
                                inv.span,
                                &goal,
                                &ind_state,
                            );
                        }
                    }
                }

                // 3. Post-loop state.
                havoc_vars(state, &mutated);
                for inv in invariants {
                    if let Some(f) = eval_formula(self.program, &inv.expr, state) {
                        state.assume(f);
                    }
                }
                match saved_var {
                    Some(prev) => {
                        state.env.insert(var.clone(), prev);
                    }
                    None => {
                        state.env.remove(var);
                    }
                }
            }
            CheckedStmtKind::Prove(expr) => {
                let _ = self.eval_and_check_expr(expr, state);
                if let Some(goal) = eval_formula(self.program, expr, state) {
                    self.check_obligation(
                        ObligationKind::ProveStmt,
                        "assertion holds on all reachable paths".to_string(),
                        stmt.span,
                        &goal,
                        state,
                    );
                    state.assume(goal);
                }
            }
            CheckedStmtKind::Provide { body, .. } => {
                self.verify_stmts(body, state);
            }
            CheckedStmtKind::If {
                condition,
                then_stmts,
                else_stmts,
            } => {
                let _ = self.eval_and_check_expr(condition, state);
                let cond_f = eval_formula(self.program, condition, state);

                let mut then_state = state.clone();
                if let Some(cf) = &cond_f {
                    then_state.assume(cf.clone());
                }
                self.verify_stmts(then_stmts, &mut then_state);

                let mut else_state = state.clone();
                if let Some(cf) = &cond_f {
                    else_state.assume(Formula::Not(Box::new(cf.clone())));
                }
                if let Some(es) = else_stmts {
                    self.verify_stmts(es, &mut else_state);
                }

                // Path merging:
                // - If then always exits (like `require cond otherwise fail with ...`!),
                //   execution continues ONLY with `else_state` (preserving `!condition`, i.e., `cond`!).
                // - If else always exits, execution continues ONLY with `then_state`.
                // - Otherwise merge modified variables via `Ite`!
                if then_state.returned && !else_state.returned {
                    *state = else_state;
                } else if !then_state.returned && else_state.returned {
                    *state = then_state;
                } else if then_state.returned && else_state.returned {
                    state.returned = true;
                } else if let Some(cf) = cond_f {
                    state.fresh_counter = then_state.fresh_counter.max(else_state.fresh_counter);
                    for (k, v) in &then_state.vars {
                        state.vars.insert(k.clone(), *v);
                    }
                    for (k, v) in &else_state.vars {
                        state.vars.insert(k.clone(), *v);
                    }
                    let keys: Vec<String> = state.env.keys().cloned().collect();
                    for k in keys {
                        match (then_state.env.get(&k), else_state.env.get(&k)) {
                            (Some(SymVal::Int(t1)), Some(SymVal::Int(t2))) if t1 != t2 => {
                                state.env.insert(
                                    k,
                                    SymVal::Int(Term::Ite(
                                        Box::new(cf.clone()),
                                        Box::new(t1.clone()),
                                        Box::new(t2.clone()),
                                    )),
                                );
                            }
                            (Some(SymVal::Bool(b1)), Some(SymVal::Bool(b2))) if b1 != b2 => {
                                state.env.insert(
                                    k,
                                    SymVal::Bool(Formula::Or(vec![
                                        Formula::And(vec![cf.clone(), b1.clone()]),
                                        Formula::And(vec![
                                            Formula::Not(Box::new(cf.clone())),
                                            b2.clone(),
                                        ]),
                                    ])),
                                );
                            }
                            (Some(SymVal::Array(a1)), Some(SymVal::Array(a2))) if a1 != a2 => {
                                state.env.insert(
                                    k,
                                    SymVal::Array(Term::Ite(
                                        Box::new(cf.clone()),
                                        Box::new(a1.clone()),
                                        Box::new(a2.clone()),
                                    )),
                                );
                            }
                            _ => {}
                        }
                    }
                }
            }
            CheckedStmtKind::Return(Some(expr)) => {
                let sym = self.eval_and_check_expr(expr, state);
                // Only check success postconditions for non-error returns (when function returns T or error E).
                let is_err_return = matches!(sym, SymVal::ResultErr);
                if !is_err_return {
                    let unwrapped = match &sym {
                        SymVal::ResultOk(inner) => inner.as_ref().clone(),
                        other => other.clone(),
                    };
                    if let Some(ref ret_ref) = self.func.return_refinement {
                        if let Some(goal) =
                            eval_refinement_formula(self.program, ret_ref, &unwrapped, state)
                        {
                            self.check_obligation(
                                ObligationKind::ReturnRefinement,
                                format!(
                                    "return value satisfies refinement '{}'",
                                    ret_ref.type_name
                                ),
                                expr.span,
                                &goal,
                                state,
                            );
                        }
                    }
                    for ens in &self.func.ensures {
                        let saved = state.env.clone();
                        state.env.insert("result".to_string(), unwrapped.clone());
                        if let Some(goal) = eval_formula(self.program, &ens.expr, state) {
                            let label = ens.label.clone().unwrap_or_else(|| {
                                "ensure clause holds for return value".to_string()
                            });
                            self.check_obligation(
                                ObligationKind::Postcondition,
                                label,
                                ens.span,
                                &goal,
                                state,
                            );
                        }
                        state.env = saved;
                    }
                }
                state.returned = true;
            }
            CheckedStmtKind::Return(None) | CheckedStmtKind::Throw(_) => {
                state.returned = true;
            }
            CheckedStmtKind::Match { subject, arms } => {
                let subj_val = self.eval_and_check_expr(subject, state);
                let mut prior_negations: Vec<Formula> = Vec::new();
                let mut all_returned = !arms.is_empty();
                for arm in arms {
                    let mut arm_state = state.clone();
                    for neg in &prior_negations {
                        arm_state.assume(neg.clone());
                    }
                    let pat_cond = bind_pattern_condition(&arm.pattern, &subj_val, &mut arm_state);
                    if let Some(ref pc) = pat_cond {
                        arm_state.assume(pc.clone());
                    }
                    let guard_cond = arm
                        .guard
                        .as_ref()
                        .and_then(|g| eval_formula(self.program, g, &mut arm_state));
                    if let Some(ref gc) = guard_cond {
                        arm_state.assume(gc.clone());
                    }
                    self.verify_stmts(&arm.body, &mut arm_state);
                    if !arm_state.returned {
                        all_returned = false;
                    }
                    match (pat_cond, guard_cond) {
                        (Some(pc), Some(gc)) => {
                            prior_negations.push(Formula::Not(Box::new(Formula::And(vec![pc, gc]))));
                        }
                        (Some(pc), None) => {
                            prior_negations.push(Formula::Not(Box::new(pc)));
                        }
                        (None, Some(gc)) => {
                            prior_negations.push(Formula::Not(Box::new(gc)));
                        }
                        (None, None) => {}
                    }
                }
                if all_returned {
                    state.returned = true;
                }
            }
            CheckedStmtKind::LetMatch { match_stmt, .. } => {
                self.verify_stmt(match_stmt, state);
            }
            CheckedStmtKind::LetOrReturn {
                name,
                ty,
                expr,
                fallback,
                is_option,
                ..
            } => {
                let sym = self.eval_and_check_expr(expr, state);
                let mut fb_state = state.clone();
                if *is_option && let SymVal::Opt { ref is_some, .. } = sym {
                    fb_state.assume(Formula::Not(Box::new(is_some.clone())));
                }
                let _ = self.eval_and_check_expr(fallback, &mut fb_state);
                let bound = match sym {
                    SymVal::Opt { is_some, val } if *is_option => {
                        state.assume(is_some);
                        *val
                    }
                    SymVal::ResultOk(inner) if !*is_option => *inner,
                    _ => fresh_val_for_type(ty, state),
                };
                state.env.insert(name.clone(), bound);
            }
            CheckedStmtKind::Put { value, key, .. } => {
                let _ = self.eval_and_check_expr(key, state);
                let _ = self.eval_and_check_expr(value, state);
            }
            CheckedStmtKind::Remove { key, .. } => {
                let _ = self.eval_and_check_expr(key, state);
            }
            CheckedStmtKind::ForEachMap { map, body, .. } => {
                let _ = self.eval_and_check_expr(map, state);
                let mut mutated = std::collections::BTreeSet::new();
                collect_mutated_vars(body, &mut mutated);
                let mut ind_state = state.clone();
                havoc_vars(&mut ind_state, &mutated);
                self.verify_stmts(body, &mut ind_state);
                havoc_vars(state, &mut mutated);
            }
            CheckedStmtKind::Expr(e)
            | CheckedStmtKind::Discard(e)
            | CheckedStmtKind::Consume(e) => {
                let _ = self.eval_and_check_expr(e, state);
            }
            _ => {}
        }
    }

    fn eval_and_check_expr(&mut self, expr: &CheckedExpr, state: &mut SymState) -> SymVal {
        match &expr.kind {
            CheckedExprKind::IntLit(n) => SymVal::Int(Term::IntConst(*n as i128)),
            CheckedExprKind::BoolLit(b) => {
                SymVal::Bool(if *b { Formula::True } else { Formula::False })
            }
            CheckedExprKind::LocalVar(name) => state
                .env
                .get(name)
                .cloned()
                .unwrap_or_else(|| SymVal::Opaque(state.fresh_int("var"))),
            CheckedExprKind::Unary { op, expr: inner } => {
                let v = self.eval_and_check_expr(inner, state);
                match (op, v) {
                    (UnaryOp::Neg, SymVal::Int(t)) => SymVal::Int(Term::Neg(Box::new(t))),
                    (UnaryOp::Not, SymVal::Bool(f)) => SymVal::Bool(Formula::Not(Box::new(f))),
                    _ => SymVal::Opaque(state.fresh_int("unary")),
                }
            }
            CheckedExprKind::Binary { op, left, right } => {
                let lv = self.eval_and_check_expr(left, state);
                let rv = self.eval_and_check_expr(right, state);
                match (op, lv, rv) {
                    (BinaryOp::Add, SymVal::Int(a), SymVal::Int(b)) => {
                        let res = Term::Add(Box::new(a), Box::new(b));
                        self.maybe_check_safe_int(&res, expr.span, state);
                        SymVal::Int(res)
                    }
                    (BinaryOp::Sub, SymVal::Int(a), SymVal::Int(b)) => {
                        let res = Term::Sub(Box::new(a), Box::new(b));
                        self.maybe_check_safe_int(&res, expr.span, state);
                        SymVal::Int(res)
                    }
                    (BinaryOp::Mul, SymVal::Int(a), SymVal::Int(b)) => {
                        let res = Term::Mul(Box::new(a), Box::new(b));
                        self.maybe_check_safe_int(&res, expr.span, state);
                        SymVal::Int(res)
                    }
                    (BinaryOp::Div, SymVal::Int(a), SymVal::Int(b)) => {
                        let goal = Formula::Neq(b.clone(), Term::IntConst(0));
                        self.check_obligation(
                            ObligationKind::DivisionByZero,
                            "divisor must not be zero".to_string(),
                            expr.span,
                            &goal,
                            state,
                        );
                        SymVal::Int(Term::Div(Box::new(a), Box::new(b)))
                    }
                    (BinaryOp::Mod, SymVal::Int(a), SymVal::Int(b)) => {
                        let goal = Formula::Neq(b.clone(), Term::IntConst(0));
                        self.check_obligation(
                            ObligationKind::DivisionByZero,
                            "modulo divisor must not be zero".to_string(),
                            expr.span,
                            &goal,
                            state,
                        );
                        SymVal::Int(Term::Mod(Box::new(a), Box::new(b)))
                    }
                    (BinaryOp::Eq, SymVal::Int(a), SymVal::Int(b)) => {
                        SymVal::Bool(Formula::Eq(a, b))
                    }
                    (BinaryOp::Neq, SymVal::Int(a), SymVal::Int(b)) => {
                        SymVal::Bool(Formula::Neq(a, b))
                    }
                    (BinaryOp::Lt, SymVal::Int(a), SymVal::Int(b)) => {
                        SymVal::Bool(Formula::Lt(a, b))
                    }
                    (BinaryOp::Lte, SymVal::Int(a), SymVal::Int(b)) => {
                        SymVal::Bool(Formula::Lte(a, b))
                    }
                    (BinaryOp::Gt, SymVal::Int(a), SymVal::Int(b)) => {
                        SymVal::Bool(Formula::Gt(a, b))
                    }
                    (BinaryOp::Gte, SymVal::Int(a), SymVal::Int(b)) => {
                        SymVal::Bool(Formula::Gte(a, b))
                    }
                    (BinaryOp::Eq, SymVal::Bool(a), SymVal::Bool(b)) => {
                        SymVal::Bool(Formula::Iff(Box::new(a), Box::new(b)))
                    }
                    (BinaryOp::Neq, SymVal::Bool(a), SymVal::Bool(b)) => SymVal::Bool(
                        Formula::Not(Box::new(Formula::Iff(Box::new(a), Box::new(b)))),
                    ),
                    (BinaryOp::And, SymVal::Bool(a), SymVal::Bool(b)) => {
                        SymVal::Bool(Formula::And(vec![a, b]))
                    }
                    (BinaryOp::Or, SymVal::Bool(a), SymVal::Bool(b)) => {
                        SymVal::Bool(Formula::Or(vec![a, b]))
                    }
                    _ => {
                        if expr.ty == Type::Flag {
                            SymVal::Bool(state.fresh_bool("bin"))
                        } else {
                            SymVal::Opaque(state.fresh_int("bin"))
                        }
                    }
                }
            }
            CheckedExprKind::Between {
                value,
                low,
                high,
                negated,
            } => {
                let vv = self.eval_and_check_expr(value, state);
                let lv = self.eval_and_check_expr(low, state);
                let hv = self.eval_and_check_expr(high, state);
                if let (SymVal::Int(v), SymVal::Int(lo), SymVal::Int(hi)) = (vv, lv, hv) {
                    let f = Formula::And(vec![Formula::Gte(v.clone(), lo), Formula::Lte(v, hi)]);
                    SymVal::Bool(if *negated {
                        Formula::Not(Box::new(f))
                    } else {
                        f
                    })
                } else {
                    SymVal::Bool(state.fresh_bool("between"))
                }
            }
            CheckedExprKind::Clamp { value, low, high } => {
                let vv = self.eval_and_check_expr(value, state);
                let lv = self.eval_and_check_expr(low, state);
                let hv = self.eval_and_check_expr(high, state);
                if let (SymVal::Int(v), SymVal::Int(lo), SymVal::Int(hi)) = (vv, lv, hv) {
                    SymVal::Int(Term::Clamp {
                        value: Box::new(v),
                        low: Box::new(lo),
                        high: Box::new(hi),
                    })
                } else {
                    SymVal::Opaque(state.fresh_int("clamp"))
                }
            }
            CheckedExprKind::Percent {
                value,
                rate,
                subtract,
            } => {
                let vv = self.eval_and_check_expr(value, state);
                let rv = self.eval_and_check_expr(rate, state);
                if let (SymVal::Int(v), SymVal::Int(r)) = (vv, rv) {
                    SymVal::Int(Term::PercentRound {
                        value: Box::new(v),
                        rate: Box::new(r),
                        subtract: *subtract,
                    })
                } else {
                    SymVal::Opaque(state.fresh_int("pct"))
                }
            }
            CheckedExprKind::RecordLit {
                module_id,
                name,
                fields,
            } => {
                let mut map = BTreeMap::new();
                for (fname, fexpr) in fields {
                    let fv = self.eval_and_check_expr(fexpr, state);
                    map.insert(fname.clone(), fv);
                }
                let rec_val = SymVal::Record(map);
                if let Some(rec) = self.program.record_def(*module_id, name) {
                    self.check_record_invariants(rec, &rec_val, expr.span, state);
                }
                rec_val
            }
            CheckedExprKind::RecordUpdate {
                module_id,
                name,
                base,
                updates,
            } => {
                let base_val = self.eval_and_check_expr(base, state);
                let mut map = match base_val {
                    SymVal::Record(m) => m,
                    _ => BTreeMap::new(),
                };
                for (fname, fexpr) in updates {
                    let fv = self.eval_and_check_expr(fexpr, state);
                    map.insert(fname.clone(), fv);
                }
                let rec_val = SymVal::Record(map);
                if let Some(rec) = self.program.record_def(*module_id, name) {
                    self.check_record_invariants(rec, &rec_val, expr.span, state);
                }
                rec_val
            }
            CheckedExprKind::FieldAccess { target, field } => {
                let base = self.eval_and_check_expr(target, state);
                if let SymVal::Record(map) = base
                    && let Some(fv) = map.get(field)
                {
                    return fv.clone();
                }
                if expr.ty == Type::Whole {
                    SymVal::Int(state.fresh_int(field))
                } else if expr.ty == Type::Flag {
                    SymVal::Bool(state.fresh_bool(field))
                } else {
                    SymVal::Opaque(state.fresh_int(field))
                }
            }
            CheckedExprKind::Call { callee, args } => {
                let arg_vals: Vec<SymVal> = args
                    .iter()
                    .map(|a| self.eval_and_check_expr(a, state))
                    .collect();
                match callee {
                    CallTarget::Builtin(crate::types::BuiltinFunc::Ok) => {
                        let inner = arg_vals
                            .into_iter()
                            .next()
                            .unwrap_or_else(|| SymVal::Opaque(state.fresh_int("ok")));
                        SymVal::ResultOk(Box::new(inner))
                    }
                    CallTarget::Builtin(crate::types::BuiltinFunc::Error) => SymVal::ResultErr,
                    CallTarget::ModuleFunc { module_id, name } => {
                        if let Some(callee_fn) = self
                            .program
                            .modules
                            .get(*module_id)
                            .and_then(|m| m.functions.iter().find(|f| f.name == *name))
                        {
                            // Check parameter refinements at call site.
                            for ((_, pref), (aval, aexpr)) in callee_fn
                                .param_refinements
                                .iter()
                                .enumerate()
                                .zip(arg_vals.iter().zip(args.iter()))
                            {
                                if let Some(refinement) = pref
                                    && let Some(goal) = eval_refinement_formula(
                                        self.program,
                                        refinement,
                                        aval,
                                        state,
                                    )
                                {
                                    self.check_obligation(
                                        ObligationKind::ParamRefinement,
                                        format!(
                                            "argument to '{}' satisfies refinement '{}'",
                                            callee_fn.name, refinement.type_name
                                        ),
                                        aexpr.span,
                                        &goal,
                                        state,
                                    );
                                }
                            }
                            // Check callee `require` preconditions at call site.
                            if !callee_fn.requires.is_empty() {
                                let saved = state.env.clone();
                                for ((pname, _), aval) in callee_fn.params.iter().zip(&arg_vals) {
                                    state.env.insert(pname.clone(), aval.clone());
                                }
                                for req in &callee_fn.requires {
                                    if let Some(goal) = eval_formula(self.program, &req.expr, state)
                                    {
                                        let desc = req.label.clone().unwrap_or_else(|| {
                                            format!("precondition of '{}' holds", callee_fn.name)
                                        });
                                        self.check_obligation(
                                            ObligationKind::CallPrecondition,
                                            desc,
                                            expr.span,
                                            &goal,
                                            state,
                                        );
                                    }
                                }
                                state.env = saved;
                            }
                            // Check recursive self-call `decreases` termination measure!
                            if *module_id == self.module.id
                                && callee_fn.name == self.func.name
                                && let (Some(dec_expr), Some((entry_term, _))) =
                                    (&self.func.decreases, &self.entry_decreases)
                            {
                                let saved = state.env.clone();
                                for ((pname, _), aval) in callee_fn.params.iter().zip(&arg_vals) {
                                    state.env.insert(pname.clone(), aval.clone());
                                }
                                let call_measure = eval_pure_expr(self.program, dec_expr, state);
                                state.env = saved;
                                if let Some(SymVal::Int(call_term)) = call_measure {
                                    let goal = Formula::And(vec![
                                        Formula::Gte(entry_term.clone(), Term::IntConst(0)),
                                        Formula::Gte(call_term.clone(), Term::IntConst(0)),
                                        Formula::Lt(call_term, entry_term.clone()),
                                    ]);
                                    self.check_obligation(
                                        ObligationKind::Termination,
                                        format!(
                                            "recursive call to '{}' strictly decreases termination measure",
                                            callee_fn.name
                                        ),
                                        expr.span,
                                        &goal,
                                        state,
                                    );
                                }
                            }
                            // Produce symbolic return value and assume callee postconditions + return refinement!
                            let ret_sym = make_call_return_sym(callee_fn, &arg_vals, state);
                            if let Some(ref ret_ref) = callee_fn.return_refinement
                                && let Some(f) =
                                    eval_refinement_formula(self.program, ret_ref, &ret_sym, state)
                            {
                                state.assume(f);
                            }
                            if !callee_fn.ensures.is_empty() {
                                let saved = state.env.clone();
                                for ((pname, _), aval) in callee_fn.params.iter().zip(&arg_vals) {
                                    state.env.insert(pname.clone(), aval.clone());
                                }
                                state.env.insert("result".to_string(), ret_sym.clone());
                                for ens in &callee_fn.ensures {
                                    if let Some(f) = eval_formula(self.program, &ens.expr, state) {
                                        state.assume(f);
                                    }
                                }
                                state.env = saved;
                            }
                            return ret_sym;
                        }
                        fresh_val_for_type(&expr.ty, state)
                    }
                    _ => fresh_val_for_type(&expr.ty, state),
                }
            }
            CheckedExprKind::IfExpr {
                condition,
                then_expr,
                else_expr,
            } => {
                let _ = self.eval_and_check_expr(condition, state);
                let cf = eval_formula(self.program, condition, state);
                let tv = self.eval_and_check_expr(then_expr, state);
                let ev = self.eval_and_check_expr(else_expr, state);
                match (cf, tv, ev) {
                    (Some(c), SymVal::Int(t), SymVal::Int(e)) => {
                        SymVal::Int(Term::Ite(Box::new(c), Box::new(t), Box::new(e)))
                    }
                    (Some(c), SymVal::Bool(t), SymVal::Bool(e)) => SymVal::Bool(Formula::Or(vec![
                        Formula::And(vec![c.clone(), t]),
                        Formula::And(vec![Formula::Not(Box::new(c)), e]),
                    ])),
                    _ => fresh_val_for_type(&expr.ty, state),
                }
            }
            CheckedExprKind::StateCheck { expr: inner, check } => {
                let v = self.eval_and_check_expr(inner, state);
                match (check, v) {
                    (StateCheckKind::IsOk, SymVal::ResultOk(_)) => SymVal::Bool(Formula::True),
                    (StateCheckKind::IsOk, SymVal::ResultErr) => SymVal::Bool(Formula::False),
                    (StateCheckKind::IsError, SymVal::ResultErr) => SymVal::Bool(Formula::True),
                    (StateCheckKind::IsError, SymVal::ResultOk(_)) => SymVal::Bool(Formula::False),
                    (StateCheckKind::IsSome, SymVal::Opt { is_some, .. }) => SymVal::Bool(is_some),
                    (StateCheckKind::IsNone, SymVal::Opt { is_some, .. }) => {
                        SymVal::Bool(Formula::Not(Box::new(is_some)))
                    }
                    _ => SymVal::Bool(state.fresh_bool("state")),
                }
            }
            CheckedExprKind::LengthOf(inner) => {
                let v = self.eval_and_check_expr(inner, state);
                match v {
                    SymVal::Array(arr) => SymVal::Int(Term::Len(Box::new(arr))),
                    _ => {
                        let len = state.fresh_int("len");
                        state.assume(Formula::Gte(len.clone(), Term::IntConst(0)));
                        SymVal::Int(len)
                    }
                }
            }
            CheckedExprKind::ItemAt { index, list } => {
                let tv = self.eval_and_check_expr(list, state);
                let iv = self.eval_and_check_expr(index, state);
                if let (SymVal::Array(arr), SymVal::Int(idx)) = (tv, iv) {
                    let in_bounds = Formula::And(vec![
                        Formula::Gte(idx.clone(), Term::IntConst(0)),
                        Formula::Lt(idx.clone(), Term::Len(Box::new(arr.clone()))),
                    ]);
                    let sel = Term::Select(Box::new(arr), Box::new(idx));
                    let inner_val = match &expr.ty {
                        Type::Optional(inner) if **inner == Type::Whole => SymVal::Int(sel),
                        _ => SymVal::Opaque(sel),
                    };
                    SymVal::Opt {
                        is_some: in_bounds,
                        val: Box::new(inner_val),
                    }
                } else {
                    fresh_val_for_type(&expr.ty, state)
                }
            }
            CheckedExprKind::OrDefault {
                expr: inner,
                fallback,
                is_result,
            } => {
                let iv = self.eval_and_check_expr(inner, state);
                let fv = self.eval_and_check_expr(fallback, state);
                if !*is_result
                    && let SymVal::Opt { is_some, val } = iv
                {
                    match (*val, fv) {
                        (SymVal::Int(v), SymVal::Int(fb)) => {
                            return SymVal::Int(Term::Ite(
                                Box::new(is_some),
                                Box::new(v),
                                Box::new(fb),
                            ));
                        }
                        (SymVal::Bool(v), SymVal::Bool(fb)) => {
                            return SymVal::Bool(Formula::Or(vec![
                                Formula::And(vec![is_some.clone(), v]),
                                Formula::And(vec![Formula::Not(Box::new(is_some)), fb]),
                            ]));
                        }
                        _ => {}
                    }
                }
                fresh_val_for_type(&expr.ty, state)
            }
            CheckedExprKind::ListLit(items) => {
                let mut arr = state.fresh_array("list");
                state.assume(Formula::Eq(
                    Term::Len(Box::new(arr.clone())),
                    Term::IntConst(items.len() as i128),
                ));
                for (i, item) in items.iter().enumerate() {
                    let iv = self.eval_and_check_expr(item, state);
                    if let SymVal::Int(t) = iv {
                        arr = Term::Store(
                            Box::new(arr),
                            Box::new(Term::IntConst(i as i128)),
                            Box::new(t),
                        );
                    }
                }
                SymVal::Array(arr)
            }
            CheckedExprKind::Rows {
                list,
                filters,
                take,
                ..
            } => {
                let lv = self.eval_and_check_expr(list, state);
                let _ = filters;
                let res = state.fresh_array("rows");
                if let SymVal::Array(src_arr) = lv {
                    state.assume(Formula::Lte(
                        Term::Len(Box::new(res.clone())),
                        Term::Len(Box::new(src_arr)),
                    ));
                }
                if let Some(t_expr) = take {
                    let tv = self.eval_and_check_expr(t_expr, state);
                    if let SymVal::Int(n) = tv {
                        state.assume(Formula::Implies(
                            Box::new(Formula::Gte(n.clone(), Term::IntConst(0))),
                            Box::new(Formula::Lte(Term::Len(Box::new(res.clone())), n.clone())),
                        ));
                        state.assume(Formula::Implies(
                            Box::new(Formula::Lt(n, Term::IntConst(0))),
                            Box::new(Formula::Eq(
                                Term::Len(Box::new(res.clone())),
                                Term::IntConst(0),
                            )),
                        ));
                    }
                }
                SymVal::Array(res)
            }
            CheckedExprKind::CapabilityCall { args, .. } => {
                for a in args {
                    let _ = self.eval_and_check_expr(a, state);
                }
                fresh_val_for_type(&expr.ty, state)
            }
            CheckedExprKind::InterpolatedString(parts) => {
                for part in parts {
                    if let crate::types::CheckedStringPart::Expr(e) = part {
                        let _ = self.eval_and_check_expr(e, state);
                    }
                }
                fresh_val_for_type(&expr.ty, state)
            }
            CheckedExprKind::MapLit(pairs) => {
                for (k, v) in pairs {
                    let _ = self.eval_and_check_expr(k, state);
                    let _ = self.eval_and_check_expr(v, state);
                }
                fresh_val_for_type(&expr.ty, state)
            }
            CheckedExprKind::ObjectLit(fields)
            | CheckedExprKind::ChoiceConstruct { args: fields, .. } => {
                for (_, e) in fields {
                    let _ = self.eval_and_check_expr(e, state);
                }
                fresh_val_for_type(&expr.ty, state)
            }
            CheckedExprKind::OrFail { expr: inner, .. } => {
                let v = self.eval_and_check_expr(inner, state);
                match v {
                    SymVal::ResultOk(ok) => *ok,
                    _ => fresh_val_for_type(&expr.ty, state),
                }
            }
            CheckedExprKind::SumOf { list, .. } => {
                let _ = self.eval_and_check_expr(list, state);
                fresh_val_for_type(&expr.ty, state)
            }
            CheckedExprKind::Distinct(inner)
            | CheckedExprKind::Round(inner)
            | CheckedExprKind::LastOf(inner)
            | CheckedExprKind::Await(inner)
            | CheckedExprKind::TargetCast { expr: inner, .. }
            | CheckedExprKind::OptionalField { target: inner, .. } => {
                let _ = self.eval_and_check_expr(inner, state);
                fresh_val_for_type(&expr.ty, state)
            }
            CheckedExprKind::JoinText { list: a, sep: b }
            | CheckedExprKind::ValueAt { key: a, map: b }
            | CheckedExprKind::Combinator {
                receiver: a,
                arg: b,
                ..
            } => {
                let _ = self.eval_and_check_expr(a, state);
                let _ = self.eval_and_check_expr(b, state);
                fresh_val_for_type(&expr.ty, state)
            }
            CheckedExprKind::FilterList {
                list, predicate, ..
            } => {
                let _ = self.eval_and_check_expr(list, state);
                let _ = self.eval_and_check_expr(predicate, state);
                fresh_val_for_type(&expr.ty, state)
            }
            CheckedExprKind::MapList {
                list, transform, ..
            } => {
                let _ = self.eval_and_check_expr(list, state);
                let _ = self.eval_and_check_expr(transform, state);
                fresh_val_for_type(&expr.ty, state)
            }
            CheckedExprKind::IfNarrow {
                subject,
                guard,
                then_expr,
                else_expr,
                ..
            } => {
                let _ = self.eval_and_check_expr(subject, state);
                if let Some(g) = guard {
                    let _ = self.eval_and_check_expr(g, state);
                }
                let _ = self.eval_and_check_expr(then_expr, state);
                let _ = self.eval_and_check_expr(else_expr, state);
                fresh_val_for_type(&expr.ty, state)
            }
            CheckedExprKind::HostCall { callee, args, .. }
            | CheckedExprKind::HostNew { callee, args, .. } => {
                let _ = self.eval_and_check_expr(callee, state);
                for a in args {
                    let _ = self.eval_and_check_expr(a, state);
                }
                fresh_val_for_type(&expr.ty, state)
            }
            _ => fresh_val_for_type(&expr.ty, state),
        }
    }

    fn check_record_invariants(
        &mut self,
        rec: &CheckedRecord,
        rec_val: &SymVal,
        span: Span,
        state: &mut SymState,
    ) {
        if rec.invariants.is_empty() {
            return;
        }
        let SymVal::Record(field_map) = rec_val else {
            return;
        };
        let saved = state.env.clone();
        for (k, v) in field_map {
            state.env.insert(k.clone(), v.clone());
        }
        for inv in &rec.invariants {
            if let Some(goal) = eval_formula(self.program, &inv.expr, state) {
                let desc = inv
                    .label
                    .clone()
                    .unwrap_or_else(|| format!("record '{}' invariant holds", rec.name));
                self.check_obligation(ObligationKind::RecordInvariant, desc, span, &goal, state);
            }
        }
        state.env = saved;
    }

    fn maybe_check_safe_int(&mut self, term: &Term, span: Span, state: &SymState) {
        if !self.options.check_js_safe_int {
            return;
        }
        let goal = Formula::And(vec![
            Formula::Gte(term.clone(), Term::IntConst(-JS_MAX_SAFE_INTEGER)),
            Formula::Lte(term.clone(), Term::IntConst(JS_MAX_SAFE_INTEGER)),
        ]);
        self.check_obligation(
            ObligationKind::SafeIntegerBounds,
            "integer result stays within JavaScript safe integer range (|x| <= 2^53 - 1)"
                .to_string(),
            span,
            &goal,
            state,
        );
    }
}

fn fresh_val_for_type(ty: &Type, state: &mut SymState) -> SymVal {
    match ty {
        Type::Whole => SymVal::Int(state.fresh_int("val")),
        Type::Flag => SymVal::Bool(state.fresh_bool("flag")),
        Type::List(_) => SymVal::Array(state.fresh_array("list")),
        _ => SymVal::Opaque(state.fresh_int("opaque")),
    }
}

fn havoc_sym_val(val: &SymVal, prefix: &str, state: &mut SymState) -> SymVal {
    match val {
        SymVal::Int(_) => SymVal::Int(state.fresh_int(prefix)),
        SymVal::Bool(_) => SymVal::Bool(state.fresh_bool(prefix)),
        SymVal::Array(_) => SymVal::Array(state.fresh_array(prefix)),
        SymVal::Opt { val, .. } => SymVal::Opt {
            is_some: state.fresh_bool(prefix),
            val: Box::new(havoc_sym_val(val, prefix, state)),
        },
        SymVal::Record(fields) => {
            let mut next = BTreeMap::new();
            for (k, v) in fields {
                next.insert(k.clone(), havoc_sym_val(v, &format!("{}_{}", prefix, k), state));
            }
            SymVal::Record(next)
        }
        SymVal::ResultOk(inner) => {
            SymVal::ResultOk(Box::new(havoc_sym_val(inner, prefix, state)))
        }
        SymVal::ResultErr => SymVal::ResultErr,
        SymVal::Opaque(_) => SymVal::Opaque(state.fresh_int(prefix)),
    }
}

fn havoc_vars(state: &mut SymState, mutated: &std::collections::BTreeSet<String>) {
    for name in mutated {
        if let Some(existing) = state.env.get(name).cloned() {
            let fresh = havoc_sym_val(&existing, name, state);
            state.env.insert(name.clone(), fresh);
        }
    }
}

fn collect_mutated_vars(stmts: &[CheckedStmt], out: &mut std::collections::BTreeSet<String>) {
    for stmt in stmts {
        match &stmt.kind {
            CheckedStmtKind::Set { name, .. } => {
                out.insert(name.clone());
            }
            CheckedStmtKind::Append { target, .. }
            | CheckedStmtKind::Put { target, .. }
            | CheckedStmtKind::Remove { target, .. } => {
                out.insert(target.clone());
            }
            CheckedStmtKind::If {
                then_stmts,
                else_stmts,
                ..
            } => {
                collect_mutated_vars(then_stmts, out);
                if let Some(es) = else_stmts {
                    collect_mutated_vars(es, out);
                }
            }
            CheckedStmtKind::Match { arms, .. } => {
                for a in arms {
                    collect_mutated_vars(&a.body, out);
                }
            }
            CheckedStmtKind::While { body, .. }
            | CheckedStmtKind::ForRange { body, .. }
            | CheckedStmtKind::ForEachList { body, .. }
            | CheckedStmtKind::ForEachMap { body, .. }
            | CheckedStmtKind::ForEachAwait { body, .. }
            | CheckedStmtKind::Provide { body, .. } => {
                collect_mutated_vars(body, out);
            }
            _ => {}
        }
    }
}

fn make_call_return_sym(callee: &CheckedFunction, args: &[SymVal], state: &mut SymState) -> SymVal {
    if callee.return_type == Type::Whole {
        let int_args: Option<Vec<Term>> = args
            .iter()
            .map(|a| match a {
                SymVal::Int(t) => Some(t.clone()),
                _ => None,
            })
            .collect();
        if callee.is_pure
            && let Some(targs) = int_args
            && !targs.is_empty()
        {
            return SymVal::Int(Term::App(callee.name.clone(), targs));
        }
        return SymVal::Int(state.fresh_int(&callee.name));
    }
    fresh_val_for_type(&callee.return_type, state)
}

/// Pure symbolic expression evaluator (no side effects on obligations) for contracts,
/// refinements, and semantic diff equivalence checking.
pub(crate) fn eval_formula(
    program: &CheckedProgram,
    expr: &CheckedExpr,
    state: &mut SymState,
) -> Option<Formula> {
    match eval_pure_expr(program, expr, state)? {
        SymVal::Bool(f) => Some(f),
        _ => None,
    }
}

pub(crate) fn eval_pure_expr(
    program: &CheckedProgram,
    expr: &CheckedExpr,
    state: &mut SymState,
) -> Option<SymVal> {
    match &expr.kind {
        CheckedExprKind::IntLit(n) => Some(SymVal::Int(Term::IntConst(*n as i128))),
        CheckedExprKind::BoolLit(b) => Some(SymVal::Bool(if *b {
            Formula::True
        } else {
            Formula::False
        })),
        CheckedExprKind::LocalVar(name) => state.env.get(name).cloned(),
        CheckedExprKind::Unary { op, expr: inner } => {
            let v = eval_pure_expr(program, inner, state)?;
            match (op, v) {
                (UnaryOp::Neg, SymVal::Int(t)) => Some(SymVal::Int(Term::Neg(Box::new(t)))),
                (UnaryOp::Not, SymVal::Bool(f)) => Some(SymVal::Bool(Formula::Not(Box::new(f)))),
                _ => None,
            }
        }
        CheckedExprKind::Binary { op, left, right } => {
            let lv = eval_pure_expr(program, left, state)?;
            let rv = eval_pure_expr(program, right, state)?;
            match (op, lv, rv) {
                (BinaryOp::Add, SymVal::Int(a), SymVal::Int(b)) => {
                    Some(SymVal::Int(Term::Add(Box::new(a), Box::new(b))))
                }
                (BinaryOp::Sub, SymVal::Int(a), SymVal::Int(b)) => {
                    Some(SymVal::Int(Term::Sub(Box::new(a), Box::new(b))))
                }
                (BinaryOp::Mul, SymVal::Int(a), SymVal::Int(b)) => {
                    Some(SymVal::Int(Term::Mul(Box::new(a), Box::new(b))))
                }
                (BinaryOp::Div, SymVal::Int(a), SymVal::Int(b)) => {
                    Some(SymVal::Int(Term::Div(Box::new(a), Box::new(b))))
                }
                (BinaryOp::Mod, SymVal::Int(a), SymVal::Int(b)) => {
                    Some(SymVal::Int(Term::Mod(Box::new(a), Box::new(b))))
                }
                (BinaryOp::Eq, SymVal::Int(a), SymVal::Int(b)) => {
                    Some(SymVal::Bool(Formula::Eq(a, b)))
                }
                (BinaryOp::Neq, SymVal::Int(a), SymVal::Int(b)) => {
                    Some(SymVal::Bool(Formula::Neq(a, b)))
                }
                (BinaryOp::Lt, SymVal::Int(a), SymVal::Int(b)) => {
                    Some(SymVal::Bool(Formula::Lt(a, b)))
                }
                (BinaryOp::Lte, SymVal::Int(a), SymVal::Int(b)) => {
                    Some(SymVal::Bool(Formula::Lte(a, b)))
                }
                (BinaryOp::Gt, SymVal::Int(a), SymVal::Int(b)) => {
                    Some(SymVal::Bool(Formula::Gt(a, b)))
                }
                (BinaryOp::Gte, SymVal::Int(a), SymVal::Int(b)) => {
                    Some(SymVal::Bool(Formula::Gte(a, b)))
                }
                (BinaryOp::Eq, SymVal::Bool(a), SymVal::Bool(b)) => {
                    Some(SymVal::Bool(Formula::Iff(Box::new(a), Box::new(b))))
                }
                (BinaryOp::Neq, SymVal::Bool(a), SymVal::Bool(b)) => Some(SymVal::Bool(
                    Formula::Not(Box::new(Formula::Iff(Box::new(a), Box::new(b)))),
                )),
                (BinaryOp::And, SymVal::Bool(a), SymVal::Bool(b)) => {
                    Some(SymVal::Bool(Formula::And(vec![a, b])))
                }
                (BinaryOp::Or, SymVal::Bool(a), SymVal::Bool(b)) => {
                    Some(SymVal::Bool(Formula::Or(vec![a, b])))
                }
                _ => None,
            }
        }
        CheckedExprKind::Between {
            value,
            low,
            high,
            negated,
        } => {
            let SymVal::Int(v) = eval_pure_expr(program, value, state)? else {
                return None;
            };
            let SymVal::Int(lo) = eval_pure_expr(program, low, state)? else {
                return None;
            };
            let SymVal::Int(hi) = eval_pure_expr(program, high, state)? else {
                return None;
            };
            let f = Formula::And(vec![Formula::Gte(v.clone(), lo), Formula::Lte(v, hi)]);
            Some(SymVal::Bool(if *negated {
                Formula::Not(Box::new(f))
            } else {
                f
            }))
        }
        CheckedExprKind::Clamp { value, low, high } => {
            let SymVal::Int(v) = eval_pure_expr(program, value, state)? else {
                return None;
            };
            let SymVal::Int(lo) = eval_pure_expr(program, low, state)? else {
                return None;
            };
            let SymVal::Int(hi) = eval_pure_expr(program, high, state)? else {
                return None;
            };
            Some(SymVal::Int(Term::Clamp {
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
            let SymVal::Int(v) = eval_pure_expr(program, value, state)? else {
                return None;
            };
            let SymVal::Int(r) = eval_pure_expr(program, rate, state)? else {
                return None;
            };
            Some(SymVal::Int(Term::PercentRound {
                value: Box::new(v),
                rate: Box::new(r),
                subtract: *subtract,
            }))
        }
        CheckedExprKind::FieldAccess { target, field } => {
            let SymVal::Record(map) = eval_pure_expr(program, target, state)? else {
                return None;
            };
            map.get(field).cloned()
        }
        CheckedExprKind::IfExpr {
            condition,
            then_expr,
            else_expr,
        } => {
            let c = eval_formula(program, condition, state)?;
            let tv = eval_pure_expr(program, then_expr, state)?;
            let ev = eval_pure_expr(program, else_expr, state)?;
            match (tv, ev) {
                (SymVal::Int(t), SymVal::Int(e)) => Some(SymVal::Int(Term::Ite(
                    Box::new(c),
                    Box::new(t),
                    Box::new(e),
                ))),
                (SymVal::Bool(t), SymVal::Bool(e)) => Some(SymVal::Bool(Formula::Or(vec![
                    Formula::And(vec![c.clone(), t]),
                    Formula::And(vec![Formula::Not(Box::new(c)), e]),
                ]))),
                _ => None,
            }
        }
        CheckedExprKind::LengthOf(inner) => match eval_pure_expr(program, inner, state)? {
            SymVal::Array(arr) => Some(SymVal::Int(Term::Len(Box::new(arr)))),
            _ => None,
        },
        CheckedExprKind::ItemAt { index, list } => {
            let SymVal::Array(arr) = eval_pure_expr(program, list, state)? else {
                return None;
            };
            let SymVal::Int(idx) = eval_pure_expr(program, index, state)? else {
                return None;
            };
            let in_bounds = Formula::And(vec![
                Formula::Gte(idx.clone(), Term::IntConst(0)),
                Formula::Lt(idx.clone(), Term::Len(Box::new(arr.clone()))),
            ]);
            Some(SymVal::Opt {
                is_some: in_bounds,
                val: Box::new(SymVal::Int(Term::Select(Box::new(arr), Box::new(idx)))),
            })
        }
        CheckedExprKind::OrDefault {
            expr: inner,
            fallback,
            is_result,
        } if !*is_result => {
            let SymVal::Opt { is_some, val } = eval_pure_expr(program, inner, state)? else {
                return None;
            };
            let fb = eval_pure_expr(program, fallback, state)?;
            match (*val, fb) {
                (SymVal::Int(v), SymVal::Int(f)) => Some(SymVal::Int(Term::Ite(
                    Box::new(is_some),
                    Box::new(v),
                    Box::new(f),
                ))),
                (SymVal::Bool(v), SymVal::Bool(f)) => Some(SymVal::Bool(Formula::Or(vec![
                    Formula::And(vec![is_some.clone(), v]),
                    Formula::And(vec![Formula::Not(Box::new(is_some)), f]),
                ]))),
                _ => None,
            }
        }
        CheckedExprKind::StateCheck { expr: inner, check } => {
            if let SymVal::Opt { is_some, .. } = eval_pure_expr(program, inner, state)? {
                match check {
                    StateCheckKind::IsSome => Some(SymVal::Bool(is_some)),
                    StateCheckKind::IsNone => Some(SymVal::Bool(Formula::Not(Box::new(is_some)))),
                    _ => None,
                }
            } else {
                None
            }
        }
        CheckedExprKind::Call { callee, args } => {
            if let CallTarget::ModuleFunc { module_id, name } = callee {
                let _ = program.modules.get(*module_id);
                let mut targs = Vec::with_capacity(args.len());
                for a in args {
                    match eval_pure_expr(program, a, state)? {
                        SymVal::Int(t) => targs.push(t),
                        _ => return None,
                    }
                }
                return Some(SymVal::Int(Term::App(name.clone(), targs)));
            }
            None
        }
        _ => None,
    }
}

fn bind_pattern_condition(
    pattern: &crate::types::CheckedPattern,
    subject: &SymVal,
    state: &mut SymState,
) -> Option<Formula> {
    use crate::types::CheckedPattern;
    match pattern {
        CheckedPattern::Wildcard => None,
        CheckedPattern::Bind { name, .. } => {
            state.env.insert(name.clone(), subject.clone());
            None
        }
        CheckedPattern::IntLit(n) => match subject {
            SymVal::Int(t) => Some(Formula::Eq(t.clone(), Term::IntConst(*n as i128))),
            _ => None,
        },
        CheckedPattern::BoolLit(b) => match subject {
            SymVal::Bool(f) => Some(if *b {
                f.clone()
            } else {
                Formula::Not(Box::new(f.clone()))
            }),
            _ => None,
        },
        CheckedPattern::Or(alts) => {
            let mut formulas = Vec::new();
            for alt in alts {
                if let Some(f) = bind_pattern_condition(alt, subject, state) {
                    formulas.push(f);
                } else {
                    return None;
                }
            }
            if formulas.is_empty() {
                None
            } else {
                Some(Formula::Or(formulas))
            }
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::Target;

    fn check_source(src: &str) -> Result<CheckedProgram, String> {
        crate::compile_source("contracts_test.clarity", src, &[Target::Rust])
            .map(|(_, checked)| checked)
            .map_err(|diags| format!("{diags:?}"))
    }

    #[test]
    fn catches_division_by_zero_inside_interpolated_string_and_append() {
        let unsafe_src = r#"
function riskyPrint(x: Integer) {
    print("{10 / x}")
}

function riskyAppend(x: Integer) returns Integer {
    mutable xs: List of Integer = []
    append 100 / x to xs
    return length of xs
}
"#;
        let checked = check_source(unsafe_src).expect("typecheck unsafe_src");
        let report = verify_program_contracts(&checked, &ContractVerifyOptions::default());
        assert!(
            report.disproved_count() >= 2,
            "expected E605 disproved in both riskyPrint and riskyAppend, got: {:?}",
            report.obligations
        );
        assert!(
            report
                .obligations
                .iter()
                .any(|o| o.function_name == "riskyPrint"
                    && o.kind == ObligationKind::DivisionByZero
                    && matches!(o.result, ProofResult::Disproved { .. }))
        );
        assert!(
            report
                .obligations
                .iter()
                .any(|o| o.function_name == "riskyAppend"
                    && o.kind == ObligationKind::DivisionByZero
                    && matches!(o.result, ProofResult::Disproved { .. }))
        );

        let safe_src = r#"
function safePrint(x: Integer)
    require x != 0
{
    print("{10 / x}")
}

function safeAppend(x: Integer) returns Integer
    require x != 0
{
    mutable xs: List of Integer = []
    append 100 / x to xs
    return length of xs
}
"#;
        let checked_safe = check_source(safe_src).expect("typecheck safe_src");
        let safe_report = verify_program_contracts(&checked_safe, &ContractVerifyOptions::default());
        assert_eq!(
            safe_report.disproved_count(),
            0,
            "expected guarded functions to prove cleanly: {:?}",
            safe_report.obligations
        );
        assert!(safe_report.proved_count() >= 2);
    }
}
