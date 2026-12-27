//! Declarative Clarity `model` verifier.
//!
//! Executes Clarity `CheckedModel` state machines deterministically and feeds them into
//! `crate::formal::model_engine::verify_model` for exhaustive BFS safety checking,
//! deadlock detection, iterative Tarjan SCC liveness checking, and Mermaid rendering.

use std::collections::BTreeMap;
use std::fmt;

use crate::ast::{BinaryOp, ModelFairness, UnaryOp};
use crate::diagnostics::{Diagnostic, Span};
use crate::formal::model_engine::{
    CounterexampleTrace, Fairness, FiniteModel, ModelLimits, ModelReport, ModelVerdict,
    TemporalProperty, verify_model,
};
use crate::types::{
    CheckedExpr, CheckedExprKind, CheckedModel, CheckedModelPropertyKind, CheckedProgram,
    CheckedStmt, CheckedStmtKind,
};

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum ModelValue {
    Int(i64),
    Bool(bool),
    Text(String),
    Variant(String),
    Record(BTreeMap<String, ModelValue>),
}

impl fmt::Display for ModelValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ModelValue::Int(n) => write!(f, "{}", n),
            ModelValue::Bool(b) => write!(f, "{}", b),
            ModelValue::Text(s) => write!(f, "{:?}", s),
            ModelValue::Variant(v) => write!(f, "{}", v),
            ModelValue::Record(fields) => {
                let inner = fields
                    .iter()
                    .map(|(k, v)| format!("{}: {}", k, v))
                    .collect::<Vec<_>>()
                    .join(", ");
                write!(f, "{{ {} }}", inner)
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ModelState {
    pub fields: BTreeMap<String, ModelValue>,
}

impl ModelState {
    pub fn format_compact(&self) -> String {
        self.fields
            .iter()
            .map(|(k, v)| format!("{}={}", k, v))
            .collect::<Vec<_>>()
            .join(", ")
    }
}

pub struct ModelVerificationOutcome {
    pub module_name: String,
    pub model_name: String,
    pub span: Span,
    pub report: ModelReport<ModelState, String>,
}

impl ModelVerificationOutcome {
    pub fn to_diagnostic(&self) -> Option<Diagnostic> {
        match &self.report.verdict {
            ModelVerdict::Proved { .. } => None,
            ModelVerdict::Bounded { stats, reason } => Some(
                Diagnostic::error(
                    "E608",
                    format!(
                        "Model '{}' reached exploration limit ({} states, depth {}): {}",
                        self.model_name, stats.states_explored, stats.max_depth, reason
                    ),
                    self.span,
                )
                .with_hint("Increase 'bounds { maxStates: ... }' or constrain the state space"),
            ),
            ModelVerdict::Violated {
                property,
                detail,
                trace,
                ..
            } => {
                let trace_str = format_counterexample_trace(trace);
                Some(Diagnostic::error(
                    "E607",
                    format!(
                        "Model '{}' violated {}: {}\n{}",
                        self.model_name, property, detail, trace_str
                    ),
                    self.span,
                ))
            }
        }
    }
}

pub fn format_counterexample_trace(trace: &CounterexampleTrace<ModelState, String>) -> String {
    match trace {
        CounterexampleTrace::Finite { steps } => {
            let mut lines = vec!["  Counterexample trace:".to_string()];
            for (idx, step) in steps.iter().enumerate() {
                match &step.action {
                    None => lines.push(format!(
                        "    [{}] init -> {}",
                        idx,
                        step.state.format_compact()
                    )),
                    Some(act) => lines.push(format!(
                        "    [{}] {} -> {}",
                        idx,
                        act,
                        step.state.format_compact()
                    )),
                }
            }
            lines.join("\n")
        }
        CounterexampleTrace::Lasso { stem, cycle } => {
            let mut lines = vec!["  Counterexample lasso trace:".to_string()];
            for (idx, step) in stem.iter().enumerate() {
                match &step.action {
                    None => lines.push(format!(
                        "    stem[{}] init -> {}",
                        idx,
                        step.state.format_compact()
                    )),
                    Some(act) => lines.push(format!(
                        "    stem[{}] {} -> {}",
                        idx,
                        act,
                        step.state.format_compact()
                    )),
                }
            }
            lines.push("    --- repeating cycle ---".to_string());
            for (idx, step) in cycle.iter().enumerate() {
                match &step.action {
                    None => lines.push(format!(
                        "    cycle[{}] -> {}",
                        idx,
                        step.state.format_compact()
                    )),
                    Some(act) => lines.push(format!(
                        "    cycle[{}] {} -> {}",
                        idx,
                        act,
                        step.state.format_compact()
                    )),
                }
            }
            lines.join("\n")
        }
    }
}

/// Verifies a single `model` declaration in `module`.
pub fn verify_single_model(
    module: &crate::types::CheckedModule,
    model: &CheckedModel,
) -> ModelVerificationOutcome {
    let runner = ClarityModelAdapter { model };
    let mut limits = ModelLimits::default();
    if let Some(max) = model.max_states {
        limits.max_states = max;
    }
    let report = verify_model(&runner, &limits);
    ModelVerificationOutcome {
        module_name: module.name.clone(),
        model_name: model.name.clone(),
        span: model.span,
        report,
    }
}

/// Verifies every `model` declaration in `program`.
pub fn verify_program_models(program: &CheckedProgram) -> Vec<ModelVerificationOutcome> {
    let mut outcomes = Vec::new();
    for module in &program.modules {
        for model in &module.models {
            outcomes.push(verify_single_model(module, model));
        }
    }
    outcomes
}

struct ClarityModelAdapter<'a> {
    model: &'a CheckedModel,
}

impl<'a> FiniteModel for ClarityModelAdapter<'a> {
    type State = ModelState;
    type Action = String;

    fn canonical(&self, state: &Self::State) -> Self::State {
        if self.model.symmetry_groups.is_empty() {
            return state.clone();
        }
        let mut fields = state.fields.clone();
        for group in &self.model.symmetry_groups {
            let mut vals: Vec<ModelValue> = group
                .iter()
                .filter_map(|name| fields.get(name).cloned())
                .collect();
            if vals.len() == group.len() {
                vals.sort();
                for (name, val) in group.iter().zip(vals.into_iter()) {
                    fields.insert(name.clone(), val);
                }
            }
        }
        ModelState { fields }
    }

    fn initial_states(&self) -> Vec<Self::State> {
        let mut fields = BTreeMap::new();
        for sf in &self.model.state_fields {
            if let Some(v) = eval_model_expr(&sf.initial, &fields) {
                fields.insert(sf.name.clone(), v);
            }
        }
        vec![ModelState { fields }]
    }

    fn transitions(&self, state: &Self::State) -> Vec<(Self::Action, Self::State)> {
        let mut out = Vec::new();
        for tr in &self.model.transitions {
            if let Some(guard) = &tr.guard {
                if eval_model_expr(guard, &state.fields) != Some(ModelValue::Bool(true)) {
                    continue;
                }
            }
            let mut next_env = state.fields.clone();
            exec_model_stmts(&tr.body, &mut next_env);
            let mut next_fields = BTreeMap::new();
            for sf in &self.model.state_fields {
                if let Some(v) = next_env.get(&sf.name) {
                    next_fields.insert(sf.name.clone(), v.clone());
                }
            }
            out.push((
                tr.name.clone(),
                ModelState {
                    fields: next_fields,
                },
            ));
        }
        out
    }

    fn check_safety(&self, state: &Self::State) -> Vec<(String, String)> {
        let mut broken = Vec::new();
        for prop in &self.model.properties {
            if let CheckedModelPropertyKind::Always(expr) = &prop.kind {
                if eval_model_expr(expr, &state.fields) != Some(ModelValue::Bool(true)) {
                    broken.push((
                        prop.name.clone(),
                        format!(
                            "safety invariant '{}' failed at state {{{}}}",
                            prop.name,
                            state.format_compact()
                        ),
                    ));
                }
            }
        }
        broken
    }

    fn check_no_deadlock(&self) -> bool {
        self.model
            .properties
            .iter()
            .any(|p| matches!(p.kind, CheckedModelPropertyKind::NoDeadlock))
    }

    fn liveness_properties(&self) -> Vec<TemporalProperty> {
        let mut out = Vec::new();
        for prop in &self.model.properties {
            match &prop.kind {
                CheckedModelPropertyKind::Eventually(_) => {
                    out.push(TemporalProperty::Eventually {
                        name: prop.name.clone(),
                    });
                }
                CheckedModelPropertyKind::AlwaysEventually(_) => {
                    out.push(TemporalProperty::AlwaysEventually {
                        name: prop.name.clone(),
                    });
                }
                CheckedModelPropertyKind::LeadsTo { .. } => {
                    out.push(TemporalProperty::LeadsTo {
                        name: prop.name.clone(),
                    });
                }
                CheckedModelPropertyKind::Always(_) | CheckedModelPropertyKind::NoDeadlock => {}
            }
        }
        out
    }

    fn holds_predicate(&self, state: &Self::State, predicate: &str) -> bool {
        if let Some(base) = predicate.strip_suffix("::trigger") {
            if let Some(prop) = self.model.properties.iter().find(|p| p.name == base)
                && let CheckedModelPropertyKind::LeadsTo { trigger, .. } = &prop.kind
            {
                return eval_model_expr(trigger, &state.fields) == Some(ModelValue::Bool(true));
            }
            return false;
        }
        if let Some(base) = predicate.strip_suffix("::target") {
            if let Some(prop) = self.model.properties.iter().find(|p| p.name == base)
                && let CheckedModelPropertyKind::LeadsTo { target, .. } = &prop.kind
            {
                return eval_model_expr(target, &state.fields) == Some(ModelValue::Bool(true));
            }
            return false;
        }
        for prop in &self.model.properties {
            if prop.name == predicate {
                match &prop.kind {
                    CheckedModelPropertyKind::Eventually(e)
                    | CheckedModelPropertyKind::AlwaysEventually(e)
                    | CheckedModelPropertyKind::Always(e) => {
                        return eval_model_expr(e, &state.fields) == Some(ModelValue::Bool(true));
                    }
                    _ => {}
                }
            }
        }
        false
    }

    fn fairness(&self) -> Fairness {
        match self.model.fairness {
            ModelFairness::None => Fairness::None,
            ModelFairness::Weak => Fairness::Weak,
            ModelFairness::Strong => Fairness::Strong,
        }
    }

    fn format_state(&self, state: &Self::State) -> String {
        state.format_compact()
    }

    fn format_action(&self, action: &Self::Action) -> String {
        action.clone()
    }
}

fn exec_model_stmts(stmts: &[CheckedStmt], env: &mut BTreeMap<String, ModelValue>) {
    for stmt in stmts {
        match &stmt.kind {
            CheckedStmtKind::Let { name, value, .. } => {
                if let Some(v) = eval_model_expr(value, env) {
                    env.insert(name.clone(), v);
                }
            }
            CheckedStmtKind::Set { name, value } => {
                if let Some(v) = eval_model_expr(value, env) {
                    env.insert(name.clone(), v);
                }
            }
            CheckedStmtKind::If {
                condition,
                then_stmts,
                else_stmts,
            } => {
                if eval_model_expr(condition, env) == Some(ModelValue::Bool(true)) {
                    exec_model_stmts(then_stmts, env);
                } else if let Some(es) = else_stmts {
                    exec_model_stmts(es, env);
                }
            }
            CheckedStmtKind::Provide { body, .. } => exec_model_stmts(body, env),
            _ => {}
        }
    }
}

fn eval_model_expr(expr: &CheckedExpr, env: &BTreeMap<String, ModelValue>) -> Option<ModelValue> {
    match &expr.kind {
        CheckedExprKind::IntLit(n) => Some(ModelValue::Int(*n)),
        CheckedExprKind::BoolLit(b) => Some(ModelValue::Bool(*b)),
        CheckedExprKind::StringLit(s) => Some(ModelValue::Text(s.clone())),
        CheckedExprKind::LocalVar(name) => env.get(name).cloned(),
        CheckedExprKind::ChoiceUnit { variant_name, .. } => {
            Some(ModelValue::Variant(variant_name.clone()))
        }
        CheckedExprKind::RecordLit { fields, .. } => {
            let mut map = BTreeMap::new();
            for (k, e) in fields {
                map.insert(k.clone(), eval_model_expr(e, env)?);
            }
            Some(ModelValue::Record(map))
        }
        CheckedExprKind::RecordUpdate { base, updates, .. } => {
            let ModelValue::Record(mut map) = eval_model_expr(base, env)? else {
                return None;
            };
            for (k, e) in updates {
                map.insert(k.clone(), eval_model_expr(e, env)?);
            }
            Some(ModelValue::Record(map))
        }
        CheckedExprKind::FieldAccess { target, field } => {
            let ModelValue::Record(map) = eval_model_expr(target, env)? else {
                return None;
            };
            map.get(field).cloned()
        }
        CheckedExprKind::Unary { op, expr: inner } => match (op, eval_model_expr(inner, env)?) {
            (UnaryOp::Neg, ModelValue::Int(n)) => Some(ModelValue::Int(n.wrapping_neg())),
            (UnaryOp::Not, ModelValue::Bool(b)) => Some(ModelValue::Bool(!b)),
            _ => None,
        },
        CheckedExprKind::Binary { op, left, right } => {
            if *op == BinaryOp::And {
                let l = eval_model_expr(left, env)?;
                return match l {
                    ModelValue::Bool(false) => Some(ModelValue::Bool(false)),
                    ModelValue::Bool(true) => eval_model_expr(right, env),
                    _ => None,
                };
            }
            if *op == BinaryOp::Or {
                let l = eval_model_expr(left, env)?;
                return match l {
                    ModelValue::Bool(true) => Some(ModelValue::Bool(true)),
                    ModelValue::Bool(false) => eval_model_expr(right, env),
                    _ => None,
                };
            }
            let l = eval_model_expr(left, env)?;
            let r = eval_model_expr(right, env)?;
            match (op, l, r) {
                (BinaryOp::Add, ModelValue::Int(a), ModelValue::Int(b)) => {
                    Some(ModelValue::Int(a.saturating_add(b)))
                }
                (BinaryOp::Sub, ModelValue::Int(a), ModelValue::Int(b)) => {
                    Some(ModelValue::Int(a.saturating_sub(b)))
                }
                (BinaryOp::Mul, ModelValue::Int(a), ModelValue::Int(b)) => {
                    Some(ModelValue::Int(a.saturating_mul(b)))
                }
                (BinaryOp::Div, ModelValue::Int(a), ModelValue::Int(b)) if b != 0 => {
                    Some(ModelValue::Int(a / b))
                }
                (BinaryOp::Mod, ModelValue::Int(a), ModelValue::Int(b)) if b != 0 => {
                    Some(ModelValue::Int(a % b))
                }
                (BinaryOp::Eq, a, b) => Some(ModelValue::Bool(a == b)),
                (BinaryOp::Neq, a, b) => Some(ModelValue::Bool(a != b)),
                (BinaryOp::Lt, ModelValue::Int(a), ModelValue::Int(b)) => {
                    Some(ModelValue::Bool(a < b))
                }
                (BinaryOp::Lte, ModelValue::Int(a), ModelValue::Int(b)) => {
                    Some(ModelValue::Bool(a <= b))
                }
                (BinaryOp::Gt, ModelValue::Int(a), ModelValue::Int(b)) => {
                    Some(ModelValue::Bool(a > b))
                }
                (BinaryOp::Gte, ModelValue::Int(a), ModelValue::Int(b)) => {
                    Some(ModelValue::Bool(a >= b))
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
            let ModelValue::Int(v) = eval_model_expr(value, env)? else {
                return None;
            };
            let ModelValue::Int(lo) = eval_model_expr(low, env)? else {
                return None;
            };
            let ModelValue::Int(hi) = eval_model_expr(high, env)? else {
                return None;
            };
            let inside = v >= lo && v <= hi;
            Some(ModelValue::Bool(if *negated { !inside } else { inside }))
        }
        CheckedExprKind::Clamp { value, low, high } => {
            let ModelValue::Int(v) = eval_model_expr(value, env)? else {
                return None;
            };
            let ModelValue::Int(lo) = eval_model_expr(low, env)? else {
                return None;
            };
            let ModelValue::Int(hi) = eval_model_expr(high, env)? else {
                return None;
            };
            Some(ModelValue::Int(v.clamp(lo, hi)))
        }
        CheckedExprKind::IfExpr {
            condition,
            then_expr,
            else_expr,
        } => {
            if eval_model_expr(condition, env) == Some(ModelValue::Bool(true)) {
                eval_model_expr(then_expr, env)
            } else {
                eval_model_expr(else_expr, env)
            }
        }
        _ => None,
    }
}
