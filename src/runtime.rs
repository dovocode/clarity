//! Zero-dependency, `#![forbid(unsafe_code)]` in-process Clarity Runtime & Unit Test Evaluator.
//!
//! Executes:
//! - First-class `test "..." { ... }` unit test blocks with rich assertion diffs (`clarity test`).
//! - Interactive or batch Clarity programs (`clarity run <path>` / `--target clarity`).
//! - Built-in `clarity:test`, `clarity:tui`, `clarity:gui`, and core `node:*` virtual modules.

use std::collections::BTreeMap;
use std::fmt;
use std::fs;
use std::path::Path;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use crate::ast::{BinaryOp, QUERY_ROW, StateCheckKind, UnaryOp};
use crate::diagnostics::{Diagnostic, Span};
use crate::gui_host::{self, GuiBackendInfo, GuiEvent, GuiNode, GuiOptions};
use crate::tui_host::{self, TuiKeyEvent, TuiNode, TuiSize};
use crate::types::{
    BuiltinFunc, CallTarget, CheckedCapabilityHandlerMethod, CheckedExpr, CheckedExprKind,
    CheckedFunctionBody, CheckedLambdaBody, CheckedModule, CheckedPattern, CheckedProgram,
    CheckedProvideBinding, CheckedStmt, CheckedStmtKind, CheckedStringPart, CheckedTest,
    CombinatorKind,
};

const VARIANT_TAG: &str = "$variant";
const MAX_CALL_DEPTH: usize = 128;
const MAX_LOOP_STEPS: usize = 200_000;

#[derive(Debug, Clone)]
pub enum Value {
    Int(i64),
    Float(f64),
    Bool(bool),
    Text(String),
    List(Vec<Value>),
    Map(BTreeMap<String, Value>),
    Record(BTreeMap<String, Value>),
    Variant(String),
    Ok(Box<Value>),
    Err(Box<Value>),
    Some(Box<Value>),
    None,
    FuncRef {
        module_id: usize,
        name: String,
    },
    Closure {
        params: Vec<String>,
        captures: BTreeMap<String, Value>,
        body: CheckedLambdaBody,
    },
    Nothing,
}

impl PartialEq for Value {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Value::Int(a), Value::Int(b)) => a == b,
            (Value::Float(a), Value::Float(b)) => a.to_bits() == b.to_bits() || a == b,
            (Value::Int(a), Value::Float(b)) => (*a as f64) == *b,
            (Value::Float(a), Value::Int(b)) => *a == (*b as f64),
            (Value::Bool(a), Value::Bool(b)) => a == b,
            (Value::Text(a), Value::Text(b)) => a == b,
            (Value::List(a), Value::List(b)) => a == b,
            (Value::Map(a), Value::Map(b)) => a == b,
            (Value::Record(a), Value::Record(b)) => a == b,
            (Value::Variant(a), Value::Variant(b)) => a == b,
            (Value::Ok(a), Value::Ok(b)) => a == b,
            (Value::Err(a), Value::Err(b)) => a == b,
            (Value::Some(a), Value::Some(b)) => a == b,
            (Value::None, Value::None) => true,
            (Value::Nothing, Value::Nothing) => true,
            (
                Value::FuncRef {
                    module_id: m1,
                    name: n1,
                },
                Value::FuncRef {
                    module_id: m2,
                    name: n2,
                },
            ) => m1 == m2 && n1 == n2,
            _ => false,
        }
    }
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Value::Int(n) => write!(f, "{n}"),
            Value::Float(x) => write!(f, "{x}"),
            Value::Bool(b) => write!(f, "{b}"),
            Value::Text(s) => write!(f, "{s}"),
            Value::List(xs) => {
                let parts: Vec<String> = xs.iter().map(Value::debug_repr).collect();
                write!(f, "[{}]", parts.join(", "))
            }
            Value::Map(m) => {
                let parts: Vec<String> = m
                    .iter()
                    .map(|(k, v)| format!("{:?}: {}", k, v.debug_repr()))
                    .collect();
                write!(f, "{{ {} }}", parts.join(", "))
            }
            Value::Record(m) => {
                let parts: Vec<String> = m
                    .iter()
                    .filter(|(k, _)| k.as_str() != VARIANT_TAG)
                    .map(|(k, v)| format!("{k}: {}", v.debug_repr()))
                    .collect();
                if let Some(Value::Variant(tag)) = m.get(VARIANT_TAG) {
                    write!(f, "{tag}({})", parts.join(", "))
                } else {
                    write!(f, "{{ {} }}", parts.join(", "))
                }
            }
            Value::Variant(v) => write!(f, "{v}"),
            Value::Ok(v) => write!(f, "ok({})", v.debug_repr()),
            Value::Err(v) => write!(f, "error({})", v.debug_repr()),
            Value::Some(v) => write!(f, "some({})", v.debug_repr()),
            Value::None => write!(f, "none"),
            Value::FuncRef { name, .. } => write!(f, "<function {name}>"),
            Value::Closure { .. } => write!(f, "<lambda>"),
            Value::Nothing => write!(f, "nothing"),
        }
    }
}

impl Value {
    pub fn debug_repr(&self) -> String {
        match self {
            Value::Text(s) => format!("{s:?}"),
            other => other.to_string(),
        }
    }

    pub(crate) fn as_text(&self) -> String {
        match self {
            Value::Text(s) => s.clone(),
            other => other.to_string(),
        }
    }

    pub(crate) fn as_int(&self) -> Result<i64, String> {
        match self {
            Value::Int(n) => Ok(*n),
            Value::Float(x) => Ok(*x as i64),
            other => Err(format!("expected Integer, got {}", other.debug_repr())),
        }
    }

    pub(crate) fn as_float(&self) -> Result<f64, String> {
        match self {
            Value::Float(x) => Ok(*x),
            Value::Int(n) => Ok(*n as f64),
            other => Err(format!("expected Float, got {}", other.debug_repr())),
        }
    }

    pub(crate) fn as_bool(&self) -> Result<bool, String> {
        match self {
            Value::Bool(b) => Ok(*b),
            other => Err(format!("expected Boolean, got {}", other.debug_repr())),
        }
    }
}

#[derive(Debug, Clone)]
pub enum UnitTestVerdict {
    Passed { elapsed_ms: f64 },
    Skipped,
    Failed { detail: String, elapsed_ms: f64 },
}

#[derive(Debug, Clone)]
pub struct UnitTestOutcome {
    pub module_name: String,
    pub test_name: String,
    pub tags: Vec<String>,
    pub span: Span,
    pub verdict: UnitTestVerdict,
    pub captured_output: Vec<String>,
}

impl UnitTestOutcome {
    pub fn to_diagnostic(&self) -> Option<Diagnostic> {
        match &self.verdict {
            UnitTestVerdict::Failed { detail, .. } => Some(Diagnostic::error(
                "E615",
                format!("Test '{}' failed: {}", self.test_name, detail),
                self.span,
            )),
            _ => None,
        }
    }
}

enum Signal {
    Continue,
    Return(Value),
    Break,
    SkipLoop,
    Fail(String),
}

struct RuntimeCtx<'a> {
    program: &'a CheckedProgram,
    capture_stdout: bool,
    stdout: Vec<String>,
    cap_stack: Vec<Vec<CheckedProvideBinding>>,
    depth: usize,
}

impl<'a> RuntimeCtx<'a> {
    fn new(program: &'a CheckedProgram, capture_stdout: bool) -> Self {
        Self {
            program,
            capture_stdout,
            stdout: Vec::new(),
            cap_stack: Vec::new(),
            depth: 0,
        }
    }

    fn emit_print(&mut self, msg: String) {
        if self.capture_stdout {
            self.stdout.push(msg);
        } else {
            println!("{msg}");
        }
    }

    fn exec_stmts(
        &mut self,
        stmts: &[CheckedStmt],
        env: &mut BTreeMap<String, Value>,
    ) -> Result<Signal, String> {
        if self.depth > MAX_CALL_DEPTH {
            return Err("maximum recursion depth exceeded".to_string());
        }
        for stmt in stmts {
            match &stmt.kind {
                CheckedStmtKind::Let { name, value, .. } => {
                    let v = match self.eval_expr(value, env)? {
                        ExprOut::Val(v) => v,
                        ExprOut::EarlyReturn(v) => return Ok(Signal::Return(v)),
                    };
                    env.insert(name.clone(), v);
                }
                CheckedStmtKind::LetMatch {
                    name, match_stmt, ..
                } => {
                    match self.exec_stmts(&[(**match_stmt).clone()], env)? {
                        Signal::Return(v) => {
                            env.insert(name.clone(), v);
                        }
                        Signal::Continue => {}
                        sig => return Ok(sig),
                    }
                }
                CheckedStmtKind::LetOrReturn {
                    name,
                    expr,
                    fallback,
                    is_option,
                    ..
                } => {
                    let v = match self.eval_expr(expr, env)? {
                        ExprOut::Val(v) => v,
                        ExprOut::EarlyReturn(v) => return Ok(Signal::Return(v)),
                    };
                    match (is_option, v) {
                        (true, Value::Some(inner)) | (false, Value::Ok(inner)) => {
                            env.insert(name.clone(), *inner);
                        }
                        _ => {
                            let fb = match self.eval_expr(fallback, env)? {
                                ExprOut::Val(v) => v,
                                ExprOut::EarlyReturn(v) => return Ok(Signal::Return(v)),
                            };
                            return Ok(Signal::Return(fb));
                        }
                    }
                }
                CheckedStmtKind::Set { name, value } => {
                    let v = match self.eval_expr(value, env)? {
                        ExprOut::Val(v) => v,
                        ExprOut::EarlyReturn(v) => return Ok(Signal::Return(v)),
                    };
                    env.insert(name.clone(), v);
                }
                CheckedStmtKind::Append { value, target, .. } => {
                    let v = match self.eval_expr(value, env)? {
                        ExprOut::Val(v) => v,
                        ExprOut::EarlyReturn(v) => return Ok(Signal::Return(v)),
                    };
                    match env.get_mut(target) {
                        Some(Value::List(xs)) => xs.push(v),
                        _ => return Err(format!("append target '{target}' is not a list")),
                    }
                }
                CheckedStmtKind::Put {
                    value,
                    key,
                    target,
                    is_list,
                    ..
                } => {
                    let v = match self.eval_expr(value, env)? {
                        ExprOut::Val(v) => v,
                        ExprOut::EarlyReturn(v) => return Ok(Signal::Return(v)),
                    };
                    let k = match self.eval_expr(key, env)? {
                        ExprOut::Val(v) => v,
                        ExprOut::EarlyReturn(v) => return Ok(Signal::Return(v)),
                    };
                    if *is_list {
                        let idx = usize::try_from(k.as_int()?)
                            .map_err(|_| "list index cannot be negative".to_string())?;
                        match env.get_mut(target) {
                            Some(Value::List(xs)) if idx < xs.len() => xs[idx] = v,
                            Some(Value::List(xs)) => {
                                return Err(format!(
                                    "list index {idx} out of bounds for length {}",
                                    xs.len()
                                ));
                            }
                            _ => return Err(format!("put target '{target}' is not a list")),
                        }
                    } else {
                        let k_str = k.as_text();
                        match env.get_mut(target) {
                            Some(Value::Map(m)) => {
                                m.insert(k_str, v);
                            }
                            _ => return Err(format!("put target '{target}' is not a map")),
                        }
                    }
                }
                CheckedStmtKind::Remove { key, target, .. } => {
                    let k = match self.eval_expr(key, env)? {
                        ExprOut::Val(v) => v,
                        ExprOut::EarlyReturn(v) => return Ok(Signal::Return(v)),
                    };
                    match env.get_mut(target) {
                        Some(Value::Map(m)) => {
                            m.remove(&k.as_text());
                        }
                        _ => return Err(format!("remove target '{target}' is not a map")),
                    }
                }
                CheckedStmtKind::If {
                    condition,
                    then_stmts,
                    else_stmts,
                } => {
                    let cond = match self.eval_expr(condition, env)? {
                        ExprOut::Val(v) => v.as_bool()?,
                        ExprOut::EarlyReturn(v) => return Ok(Signal::Return(v)),
                    };
                    let branch = if cond {
                        Some(then_stmts.as_slice())
                    } else {
                        else_stmts.as_deref()
                    };
                    if let Some(body) = branch {
                        match self.exec_stmts(body, env)? {
                            Signal::Continue => {}
                            sig => return Ok(sig),
                        }
                    }
                }
                CheckedStmtKind::ForEachList {
                    var, list, body, ..
                } => {
                    let lv = match self.eval_expr(list, env)? {
                        ExprOut::Val(v) => v,
                        ExprOut::EarlyReturn(v) => return Ok(Signal::Return(v)),
                    };
                    let Value::List(items) = lv else {
                        return Err("for-each expects a list".to_string());
                    };
                    for item in items {
                        env.insert(var.clone(), item);
                        match self.exec_stmts(body, env)? {
                            Signal::Continue | Signal::SkipLoop => {}
                            Signal::Break => break,
                            sig => return Ok(sig),
                        }
                    }
                }
                CheckedStmtKind::ForEachMap {
                    key_var,
                    val_var,
                    map,
                    body,
                    ..
                } => {
                    let mv = match self.eval_expr(map, env)? {
                        ExprOut::Val(v) => v,
                        ExprOut::EarlyReturn(v) => return Ok(Signal::Return(v)),
                    };
                    let Value::Map(entries) = mv else {
                        return Err("for-each map expects a map".to_string());
                    };
                    for (k, v) in entries {
                        env.insert(key_var.clone(), Value::Text(k));
                        env.insert(val_var.clone(), v);
                        match self.exec_stmts(body, env)? {
                            Signal::Continue | Signal::SkipLoop => {}
                            Signal::Break => break,
                            sig => return Ok(sig),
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
                    let s = match self.eval_expr(start, env)? {
                        ExprOut::Val(v) => v.as_int()?,
                        ExprOut::EarlyReturn(v) => return Ok(Signal::Return(v)),
                    };
                    let e = match self.eval_expr(end, env)? {
                        ExprOut::Val(v) => v.as_int()?,
                        ExprOut::EarlyReturn(v) => return Ok(Signal::Return(v)),
                    };
                    let hi = if *inclusive { e } else { e.saturating_sub(1) };
                    let mut cur = s;
                    let mut steps = 0usize;
                    while cur <= hi && steps < MAX_LOOP_STEPS {
                        env.insert(var.clone(), Value::Int(cur));
                        match self.exec_stmts(body, env)? {
                            Signal::Continue | Signal::SkipLoop => {}
                            Signal::Break => break,
                            sig => return Ok(sig),
                        }
                        if cur == i64::MAX {
                            break;
                        }
                        cur += 1;
                        steps += 1;
                    }
                }
                CheckedStmtKind::While {
                    condition, body, ..
                } => {
                    let mut steps = 0usize;
                    while steps < MAX_LOOP_STEPS {
                        let cond = match self.eval_expr(condition, env)? {
                            ExprOut::Val(v) => v.as_bool()?,
                            ExprOut::EarlyReturn(v) => return Ok(Signal::Return(v)),
                        };
                        if !cond {
                            break;
                        }
                        match self.exec_stmts(body, env)? {
                            Signal::Continue | Signal::SkipLoop => {}
                            Signal::Break => break,
                            sig => return Ok(sig),
                        }
                        steps += 1;
                    }
                }
                CheckedStmtKind::Match { subject, arms } => {
                    let sv = match self.eval_expr(subject, env)? {
                        ExprOut::Val(v) => v,
                        ExprOut::EarlyReturn(v) => return Ok(Signal::Return(v)),
                    };
                    for arm in arms {
                        let mut bindings = BTreeMap::new();
                        if match_pattern(&arm.pattern, &sv, &mut bindings) {
                            let saved = env.clone();
                            env.extend(bindings);
                            let guard_ok = match &arm.guard {
                                Some(g) => match self.eval_expr(g, env)? {
                                    ExprOut::Val(v) => v.as_bool()?,
                                    ExprOut::EarlyReturn(v) => return Ok(Signal::Return(v)),
                                },
                                None => true,
                            };
                            if guard_ok {
                                match self.exec_stmts(&arm.body, env)? {
                                    Signal::Continue => break,
                                    sig => return Ok(sig),
                                }
                            }
                            *env = saved;
                        }
                    }
                }
                CheckedStmtKind::Return(Some(e)) => {
                    let v = match self.eval_expr(e, env)? {
                        ExprOut::Val(v) => v,
                        ExprOut::EarlyReturn(v) => return Ok(Signal::Return(v)),
                    };
                    return Ok(Signal::Return(v));
                }
                CheckedStmtKind::Return(None) => return Ok(Signal::Return(Value::Nothing)),
                CheckedStmtKind::Throw(e) => {
                    let v = match self.eval_expr(e, env)? {
                        ExprOut::Val(v) => v,
                        ExprOut::EarlyReturn(v) => return Ok(Signal::Return(v)),
                    };
                    return Ok(Signal::Fail(v.as_text()));
                }
                CheckedStmtKind::Stop => return Ok(Signal::Break),
                CheckedStmtKind::Skip => return Ok(Signal::SkipLoop),
                CheckedStmtKind::Prove(e) | CheckedStmtKind::Always(e) => {
                    let v = match self.eval_expr(e, env)? {
                        ExprOut::Val(v) => v,
                        ExprOut::EarlyReturn(v) => return Ok(Signal::Return(v)),
                    };
                    if v != Value::Bool(true) {
                        return Ok(Signal::Fail(format!(
                            "assertion failed: expected true, got {}",
                            v.debug_repr()
                        )));
                    }
                }
                CheckedStmtKind::Provide { bindings, body, .. } => {
                    self.cap_stack.push(bindings.clone());
                    let res = self.exec_stmts(body, env);
                    self.cap_stack.pop();
                    match res? {
                        Signal::Continue => {}
                        sig => return Ok(sig),
                    }
                }
                CheckedStmtKind::Together(items) => {
                    for (name, expr) in items {
                        let v = match self.eval_expr(expr, env)? {
                            ExprOut::Val(v) => v,
                            ExprOut::EarlyReturn(v) => return Ok(Signal::Return(v)),
                        };
                        env.insert(name.clone(), v);
                    }
                }
                CheckedStmtKind::Race { name, branches, .. } => {
                    if branches.is_empty() {
                        env.insert(name.clone(), Value::Nothing);
                    } else if crate::std_pkgs::async_rt::is_deterministic() {
                        let t0 = crate::std_pkgs::async_rt::now_ms();
                        let mut best: Option<(i64, Value, BTreeMap<String, Value>)> = None;
                        for (_, expr) in branches {
                            crate::std_pkgs::async_rt::set_clock_ms(t0);
                            let mut branch_env = env.clone();
                            let v = match self.eval_expr(expr, &mut branch_env)? {
                                ExprOut::Val(v) => v,
                                ExprOut::EarlyReturn(v) => return Ok(Signal::Return(v)),
                            };
                            let delta = crate::std_pkgs::async_rt::now_ms().saturating_sub(t0);
                            if best.as_ref().is_none_or(|(bd, _, _)| delta < *bd) {
                                best = Some((delta, v, branch_env));
                            }
                        }
                        if let Some((best_delta, best_val, best_env)) = best {
                            crate::std_pkgs::async_rt::set_clock_ms(t0.saturating_add(best_delta));
                            *env = best_env;
                            env.insert(name.clone(), best_val);
                        }
                    } else {
                        let (_, first) = &branches[0];
                        let v = match self.eval_expr(first, env)? {
                            ExprOut::Val(v) => v,
                            ExprOut::EarlyReturn(v) => return Ok(Signal::Return(v)),
                        };
                        env.insert(name.clone(), v);
                    }
                }
                CheckedStmtKind::TargetBlock(blocks) => {
                    if let Some(stmts) = blocks
                        .get(&crate::ast::Target::Rust)
                        .or_else(|| blocks.values().next())
                    {
                        match self.exec_stmts(stmts, env)? {
                            Signal::Continue => {}
                            sig => return Ok(sig),
                        }
                    }
                }
                CheckedStmtKind::Expr(e)
                | CheckedStmtKind::Discard(e)
                | CheckedStmtKind::Consume(e) => {
                    if let ExprOut::EarlyReturn(v) = self.eval_expr(e, env)? {
                        return Ok(Signal::Return(v));
                    }
                }
                CheckedStmtKind::Yield(_)
                | CheckedStmtKind::YieldAll(_)
                | CheckedStmtKind::ForEachAwait { .. } => {}
            }
        }
        Ok(Signal::Continue)
    }

    fn eval_expr(
        &mut self,
        expr: &CheckedExpr,
        env: &mut BTreeMap<String, Value>,
    ) -> Result<ExprOut, String> {
        let v = match &expr.kind {
            CheckedExprKind::IntLit(n) => Value::Int(*n),
            CheckedExprKind::DecimalLit(x) => Value::Float(*x),
            CheckedExprKind::BoolLit(b) => Value::Bool(*b),
            CheckedExprKind::StringLit(s) => Value::Text(s.clone()),
            CheckedExprKind::NoneLit => Value::None,
            CheckedExprKind::LocalVar(name) => env
                .get(name)
                .cloned()
                .ok_or_else(|| format!("unbound variable '{name}'"))?,
            CheckedExprKind::FuncRef { module_id, name } => Value::FuncRef {
                module_id: *module_id,
                name: name.clone(),
            },
            CheckedExprKind::Lambda {
                params,
                captures,
                body,
                ..
            } => {
                let mut cap_map = BTreeMap::new();
                for (cname, _) in captures {
                    if let Some(cv) = env.get(cname) {
                        cap_map.insert(cname.clone(), cv.clone());
                    }
                }
                Value::Closure {
                    params: params.iter().map(|(n, _)| n.clone()).collect(),
                    captures: cap_map,
                    body: body.clone(),
                }
            }
            CheckedExprKind::InterpolatedString(parts) => {
                let mut out = String::new();
                for p in parts {
                    match p {
                        CheckedStringPart::Literal(s) => out.push_str(s),
                        CheckedStringPart::Expr(e) => match self.eval_expr(e, env)? {
                            ExprOut::Val(v) => out.push_str(&v.as_text()),
                            ret => return Ok(ret),
                        },
                    }
                }
                Value::Text(out)
            }
            CheckedExprKind::ListLit(items) => {
                let mut vals = Vec::with_capacity(items.len());
                for item in items {
                    match self.eval_expr(item, env)? {
                        ExprOut::Val(v) => vals.push(v),
                        ret => return Ok(ret),
                    }
                }
                Value::List(vals)
            }
            CheckedExprKind::MapLit(entries) => {
                let mut map = BTreeMap::new();
                for (k, v) in entries {
                    let kv = match self.eval_expr(k, env)? {
                        ExprOut::Val(v) => v,
                        ret => return Ok(ret),
                    };
                    let vv = match self.eval_expr(v, env)? {
                        ExprOut::Val(v) => v,
                        ret => return Ok(ret),
                    };
                    map.insert(kv.as_text(), vv);
                }
                Value::Map(map)
            }
            CheckedExprKind::ObjectLit(fields) | CheckedExprKind::RecordLit { fields, .. } => {
                let mut map = BTreeMap::new();
                for (k, e) in fields {
                    let vv = match self.eval_expr(e, env)? {
                        ExprOut::Val(v) => v,
                        ret => return Ok(ret),
                    };
                    map.insert(k.clone(), vv);
                }
                Value::Record(map)
            }
            CheckedExprKind::RecordUpdate { base, updates, .. } => {
                let bv = match self.eval_expr(base, env)? {
                    ExprOut::Val(v) => v,
                    ret => return Ok(ret),
                };
                let Value::Record(mut map) = bv else {
                    return Err("record update base is not a record".to_string());
                };
                for (k, e) in updates {
                    let vv = match self.eval_expr(e, env)? {
                        ExprOut::Val(v) => v,
                        ret => return Ok(ret),
                    };
                    map.insert(k.clone(), vv);
                }
                Value::Record(map)
            }
            CheckedExprKind::ChoiceUnit { variant_name, .. } => {
                Value::Variant(variant_name.clone())
            }
            CheckedExprKind::ChoiceConstruct {
                variant_name, args, ..
            } => {
                let mut map = BTreeMap::new();
                map.insert(VARIANT_TAG.to_string(), Value::Variant(variant_name.clone()));
                for (k, e) in args {
                    let vv = match self.eval_expr(e, env)? {
                        ExprOut::Val(v) => v,
                        ret => return Ok(ret),
                    };
                    map.insert(k.clone(), vv);
                }
                Value::Record(map)
            }
            CheckedExprKind::FieldAccess { target, field } => {
                let tv = match self.eval_expr(target, env)? {
                    ExprOut::Val(v) => v,
                    ret => return Ok(ret),
                };
                let Value::Record(map) = tv else {
                    return Err(format!("cannot access field '{field}' on non-record"));
                };
                map.get(field)
                    .cloned()
                    .ok_or_else(|| format!("missing field '{field}'"))?
            }
            CheckedExprKind::OptionalField {
                target,
                field,
                flatten,
            } => {
                let tv = match self.eval_expr(target, env)? {
                    ExprOut::Val(v) => v,
                    ret => return Ok(ret),
                };
                match tv {
                    Value::None => Value::None,
                    Value::Some(inner) => match *inner {
                        Value::Record(map) => {
                            let fv = map
                                .get(field)
                                .cloned()
                                .ok_or_else(|| format!("missing field '{field}'"))?;
                            if *flatten {
                                fv
                            } else {
                                Value::Some(Box::new(fv))
                            }
                        }
                        _ => Value::None,
                    },
                    _ => Value::None,
                }
            }
            CheckedExprKind::Unary { op, expr: inner } => {
                let iv = match self.eval_expr(inner, env)? {
                    ExprOut::Val(v) => v,
                    ret => return Ok(ret),
                };
                match (op, iv) {
                    (UnaryOp::Neg, Value::Int(n)) => Value::Int(n.wrapping_neg()),
                    (UnaryOp::Neg, Value::Float(x)) => Value::Float(-x),
                    (UnaryOp::Not, Value::Bool(b)) => Value::Bool(!b),
                    _ => return Err("invalid unary operand".to_string()),
                }
            }
            CheckedExprKind::Binary { op, left, right } => {
                if *op == BinaryOp::And {
                    let lv = match self.eval_expr(left, env)? {
                        ExprOut::Val(v) => v.as_bool()?,
                        ret => return Ok(ret),
                    };
                    if !lv {
                        return Ok(ExprOut::Val(Value::Bool(false)));
                    }
                    return self.eval_expr(right, env);
                }
                if *op == BinaryOp::Or {
                    let lv = match self.eval_expr(left, env)? {
                        ExprOut::Val(v) => v.as_bool()?,
                        ret => return Ok(ret),
                    };
                    if lv {
                        return Ok(ExprOut::Val(Value::Bool(true)));
                    }
                    return self.eval_expr(right, env);
                }
                let l = match self.eval_expr(left, env)? {
                    ExprOut::Val(v) => v,
                    ret => return Ok(ret),
                };
                let r = match self.eval_expr(right, env)? {
                    ExprOut::Val(v) => v,
                    ret => return Ok(ret),
                };
                eval_binary(*op, l, r)?
            }
            CheckedExprKind::Between {
                value,
                low,
                high,
                negated,
            } => {
                let v = match self.eval_expr(value, env)? {
                    ExprOut::Val(v) => v.as_float()?,
                    ret => return Ok(ret),
                };
                let lo = match self.eval_expr(low, env)? {
                    ExprOut::Val(v) => v.as_float()?,
                    ret => return Ok(ret),
                };
                let hi = match self.eval_expr(high, env)? {
                    ExprOut::Val(v) => v.as_float()?,
                    ret => return Ok(ret),
                };
                let inside = v >= lo && v <= hi;
                Value::Bool(if *negated { !inside } else { inside })
            }
            CheckedExprKind::Clamp { value, low, high } => {
                let v = match self.eval_expr(value, env)? {
                    ExprOut::Val(v) => v,
                    ret => return Ok(ret),
                };
                let lo = match self.eval_expr(low, env)? {
                    ExprOut::Val(v) => v,
                    ret => return Ok(ret),
                };
                let hi = match self.eval_expr(high, env)? {
                    ExprOut::Val(v) => v,
                    ret => return Ok(ret),
                };
                match (v, lo, hi) {
                    (Value::Int(v), Value::Int(lo), Value::Int(hi)) => Value::Int(v.clamp(lo, hi)),
                    (v, lo, hi) => Value::Float(v.as_float()?.clamp(lo.as_float()?, hi.as_float()?)),
                }
            }
            CheckedExprKind::Round(inner) => {
                let v = match self.eval_expr(inner, env)? {
                    ExprOut::Val(v) => v.as_float()?,
                    ret => return Ok(ret),
                };
                Value::Int(v.round() as i64)
            }
            CheckedExprKind::Percent {
                value,
                rate,
                subtract,
            } => {
                let v = match self.eval_expr(value, env)? {
                    ExprOut::Val(v) => v,
                    ret => return Ok(ret),
                };
                let r = match self.eval_expr(rate, env)? {
                    ExprOut::Val(v) => v,
                    ret => return Ok(ret),
                };
                match (v, r) {
                    (Value::Int(v), Value::Int(r)) => {
                        let factor = if *subtract {
                            100i128 - r as i128
                        } else {
                            100i128 + r as i128
                        };
                        Value::Int(((v as i128 * factor + 50).div_euclid(100)) as i64)
                    }
                    (v, r) => {
                        let factor = if *subtract {
                            1.0 - r.as_float()? / 100.0
                        } else {
                            1.0 + r.as_float()? / 100.0
                        };
                        Value::Float(v.as_float()? * factor)
                    }
                }
            }
            CheckedExprKind::StateCheck { expr: inner, check } => {
                let iv = match self.eval_expr(inner, env)? {
                    ExprOut::Val(v) => v,
                    ret => return Ok(ret),
                };
                Value::Bool(match check {
                    StateCheckKind::IsOk => matches!(iv, Value::Ok(_)),
                    StateCheckKind::IsError => matches!(iv, Value::Err(_)),
                    StateCheckKind::IsSome => matches!(iv, Value::Some(_)),
                    StateCheckKind::IsNone => matches!(iv, Value::None),
                })
            }
            CheckedExprKind::OrFail { expr: inner, .. } => {
                let iv = match self.eval_expr(inner, env)? {
                    ExprOut::Val(v) => v,
                    ret => return Ok(ret),
                };
                match iv {
                    Value::Ok(v) => *v,
                    Value::Err(e) => return Ok(ExprOut::EarlyReturn(Value::Err(e))),
                    other => other,
                }
            }
            CheckedExprKind::OrDefault {
                expr: inner,
                fallback,
                ..
            } => {
                let iv = match self.eval_expr(inner, env)? {
                    ExprOut::Val(v) => v,
                    ret => return Ok(ret),
                };
                match iv {
                    Value::Some(v) | Value::Ok(v) => *v,
                    Value::None | Value::Err(_) => match self.eval_expr(fallback, env)? {
                        ExprOut::Val(fb) => fb,
                        ret => return Ok(ret),
                    },
                    other => other,
                }
            }
            CheckedExprKind::LengthOf(inner) => {
                let iv = match self.eval_expr(inner, env)? {
                    ExprOut::Val(v) => v,
                    ret => return Ok(ret),
                };
                let len = match iv {
                    Value::Text(s) => s.chars().count(),
                    Value::List(xs) => xs.len(),
                    Value::Map(m) => m.len(),
                    _ => return Err("size expects Text, List, or Map".to_string()),
                };
                Value::Int(len as i64)
            }
            CheckedExprKind::LastOf(inner) => {
                let iv = match self.eval_expr(inner, env)? {
                    ExprOut::Val(v) => v,
                    ret => return Ok(ret),
                };
                match iv {
                    Value::List(xs) => xs
                        .last()
                        .cloned()
                        .map_or(Value::None, |v| Value::Some(Box::new(v))),
                    _ => return Err("last expects a list".to_string()),
                }
            }
            CheckedExprKind::ItemAt { index, list } => {
                let lv = match self.eval_expr(list, env)? {
                    ExprOut::Val(v) => v,
                    ret => return Ok(ret),
                };
                let iv = match self.eval_expr(index, env)? {
                    ExprOut::Val(v) => v.as_int()?,
                    ret => return Ok(ret),
                };
                match lv {
                    Value::List(xs) => usize::try_from(iv)
                        .ok()
                        .and_then(|i| xs.get(i))
                        .map_or(Value::None, |v| Value::Some(Box::new(v.clone()))),
                    _ => return Err("item indexing expects a list".to_string()),
                }
            }
            CheckedExprKind::ValueAt { key, map } => {
                let mv = match self.eval_expr(map, env)? {
                    ExprOut::Val(v) => v,
                    ret => return Ok(ret),
                };
                let kv = match self.eval_expr(key, env)? {
                    ExprOut::Val(v) => v.as_text(),
                    ret => return Ok(ret),
                };
                match mv {
                    Value::Map(m) => m
                        .get(&kv)
                        .cloned()
                        .map_or(Value::None, |v| Value::Some(Box::new(v))),
                    _ => return Err("map lookup expects a map".to_string()),
                }
            }
            CheckedExprKind::Distinct(inner) => {
                let lv = match self.eval_expr(inner, env)? {
                    ExprOut::Val(v) => v,
                    ret => return Ok(ret),
                };
                let Value::List(xs) = lv else {
                    return Err("distinct expects a list".to_string());
                };
                let mut out = Vec::new();
                for x in xs {
                    if !out.contains(&x) {
                        out.push(x);
                    }
                }
                Value::List(out)
            }
            CheckedExprKind::FilterList {
                item_var,
                list,
                predicate,
                ..
            } => {
                let lv = match self.eval_expr(list, env)? {
                    ExprOut::Val(v) => v,
                    ret => return Ok(ret),
                };
                let Value::List(xs) = lv else {
                    return Err("filter expects a list".to_string());
                };
                let mut out = Vec::new();
                for item in xs {
                    let prev = env.insert(item_var.clone(), item.clone());
                    let keep = match self.eval_expr(predicate, env)? {
                        ExprOut::Val(v) => v.as_bool()?,
                        ret => {
                            restore_binding(env, item_var, prev);
                            return Ok(ret);
                        }
                    };
                    restore_binding(env, item_var, prev);
                    if keep {
                        out.push(item);
                    }
                }
                Value::List(out)
            }
            CheckedExprKind::MapList {
                item_var,
                list,
                transform,
                ..
            } => {
                let lv = match self.eval_expr(list, env)? {
                    ExprOut::Val(v) => v,
                    ret => return Ok(ret),
                };
                let Value::List(xs) = lv else {
                    return Err("map expects a list".to_string());
                };
                let mut out = Vec::with_capacity(xs.len());
                for item in xs {
                    let prev = env.insert(item_var.clone(), item);
                    let mapped = match self.eval_expr(transform, env)? {
                        ExprOut::Val(v) => v,
                        ret => {
                            restore_binding(env, item_var, prev);
                            return Ok(ret);
                        }
                    };
                    restore_binding(env, item_var, prev);
                    out.push(mapped);
                }
                Value::List(out)
            }
            CheckedExprKind::Rows {
                list,
                filters,
                order,
                take,
            } => {
                let lv = match self.eval_expr(list, env)? {
                    ExprOut::Val(v) => v,
                    ret => return Ok(ret),
                };
                let Value::List(xs) = lv else {
                    return Err("rows query expects a list".to_string());
                };
                let mut rows = Vec::new();
                for item in xs {
                    let prev = env.insert(QUERY_ROW.to_string(), item.clone());
                    let mut ok = true;
                    for flt in filters {
                        let keep = match self.eval_expr(flt, env)? {
                            ExprOut::Val(v) => v.as_bool()?,
                            ret => {
                                restore_binding(env, QUERY_ROW, prev);
                                return Ok(ret);
                            }
                        };
                        if !keep {
                            ok = false;
                            break;
                        }
                    }
                    restore_binding(env, QUERY_ROW, prev);
                    if ok {
                        rows.push(item);
                    }
                }
                if let Some((field, desc)) = order {
                    rows.sort_by(|a, b| {
                        let ka = extract_field(a, field);
                        let kb = extract_field(b, field);
                        let ord = cmp_values(&ka, &kb);
                        if *desc { ord.reverse() } else { ord }
                    });
                }
                if let Some(t_expr) = take {
                    let limit = match self.eval_expr(t_expr, env)? {
                        ExprOut::Val(v) => v.as_int()?.max(0) as usize,
                        ret => return Ok(ret),
                    };
                    rows.truncate(limit);
                }
                Value::List(rows)
            }
            CheckedExprKind::SumOf { list, is_float, .. } => {
                let lv = match self.eval_expr(list, env)? {
                    ExprOut::Val(v) => v,
                    ret => return Ok(ret),
                };
                let Value::List(xs) = lv else {
                    return Err("sum expects a list".to_string());
                };
                if *is_float {
                    let mut acc = 0.0f64;
                    for x in xs {
                        acc += x.as_float()?;
                    }
                    Value::Float(acc)
                } else {
                    let mut acc = 0i64;
                    for x in xs {
                        acc = acc.saturating_add(x.as_int()?);
                    }
                    Value::Int(acc)
                }
            }
            CheckedExprKind::JoinText { list, sep } => {
                let lv = match self.eval_expr(list, env)? {
                    ExprOut::Val(v) => v,
                    ret => return Ok(ret),
                };
                let sv = match self.eval_expr(sep, env)? {
                    ExprOut::Val(v) => v.as_text(),
                    ret => return Ok(ret),
                };
                let Value::List(xs) = lv else {
                    return Err("join expects a list".to_string());
                };
                let parts: Vec<String> = xs.iter().map(Value::as_text).collect();
                Value::Text(parts.join(&sv))
            }
            CheckedExprKind::IfExpr {
                condition,
                then_expr,
                else_expr,
            } => {
                let c = match self.eval_expr(condition, env)? {
                    ExprOut::Val(v) => v.as_bool()?,
                    ret => return Ok(ret),
                };
                if c {
                    return self.eval_expr(then_expr, env);
                }
                return self.eval_expr(else_expr, env);
            }
            CheckedExprKind::IfNarrow {
                subject,
                binding,
                is_result,
                guard,
                then_expr,
                else_expr,
            } => {
                let sv = match self.eval_expr(subject, env)? {
                    ExprOut::Val(v) => v,
                    ret => return Ok(ret),
                };
                let extracted = match (is_result, sv) {
                    (false, Value::Some(inner)) | (true, Value::Ok(inner)) => Some(*inner),
                    _ => None,
                };
                if let Some(val) = extracted {
                    let prev = env.insert(binding.clone(), val);
                    let guard_ok = match guard {
                        Some(g) => match self.eval_expr(g, env)? {
                            ExprOut::Val(v) => v.as_bool()?,
                            ret => {
                                restore_binding(env, binding, prev);
                                return Ok(ret);
                            }
                        },
                        None => true,
                    };
                    if guard_ok {
                        let out = self.eval_expr(then_expr, env);
                        restore_binding(env, binding, prev);
                        return out;
                    }
                    restore_binding(env, binding, prev);
                }
                return self.eval_expr(else_expr, env);
            }
            CheckedExprKind::Combinator {
                receiver,
                kind,
                arg,
            } => {
                let rv = match self.eval_expr(receiver, env)? {
                    ExprOut::Val(v) => v,
                    ret => return Ok(ret),
                };
                let av = match self.eval_expr(arg, env)? {
                    ExprOut::Val(v) => v,
                    ret => return Ok(ret),
                };
                match kind {
                    CombinatorKind::ResultMap => match rv {
                        Value::Ok(v) => Value::Ok(Box::new(self.call_value(av, vec![*v])?)),
                        Value::Err(e) => Value::Err(e),
                        other => other,
                    },
                    CombinatorKind::ResultAndThen => match rv {
                        Value::Ok(v) => self.call_value(av, vec![*v])?,
                        Value::Err(e) => Value::Err(e),
                        other => other,
                    },
                    CombinatorKind::ResultMapError => match rv {
                        Value::Err(e) => Value::Err(Box::new(self.call_value(av, vec![*e])?)),
                        Value::Ok(v) => Value::Ok(v),
                        other => other,
                    },
                    CombinatorKind::ResultOrElse => match rv {
                        Value::Err(e) => self.call_value(av, vec![*e])?,
                        Value::Ok(v) => Value::Ok(v),
                        other => other,
                    },
                    CombinatorKind::ResultUnwrapOr => match rv {
                        Value::Ok(v) => *v,
                        Value::Err(_) => av,
                        other => other,
                    },
                    CombinatorKind::OptionMap => match rv {
                        Value::Some(v) => Value::Some(Box::new(self.call_value(av, vec![*v])?)),
                        Value::None => Value::None,
                        other => other,
                    },
                    CombinatorKind::OptionAndThen => match rv {
                        Value::Some(v) => self.call_value(av, vec![*v])?,
                        Value::None => Value::None,
                        other => other,
                    },
                    CombinatorKind::OptionUnwrapOr => match rv {
                        Value::Some(v) => *v,
                        Value::None => av,
                        other => other,
                    },
                    CombinatorKind::OptionOkOr => match rv {
                        Value::Some(v) => Value::Ok(v),
                        Value::None => Value::Err(Box::new(av)),
                        other => other,
                    },
                }
            }
            CheckedExprKind::CapabilityCall {
                capability,
                method,
                args,
                ..
            } => {
                let mut arg_vals = Vec::with_capacity(args.len());
                for a in args {
                    match self.eval_expr(a, env)? {
                        ExprOut::Val(v) => arg_vals.push(v),
                        ret => return Ok(ret),
                    }
                }
                let handler = self.lookup_capability_handler(capability, method).ok_or_else(|| {
                    format!("no handler provided for capability '{capability}.{method}'")
                })?;
                let mut h_env = BTreeMap::new();
                for ((pname, _), aval) in handler.params.iter().zip(arg_vals) {
                    h_env.insert(pname.clone(), aval);
                }
                self.depth += 1;
                let sig = self.exec_stmts(&handler.body, &mut h_env);
                self.depth -= 1;
                match sig? {
                    Signal::Return(v) => v,
                    Signal::Continue => Value::Nothing,
                    Signal::Fail(msg) => return Err(msg),
                    Signal::Break | Signal::SkipLoop => Value::Nothing,
                }
            }
            CheckedExprKind::Handle { bindings, body, .. } => {
                self.cap_stack.push(bindings.clone());
                let sig = self.exec_stmts(body, env);
                self.cap_stack.pop();
                match sig? {
                    Signal::Return(v) => v,
                    Signal::Continue => Value::Nothing,
                    Signal::Fail(msg) => return Err(msg),
                    Signal::Break | Signal::SkipLoop => Value::Nothing,
                }
            }
            CheckedExprKind::Resume(inner) => match self.eval_expr(inner, env)? {
                ExprOut::Val(v) => v,
                ret => return Ok(ret),
            },
            CheckedExprKind::Await(inner) | CheckedExprKind::TargetCast { expr: inner, .. } => {
                return self.eval_expr(inner, env);
            }
            CheckedExprKind::Call { callee, args } => {
                let mut arg_vals = Vec::with_capacity(args.len());
                for a in args {
                    match self.eval_expr(a, env)? {
                        ExprOut::Val(v) => arg_vals.push(v),
                        ret => return Ok(ret),
                    }
                }
                match callee {
                    CallTarget::Builtin(b) => self.eval_builtin(*b, arg_vals)?,
                    CallTarget::ModuleFunc { module_id, name } => {
                        self.call_module_fn(*module_id, name, arg_vals)?
                    }
                    CallTarget::Indirect(callee_expr) => {
                        let cv = match self.eval_expr(callee_expr, env)? {
                            ExprOut::Val(v) => v,
                            ret => return Ok(ret),
                        };
                        self.call_value(cv, arg_vals)?
                    }
                    CallTarget::External { name, .. } => {
                        return Err(format!(
                            "external host function '{name}' requires transpiling to its host target (--target ts|go|rust)"
                        ));
                    }
                    CallTarget::CExtern {
                        library, symbol, ..
                    } => {
                        return Err(format!(
                            "C FFI call '{library}::{symbol}' requires native compilation via 'clarity compile'"
                        ));
                    }
                }
            }
            CheckedExprKind::Retry { call, .. } => return self.eval_expr(call, env),
            CheckedExprKind::Batch {
                item, list, call, ..
            } => {
                let lv = match self.eval_expr(list, env)? {
                    ExprOut::Val(v) => v,
                    ret => return Ok(ret),
                };
                let Value::List(xs) = lv else {
                    return Err("batch expects a list".to_string());
                };
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    let prev = env.insert(item.clone(), x);
                    let res = match self.eval_expr(call, env)? {
                        ExprOut::Val(v) => v,
                        ret => {
                            restore_binding(env, item, prev);
                            return Ok(ret);
                        }
                    };
                    restore_binding(env, item, prev);
                    out.push(res);
                }
                Value::List(out)
            }
            other => {
                return Err(format!(
                    "expression kind not supported in Clarity runtime: {:?}",
                    std::mem::discriminant(other)
                ));
            }
        };
        Ok(ExprOut::Val(v))
    }

    fn lookup_capability_handler(
        &self,
        capability: &str,
        method: &str,
    ) -> Option<CheckedCapabilityHandlerMethod> {
        for frame in self.cap_stack.iter().rev() {
            for binding in frame {
                if binding.capability == capability
                    && let Some(h) = binding.handlers.iter().find(|h| h.name == method)
                {
                    return Some(h.clone());
                }
            }
        }
        None
    }

    fn call_value(&mut self, callee: Value, args: Vec<Value>) -> Result<Value, String> {
        match callee {
            Value::FuncRef { module_id, name } => self.call_module_fn(module_id, &name, args),
            Value::Closure {
                params,
                captures,
                body,
            } => {
                let mut c_env = captures;
                for (p, a) in params.iter().zip(args) {
                    c_env.insert(p.clone(), a);
                }
                self.depth += 1;
                let out = match body {
                    CheckedLambdaBody::Expr(e) => match self.eval_expr(&e, &mut c_env) {
                        Ok(ExprOut::Val(v) | ExprOut::EarlyReturn(v)) => Ok(v),
                        Err(e) => Err(e),
                    },
                    CheckedLambdaBody::Block(stmts) => match self.exec_stmts(&stmts, &mut c_env) {
                        Ok(Signal::Return(v)) => Ok(v),
                        Ok(Signal::Continue) => Ok(Value::Nothing),
                        Ok(Signal::Fail(msg)) => Err(msg),
                        Ok(Signal::Break | Signal::SkipLoop) => Ok(Value::Nothing),
                        Err(e) => Err(e),
                    },
                };
                self.depth -= 1;
                out
            }
            other => Err(format!("value {} is not callable", other.debug_repr())),
        }
    }

    fn call_module_fn(
        &mut self,
        module_id: usize,
        name: &str,
        args: Vec<Value>,
    ) -> Result<Value, String> {
        let module = self
            .program
            .modules
            .get(module_id)
            .ok_or_else(|| format!("module id {module_id} not found"))?;
        if let Some(canonical) = &module.node_builtin {
            return self.eval_virtual_builtin(canonical, name, args);
        }
        let func = module
            .functions
            .iter()
            .find(|f| f.name == name)
            .ok_or_else(|| format!("function '{name}' not found in module '{}'", module.name))?;
        let stmts = match &func.body {
            CheckedFunctionBody::Portable(s) => s,
            CheckedFunctionBody::TargetSpecific(map) => map
                .get(&crate::ast::Target::Rust)
                .or_else(|| map.values().next())
                .ok_or_else(|| format!("function '{name}' has no executable body"))?,
        };
        let mut f_env = BTreeMap::new();
        for ((pname, _), aval) in func.params.iter().zip(args) {
            f_env.insert(pname.clone(), aval);
        }
        self.depth += 1;
        let res = self.exec_stmts(stmts, &mut f_env);
        self.depth -= 1;
        match res? {
            Signal::Return(v) => Ok(v),
            Signal::Continue => Ok(Value::Nothing),
            Signal::Fail(msg) => Err(msg),
            Signal::Break | Signal::SkipLoop => Ok(Value::Nothing),
        }
    }

    fn eval_builtin(&mut self, b: BuiltinFunc, mut args: Vec<Value>) -> Result<Value, String> {
        match b {
            BuiltinFunc::Print => {
                let s = args
                    .into_iter()
                    .next()
                    .map(|v| v.as_text())
                    .unwrap_or_default();
                self.emit_print(s);
                Ok(Value::Nothing)
            }
            BuiltinFunc::ReadFile => {
                let path = args.first().map(Value::as_text).unwrap_or_default();
                match fs::read_to_string(&path) {
                    Ok(s) => Ok(Value::Ok(Box::new(Value::Text(s)))),
                    Err(e) => Ok(Value::Err(Box::new(Value::Text(e.to_string())))),
                }
            }
            BuiltinFunc::WriteFile => {
                let path = args.first().map(Value::as_text).unwrap_or_default();
                let data = args.get(1).map(Value::as_text).unwrap_or_default();
                match fs::write(&path, data) {
                    Ok(()) => Ok(Value::Ok(Box::new(Value::Nothing))),
                    Err(e) => Ok(Value::Err(Box::new(Value::Text(e.to_string())))),
                }
            }
            BuiltinFunc::ClockMs => {
                let ms = SystemTime::now()
                    .duration_since(UNIX_EPOCH)
                    .map(|d| d.as_millis() as i64)
                    .unwrap_or(0);
                Ok(Value::Int(ms))
            }
            BuiltinFunc::ServeHttpOnce => Ok(Value::Err(Box::new(Value::Text(
                "serveHttpOnce is only available in native binaries".to_string(),
            )))),
            BuiltinFunc::CReadI64
            | BuiltinFunc::CWriteI64
            | BuiltinFunc::CReadF64
            | BuiltinFunc::CWriteF64
            | BuiltinFunc::CReadU8
            | BuiltinFunc::CWriteU8
            | BuiltinFunc::CReadCStr => Err(
                "C memory intrinsics (c_read_*/c_write_*) require 'clarity compile' native or Wasm output"
                    .to_string(),
            ),
            BuiltinFunc::ToText => Ok(Value::Text(
                args.first().map(Value::as_text).unwrap_or_default(),
            )),
            BuiltinFunc::JsonEscape => {
                let s = args.first().map(Value::as_text).unwrap_or_default();
                Ok(Value::Text(crate::std_pkgs::json::escape_json_str(&s)))
            }
            BuiltinFunc::SqlEscape => {
                let s = args.first().map(Value::as_text).unwrap_or_default();
                Ok(Value::Text(format!("'{}'", s.replace('\'', "''"))))
            }
            BuiltinFunc::ParseWhole => {
                let s = args.first().map(Value::as_text).unwrap_or_default();
                match s.trim().parse::<i64>() {
                    Ok(n) => Ok(Value::Ok(Box::new(Value::Int(n)))),
                    Err(e) => Ok(Value::Err(Box::new(Value::Text(e.to_string())))),
                }
            }
            BuiltinFunc::ParseDecimal => {
                let s = args.first().map(Value::as_text).unwrap_or_default();
                match s.trim().parse::<f64>() {
                    Ok(x) => Ok(Value::Ok(Box::new(Value::Float(x)))),
                    Err(e) => Ok(Value::Err(Box::new(Value::Text(e.to_string())))),
                }
            }
            BuiltinFunc::SafeDivide => {
                let a = args.first().map(Value::as_float).transpose()?.unwrap_or(0.0);
                let b = args.get(1).map(Value::as_float).transpose()?.unwrap_or(0.0);
                if b == 0.0 {
                    Ok(Value::Err(Box::new(Value::Text(
                        "division by zero".to_string(),
                    ))))
                } else {
                    Ok(Value::Ok(Box::new(Value::Float(a / b))))
                }
            }
            BuiltinFunc::Contains => match args.as_slice() {
                [Value::Text(s), Value::Text(part)] => Ok(Value::Bool(s.contains(part.as_str()))),
                [Value::List(xs), item] => Ok(Value::Bool(xs.contains(item))),
                [Value::Map(m), key] => Ok(Value::Bool(m.contains_key(&key.as_text()))),
                _ => Err("contains expects Text, List, or Map".to_string()),
            },
            BuiltinFunc::KeysOf => match args.first() {
                Some(Value::Map(m)) => Ok(Value::List(
                    m.keys().cloned().map(Value::Text).collect(),
                )),
                _ => Err("keysOf expects a Map".to_string()),
            },
            BuiltinFunc::Combine => {
                let mut out = Vec::new();
                for a in args {
                    if let Value::List(xs) = a {
                        out.extend(xs);
                    }
                }
                Ok(Value::List(out))
            }
            BuiltinFunc::Ok => Ok(Value::Ok(Box::new(
                args.drain(..).next().unwrap_or(Value::Nothing),
            ))),
            BuiltinFunc::Error => Ok(Value::Err(Box::new(
                args.drain(..).next().unwrap_or(Value::Nothing),
            ))),
            BuiltinFunc::Some => Ok(Value::Some(Box::new(
                args.drain(..).next().unwrap_or(Value::Nothing),
            ))),
        }
    }

    fn eval_virtual_builtin(
        &mut self,
        canonical: &str,
        name: &str,
        args: Vec<Value>,
    ) -> Result<Value, String> {
        match canonical {
            "clarity:test" => eval_clarity_test(name, args),
            "clarity:tui" => self.eval_clarity_tui(name, args),
            "clarity:gui" => self.eval_clarity_gui(name, args),
            c if crate::stdlib_batteries::canonical_battery_stdlib(c).is_some() => {
                crate::stdlib_batteries::eval_clarity_battery(c, name, args)
            }
            "node:path" => eval_node_path(name, args),
            "node:fs" => eval_node_fs(name, args),
            "node:os" => eval_node_os(name),
            "node:assert" => eval_clarity_test(name, args),
            _ => Err(format!(
                "virtual builtin '{canonical}.{name}' is only supported via target codegen (--target ts|go|rust)"
            )),
        }
    }

    fn eval_clarity_tui(&mut self, name: &str, args: Vec<Value>) -> Result<Value, String> {
        match name {
            "text" => Ok(tui_node_to_val(&TuiNode::text(
                args.first().map(Value::as_text).unwrap_or_default(),
            ))),
            "styledText" => Ok(tui_node_to_val(&TuiNode::styled_text(
                args.first().map(Value::as_text).unwrap_or_default(),
                args.get(1).map(Value::as_text).unwrap_or_default(),
                args.get(2).and_then(|v| v.as_bool().ok()).unwrap_or(false),
            ))),
            "heading" => Ok(tui_node_to_val(&TuiNode::heading(
                args.first().map(Value::as_text).unwrap_or_default(),
            ))),
            "badge" => Ok(tui_node_to_val(&TuiNode::badge(
                args.first().map(Value::as_text).unwrap_or_default(),
                args.get(1).map(Value::as_text).unwrap_or_default(),
            ))),
            "divider" => Ok(tui_node_to_val(&TuiNode::divider())),
            "spacer" => Ok(tui_node_to_val(&TuiNode::spacer(
                args.first().and_then(|v| v.as_int().ok()).unwrap_or(1),
            ))),
            "progress" => Ok(tui_node_to_val(&TuiNode::progress(
                args.first().map(Value::as_text).unwrap_or_default(),
                args.get(1).and_then(|v| v.as_int().ok()).unwrap_or(0),
                args.get(2).and_then(|v| v.as_int().ok()).unwrap_or(100),
            ))),
            "list" => Ok(tui_node_to_val(&TuiNode::list(
                val_to_string_list(args.first()),
                args.get(1).and_then(|v| v.as_int().ok()).unwrap_or(0),
            ))),
            "tabs" => Ok(tui_node_to_val(&TuiNode::tabs(
                val_to_string_list(args.first()),
                args.get(1).and_then(|v| v.as_int().ok()).unwrap_or(0),
            ))),
            "table" => Ok(tui_node_to_val(&TuiNode::table(
                val_to_string_list(args.first()),
                val_to_string_table(args.get(1)),
            ))),
            "inputBox" => Ok(tui_node_to_val(&TuiNode::input_box(
                args.first().map(Value::as_text).unwrap_or_default(),
                args.get(1).map(Value::as_text).unwrap_or_default(),
                args.get(2).map(Value::as_text).unwrap_or_default(),
                args.get(3).and_then(|v| v.as_bool().ok()).unwrap_or(false),
            ))),
            "panel" => {
                let title = args.first().map(Value::as_text).unwrap_or_default();
                let child = val_to_tui_node(args.get(1))?;
                Ok(tui_node_to_val(&TuiNode::panel(title, child)))
            }
            "column" => Ok(tui_node_to_val(&TuiNode::column(val_to_tui_nodes(
                args.first(),
            )?))),
            "row" => Ok(tui_node_to_val(&TuiNode::row(val_to_tui_nodes(
                args.first(),
            )?))),
            "keyHints" => Ok(tui_node_to_val(&TuiNode::key_hints(val_to_string_list(
                args.first(),
            )))),
            "renderText" => {
                let node = val_to_tui_node(args.first())?;
                let w = args.get(1).and_then(|v| v.as_int().ok()).unwrap_or(80);
                let h = args.get(2).and_then(|v| v.as_int().ok()).unwrap_or(24);
                Ok(Value::Text(tui_host::render_text(&node, w, h)))
            }
            "renderAnsi" => {
                let node = val_to_tui_node(args.first())?;
                let w = args.get(1).and_then(|v| v.as_int().ok()).unwrap_or(80);
                let h = args.get(2).and_then(|v| v.as_int().ok()).unwrap_or(24);
                Ok(Value::Text(tui_host::render_ansi(&node, w, h)))
            }
            "terminalSize" => Ok(tui_size_to_val(&tui_host::terminal_size())),
            "isInteractive" => Ok(Value::Bool(tui_host::is_interactive())),
            "clearScreen" => {
                if !self.capture_stdout {
                    tui_host::clear_screen();
                }
                Ok(Value::Nothing)
            }
            "draw" => {
                let node = val_to_tui_node(args.first())?;
                if self.capture_stdout {
                    self.stdout.push(tui_host::render_text(&node, 80, 24));
                } else {
                    tui_host::draw(&node);
                }
                Ok(Value::Nothing)
            }
            "readKey" => Ok(tui_key_to_val(&tui_host::read_key())),
            "keyEvent" => Ok(tui_key_to_val(&TuiKeyEvent {
                key: args.first().map(Value::as_text).unwrap_or_default(),
                ctrl: args.get(1).and_then(|v| v.as_bool().ok()).unwrap_or(false),
                alt: args.get(2).and_then(|v| v.as_bool().ok()).unwrap_or(false),
                width: 80,
                height: 24,
            })),
            "runApp" => {
                if args.len() < 3 {
                    return Err("clarity:tui.runApp expects (initial, view, update)".to_string());
                }
                let mut iter = args.into_iter();
                let initial = iter.next().unwrap();
                let view_fn = iter.next().unwrap();
                let update_fn = iter.next().unwrap();
                tui_host::run_app_ctx(
                    self,
                    initial,
                    |rt, st| {
                        let v = rt.call_value(view_fn.clone(), vec![st.clone()])?;
                        val_to_tui_node(Some(&v))
                    },
                    |rt, st, ev| {
                        let next = rt.call_value(update_fn.clone(), vec![st, tui_key_to_val(&ev)])?;
                        match next {
                            Value::Some(s) => Ok(Some(*s)),
                            Value::None => Ok(None),
                            other => Ok(Some(other)),
                        }
                    },
                )?;
                Ok(Value::Nothing)
            }
            "stepApp" => {
                if args.len() < 4 {
                    return Err(
                        "clarity:tui.stepApp expects (initial, events, view, update)".to_string(),
                    );
                }
                let mut iter = args.into_iter();
                let initial = iter.next().unwrap();
                let events = val_to_tui_events(iter.next().as_ref())?;
                let view_fn = iter.next().unwrap();
                let update_fn = iter.next().unwrap();
                let node = tui_host::step_app_ctx(
                    self,
                    initial,
                    events,
                    |rt, st| {
                        let v = rt.call_value(view_fn.clone(), vec![st.clone()])?;
                        val_to_tui_node(Some(&v))
                    },
                    |rt, st, ev| {
                        let next = rt.call_value(update_fn.clone(), vec![st, tui_key_to_val(&ev)])?;
                        match next {
                            Value::Some(s) => Ok(Some(*s)),
                            Value::None => Ok(None),
                            other => Ok(Some(other)),
                        }
                    },
                )?;
                Ok(tui_node_to_val(&node))
            }
            other => Err(format!("unknown clarity:tui function '{other}'")),
        }
    }

    fn eval_clarity_gui(&mut self, name: &str, args: Vec<Value>) -> Result<Value, String> {
        match name {
            "defaultOptions" => Ok(gui_options_to_val(&GuiOptions::default_native(
                args.first().map(Value::as_text).unwrap_or_default(),
            ))),
            "chromiumOptions" => Ok(gui_options_to_val(&GuiOptions::chromium(
                args.first().map(Value::as_text).unwrap_or_default(),
                args.get(1).and_then(|v| v.as_int().ok()).unwrap_or(960),
                args.get(2).and_then(|v| v.as_int().ok()).unwrap_or(640),
            ))),
            "electronOptions" => Ok(gui_options_to_val(&GuiOptions::electron(
                args.first().map(Value::as_text).unwrap_or_default(),
                args.get(1).and_then(|v| v.as_int().ok()).unwrap_or(960),
                args.get(2).and_then(|v| v.as_int().ok()).unwrap_or(640),
            ))),
            "webOptions" => Ok(gui_options_to_val(&GuiOptions::web(
                args.first().map(Value::as_text).unwrap_or_default(),
                args.get(1).and_then(|v| v.as_int().ok()).unwrap_or(0),
            ))),
            "headlessOptions" => Ok(gui_options_to_val(&GuiOptions::headless(
                args.first().map(Value::as_text).unwrap_or_default(),
            ))),
            "gpuOptions" => Ok(gui_options_to_val(&GuiOptions::gpu(
                args.first().map(Value::as_text).unwrap_or_default(),
                args.get(1).and_then(|v| v.as_int().ok()).unwrap_or(960),
                args.get(2).and_then(|v| v.as_int().ok()).unwrap_or(640),
            ))),
            "event" => Ok(gui_event_to_val(&GuiEvent {
                kind: args.first().map(Value::as_text).unwrap_or_default(),
                action_id: args.get(1).map(Value::as_text).unwrap_or_default(),
                value: args.get(2).map(Value::as_text).unwrap_or_default(),
            })),
            "window" => Ok(gui_node_to_val(&GuiNode {
                kind: "window".to_string(),
                label: args.first().map(Value::as_text).unwrap_or_default(),
                children: val_to_gui_nodes(args.get(1))?,
                ..Default::default()
            })),
            "column" => Ok(gui_node_to_val(&GuiNode {
                kind: "column".to_string(),
                children: val_to_gui_nodes(args.first())?,
                ..Default::default()
            })),
            "row" => Ok(gui_node_to_val(&GuiNode {
                kind: "row".to_string(),
                children: val_to_gui_nodes(args.first())?,
                ..Default::default()
            })),
            "card" => Ok(gui_node_to_val(&GuiNode {
                kind: "card".to_string(),
                label: args.first().map(Value::as_text).unwrap_or_default(),
                children: val_to_gui_nodes(args.get(1))?,
                ..Default::default()
            })),
            "heading" => Ok(gui_node_to_val(&GuiNode {
                kind: "heading".to_string(),
                text: args.first().map(Value::as_text).unwrap_or_default(),
                ..Default::default()
            })),
            "text" => Ok(gui_node_to_val(&GuiNode {
                kind: "text".to_string(),
                text: args.first().map(Value::as_text).unwrap_or_default(),
                ..Default::default()
            })),
            "badge" => Ok(gui_node_to_val(&GuiNode {
                kind: "badge".to_string(),
                label: args.first().map(Value::as_text).unwrap_or_default(),
                tone: args.get(1).map(Value::as_text).unwrap_or_default(),
                ..Default::default()
            })),
            "divider" => Ok(gui_node_to_val(&GuiNode {
                kind: "divider".to_string(),
                ..Default::default()
            })),
            "spacer" => Ok(gui_node_to_val(&GuiNode {
                kind: "spacer".to_string(),
                num_value: args.first().and_then(|v| v.as_int().ok()).unwrap_or(12),
                ..Default::default()
            })),
            "button" => Ok(gui_node_to_val(&GuiNode {
                kind: "button".to_string(),
                id: args.first().map(Value::as_text).unwrap_or_default(),
                label: args.get(1).map(Value::as_text).unwrap_or_default(),
                tone: args.get(2).map(Value::as_text).unwrap_or_default(),
                ..Default::default()
            })),
            "input" => Ok(gui_node_to_val(&GuiNode {
                kind: "input".to_string(),
                id: args.first().map(Value::as_text).unwrap_or_default(),
                label: args.get(1).map(Value::as_text).unwrap_or_default(),
                value: args.get(2).map(Value::as_text).unwrap_or_default(),
                placeholder: args.get(3).map(Value::as_text).unwrap_or_default(),
                ..Default::default()
            })),
            "checkbox" => Ok(gui_node_to_val(&GuiNode {
                kind: "checkbox".to_string(),
                id: args.first().map(Value::as_text).unwrap_or_default(),
                label: args.get(1).map(Value::as_text).unwrap_or_default(),
                checked: args.get(2).and_then(|v| v.as_bool().ok()).unwrap_or(false),
                ..Default::default()
            })),
            "select" => Ok(gui_node_to_val(&GuiNode {
                kind: "select".to_string(),
                id: args.first().map(Value::as_text).unwrap_or_default(),
                label: args.get(1).map(Value::as_text).unwrap_or_default(),
                items: val_to_string_list(args.get(2)),
                selected: args.get(3).and_then(|v| v.as_int().ok()).unwrap_or(0),
                ..Default::default()
            })),
            "slider" => Ok(gui_node_to_val(&GuiNode {
                kind: "slider".to_string(),
                id: args.first().map(Value::as_text).unwrap_or_default(),
                label: args.get(1).map(Value::as_text).unwrap_or_default(),
                num_value: args.get(2).and_then(|v| v.as_int().ok()).unwrap_or(0),
                min: args.get(3).and_then(|v| v.as_int().ok()).unwrap_or(0),
                max: args.get(4).and_then(|v| v.as_int().ok()).unwrap_or(100),
                ..Default::default()
            })),
            "progress" => Ok(gui_node_to_val(&GuiNode {
                kind: "progress".to_string(),
                label: args.first().map(Value::as_text).unwrap_or_default(),
                num_value: args.get(1).and_then(|v| v.as_int().ok()).unwrap_or(0),
                max: args.get(2).and_then(|v| v.as_int().ok()).unwrap_or(100),
                ..Default::default()
            })),
            "table" => Ok(gui_node_to_val(&GuiNode {
                kind: "table".to_string(),
                headers: val_to_string_list(args.first()),
                rows: val_to_string_table(args.get(1)),
                ..Default::default()
            })),
            "tabs" => Ok(gui_node_to_val(&GuiNode {
                kind: "tabs".to_string(),
                id: args.first().map(Value::as_text).unwrap_or_default(),
                items: val_to_string_list(args.get(1)),
                selected: args.get(2).and_then(|v| v.as_int().ok()).unwrap_or(0),
                ..Default::default()
            })),
            "modal" => Ok(gui_node_to_val(&GuiNode {
                kind: "modal".to_string(),
                id: args.first().map(Value::as_text).unwrap_or_default(),
                label: args.get(1).map(Value::as_text).unwrap_or_default(),
                open: args.get(2).and_then(|v| v.as_bool().ok()).unwrap_or(false),
                children: val_to_gui_nodes(args.get(3))?,
                ..Default::default()
            })),
            "barChart" => {
                let vals = match args.get(2) {
                    Some(Value::List(xs)) => xs.iter().map(Value::as_text).collect(),
                    _ => Vec::new(),
                };
                Ok(gui_node_to_val(&GuiNode {
                    kind: "barChart".to_string(),
                    label: args.first().map(Value::as_text).unwrap_or_default(),
                    items: val_to_string_list(args.get(1)),
                    rows: vec![vals],
                    ..Default::default()
                }))
            }
            "canvas" => Ok(gui_node_to_val(&GuiNode {
                kind: "canvas".to_string(),
                id: args.first().map(Value::as_text).unwrap_or_default(),
                num_value: args.get(1).and_then(|v| v.as_int().ok()).unwrap_or(320),
                max: args.get(2).and_then(|v| v.as_int().ok()).unwrap_or(180),
                items: val_to_string_list(args.get(3)),
                ..Default::default()
            })),
            "springStep" => Ok(Value::Float(gui_host::spring_step(
                args.first().and_then(|v| v.as_float().ok()).unwrap_or(0.0),
                args.get(1).and_then(|v| v.as_float().ok()).unwrap_or(0.0),
                args.get(2).and_then(|v| v.as_float().ok()).unwrap_or(0.0),
                args.get(3).and_then(|v| v.as_float().ok()).unwrap_or(180.0),
                args.get(4).and_then(|v| v.as_float().ok()).unwrap_or(18.0),
                args.get(5).and_then(|v| v.as_float().ok()).unwrap_or(0.016),
            ))),
            "easing" => Ok(Value::Float(gui_host::easing(
                &args.first().map(Value::as_text).unwrap_or_default(),
                args.get(1).and_then(|v| v.as_float().ok()).unwrap_or(0.0),
            ))),
            "renderPng" => {
                let node = val_to_gui_node(args.first())?;
                let w = args.get(1).and_then(|v| v.as_int().ok()).unwrap_or(480);
                let h = args.get(2).and_then(|v| v.as_int().ok()).unwrap_or(320);
                Ok(Value::Text(gui_host::render_png(&node, w, h)))
            }
            "detectBackends" => Ok(gui_backend_info_to_val(&gui_host::detect_backends())),
            "renderTree" => {
                let node = val_to_gui_node(args.first())?;
                Ok(Value::Text(gui_host::render_tree(&node)))
            }
            "renderHtml" => {
                let node = val_to_gui_node(args.first())?;
                let title = args.get(1).map(Value::as_text).unwrap_or_default();
                let theme = args
                    .get(2)
                    .map(Value::as_text)
                    .unwrap_or_else(|| "system".to_string());
                Ok(Value::Text(gui_host::render_html(&node, &title, &theme)))
            }
            "stepApp" => {
                if args.len() < 4 {
                    return Err(
                        "clarity:gui.stepApp expects (initial, events, view, update)".to_string(),
                    );
                }
                let mut iter = args.into_iter();
                let initial = iter.next().unwrap();
                let events = val_to_gui_events(iter.next().as_ref())?;
                let view_fn = iter.next().unwrap();
                let update_fn = iter.next().unwrap();
                let node = gui_host::step_app_ctx(
                    self,
                    initial,
                    events,
                    |rt, st| {
                        let v = rt.call_value(view_fn.clone(), vec![st.clone()])?;
                        val_to_gui_node(Some(&v))
                    },
                    |rt, st, ev| {
                        let next = rt.call_value(update_fn.clone(), vec![st, gui_event_to_val(&ev)])?;
                        match next {
                            Value::Some(s) => Ok(Some(*s)),
                            Value::None => Ok(None),
                            other => Ok(Some(other)),
                        }
                    },
                )?;
                Ok(gui_node_to_val(&node))
            }
            "runApp" => {
                if args.len() < 4 {
                    return Err(
                        "clarity:gui.runApp expects (options, initial, view, update)".to_string(),
                    );
                }
                let mut iter = args.into_iter();
                let opts = val_to_gui_options(iter.next().as_ref())?;
                let initial = iter.next().unwrap();
                let view_fn = iter.next().unwrap();
                let update_fn = iter.next().unwrap();
                match gui_host::run_app_ctx(
                    self,
                    &opts,
                    initial,
                    |rt, st| {
                        let v = rt.call_value(view_fn.clone(), vec![st.clone()])?;
                        val_to_gui_node(Some(&v))
                    },
                    |rt, st, ev| {
                        let next = rt.call_value(update_fn.clone(), vec![st, gui_event_to_val(&ev)])?;
                        match next {
                            Value::Some(s) => Ok(Some(*s)),
                            Value::None => Ok(None),
                            other => Ok(Some(other)),
                        }
                    },
                ) {
                    Ok(msg) => Ok(Value::Ok(Box::new(Value::Text(msg)))),
                    Err(e) => Ok(Value::Err(Box::new(Value::Text(e)))),
                }
            }
            other => Err(format!("unknown clarity:gui function '{other}'")),
        }
    }
}

enum ExprOut {
    Val(Value),
    EarlyReturn(Value),
}

fn restore_binding(env: &mut BTreeMap<String, Value>, name: &str, prev: Option<Value>) {
    match prev {
        Some(v) => {
            env.insert(name.to_string(), v);
        }
        None => {
            env.remove(name);
        }
    }
}

fn extract_field(val: &Value, field: &str) -> Value {
    match val {
        Value::Record(m) => m.get(field).cloned().unwrap_or(Value::Nothing),
        _ => Value::Nothing,
    }
}

fn cmp_values(a: &Value, b: &Value) -> std::cmp::Ordering {
    match (a, b) {
        (Value::Int(x), Value::Int(y)) => x.cmp(y),
        (Value::Float(x), Value::Float(y)) => {
            x.partial_cmp(y).unwrap_or(std::cmp::Ordering::Equal)
        }
        (Value::Text(x), Value::Text(y)) => x.cmp(y),
        (Value::Bool(x), Value::Bool(y)) => x.cmp(y),
        _ => a.as_text().cmp(&b.as_text()),
    }
}

fn eval_binary(op: BinaryOp, l: Value, r: Value) -> Result<Value, String> {
    match (op, l, r) {
        (BinaryOp::JoinText, a, b) => Ok(Value::Text(a.as_text() + &b.as_text())),
        (BinaryOp::Add, Value::Text(a), Value::Text(b)) => Ok(Value::Text(a + &b)),
        (BinaryOp::Add, Value::Int(a), Value::Int(b)) => Ok(Value::Int(a.saturating_add(b))),
        (BinaryOp::Sub, Value::Int(a), Value::Int(b)) => Ok(Value::Int(a.saturating_sub(b))),
        (BinaryOp::Mul, Value::Int(a), Value::Int(b)) => Ok(Value::Int(a.saturating_mul(b))),
        (BinaryOp::Div, Value::Int(a), Value::Int(b)) => {
            if b == 0 {
                return Err("division by zero".to_string());
            }
            a.checked_div(b)
                .map(Value::Int)
                .ok_or_else(|| "integer division overflow".to_string())
        }
        (BinaryOp::Mod, Value::Int(a), Value::Int(b)) => {
            if b == 0 {
                return Err("modulo by zero".to_string());
            }
            a.checked_rem(b)
                .map(Value::Int)
                .ok_or_else(|| "integer remainder overflow".to_string())
        }
        (BinaryOp::Add, Value::Float(a), Value::Float(b)) => Ok(Value::Float(a + b)),
        (BinaryOp::Sub, Value::Float(a), Value::Float(b)) => Ok(Value::Float(a - b)),
        (BinaryOp::Mul, Value::Float(a), Value::Float(b)) => Ok(Value::Float(a * b)),
        (BinaryOp::Div, Value::Float(a), Value::Float(b)) => Ok(Value::Float(a / b)),
        (BinaryOp::Mod, Value::Float(a), Value::Float(b)) => Ok(Value::Float(a % b)),
        (BinaryOp::Eq, a, b) => Ok(Value::Bool(a == b)),
        (BinaryOp::Neq, a, b) => Ok(Value::Bool(a != b)),
        (BinaryOp::Lt, Value::Int(a), Value::Int(b)) => Ok(Value::Bool(a < b)),
        (BinaryOp::Lte, Value::Int(a), Value::Int(b)) => Ok(Value::Bool(a <= b)),
        (BinaryOp::Gt, Value::Int(a), Value::Int(b)) => Ok(Value::Bool(a > b)),
        (BinaryOp::Gte, Value::Int(a), Value::Int(b)) => Ok(Value::Bool(a >= b)),
        (BinaryOp::Lt, Value::Float(a), Value::Float(b)) => Ok(Value::Bool(a < b)),
        (BinaryOp::Lte, Value::Float(a), Value::Float(b)) => Ok(Value::Bool(a <= b)),
        (BinaryOp::Gt, Value::Float(a), Value::Float(b)) => Ok(Value::Bool(a > b)),
        (BinaryOp::Gte, Value::Float(a), Value::Float(b)) => Ok(Value::Bool(a >= b)),
        (BinaryOp::Lt, Value::Text(a), Value::Text(b)) => Ok(Value::Bool(a < b)),
        (BinaryOp::Lte, Value::Text(a), Value::Text(b)) => Ok(Value::Bool(a <= b)),
        (BinaryOp::Gt, Value::Text(a), Value::Text(b)) => Ok(Value::Bool(a > b)),
        (BinaryOp::Gte, Value::Text(a), Value::Text(b)) => Ok(Value::Bool(a >= b)),
        (op, a, b) => Err(format!(
            "unsupported binary op {:?} for {} and {}",
            op,
            a.debug_repr(),
            b.debug_repr()
        )),
    }
}

fn match_pattern(
    pat: &CheckedPattern,
    val: &Value,
    bindings: &mut BTreeMap<String, Value>,
) -> bool {
    match pat {
        CheckedPattern::Wildcard => true,
        CheckedPattern::Bind { name, .. } => {
            bindings.insert(name.clone(), val.clone());
            true
        }
        CheckedPattern::IntLit(n) => val == &Value::Int(*n),
        CheckedPattern::DecimalLit(x) => val == &Value::Float(*x),
        CheckedPattern::BoolLit(b) => val == &Value::Bool(*b),
        CheckedPattern::StringLit(s) => val == &Value::Text(s.clone()),
        CheckedPattern::Ok(inner) => match val {
            Value::Ok(v) => match_pattern(inner, v, bindings),
            _ => false,
        },
        CheckedPattern::Error(inner) => match val {
            Value::Err(v) => match_pattern(inner, v, bindings),
            _ => false,
        },
        CheckedPattern::Some(inner) => match val {
            Value::Some(v) => match_pattern(inner, v, bindings),
            _ => false,
        },
        CheckedPattern::None => matches!(val, Value::None),
        CheckedPattern::Variant {
            variant_name,
            fields,
            ..
        } => {
            let tag = Value::Variant(variant_name.clone());
            match val {
                Value::Record(map) if map.get(VARIANT_TAG) == Some(&tag) => {
                    fields.iter().all(|(name, _, p)| {
                        map.get(name)
                            .is_some_and(|v| match_pattern(p, v, bindings))
                    })
                }
                _ => fields.is_empty() && val == &tag,
            }
        }
        CheckedPattern::Record { fields, .. } => {
            let Value::Record(map) = val else {
                return false;
            };
            fields.iter().all(|(name, _, p)| {
                map.get(name)
                    .is_some_and(|v| match_pattern(p, v, bindings))
            })
        }
        CheckedPattern::List { elements, rest, .. } => {
            let Value::List(xs) = val else {
                return false;
            };
            if rest.is_some() {
                if xs.len() < elements.len() {
                    return false;
                }
            } else if xs.len() != elements.len() {
                return false;
            }
            for (p, v) in elements.iter().zip(xs.iter()) {
                if !match_pattern(p, v, bindings) {
                    return false;
                }
            }
            if let Some(rname) = rest {
                bindings.insert(rname.clone(), Value::List(xs[elements.len()..].to_vec()));
            }
            true
        }
        CheckedPattern::Or(alts) => alts.iter().any(|p| {
            let mut local = BTreeMap::new();
            if match_pattern(p, val, &mut local) {
                bindings.extend(local);
                true
            } else {
                false
            }
        }),
    }
}

fn eval_clarity_test(name: &str, args: Vec<Value>) -> Result<Value, String> {
    match name {
        "assertTrue" | "ok" => {
            let cond = args.first().and_then(|v| v.as_bool().ok()).unwrap_or(false);
            let msg = args
                .get(1)
                .map(Value::as_text)
                .filter(|s| !s.is_empty())
                .unwrap_or_else(|| "expected condition to be true".to_string());
            if !cond {
                return Err(format!("assertTrue failed: {msg}"));
            }
            Ok(Value::Nothing)
        }
        "assertFalse" => {
            let cond = args.first().and_then(|v| v.as_bool().ok()).unwrap_or(true);
            let msg = args
                .get(1)
                .map(Value::as_text)
                .filter(|s| !s.is_empty())
                .unwrap_or_else(|| "expected condition to be false".to_string());
            if cond {
                return Err(format!("assertFalse failed: {msg}"));
            }
            Ok(Value::Nothing)
        }
        "assertEqual" | "strictEqual" | "deepStrictEqual" | "equal" => {
            let actual = args.first().cloned().unwrap_or(Value::Nothing);
            let expected = args.get(1).cloned().unwrap_or(Value::Nothing);
            if actual != expected {
                return Err(format!(
                    "assertEqual failed:\n  actual:   {}\n  expected: {}",
                    actual.debug_repr(),
                    expected.debug_repr()
                ));
            }
            Ok(Value::Nothing)
        }
        "assertNotEqual" | "notStrictEqual" | "notEqual" => {
            let actual = args.first().cloned().unwrap_or(Value::Nothing);
            let unexpected = args.get(1).cloned().unwrap_or(Value::Nothing);
            if actual == unexpected {
                return Err(format!(
                    "assertNotEqual failed: value unexpectedly equaled {}",
                    actual.debug_repr()
                ));
            }
            Ok(Value::Nothing)
        }
        "assertContains" => {
            let hay = args.first().map(Value::as_text).unwrap_or_default();
            let needle = args.get(1).map(Value::as_text).unwrap_or_default();
            if !hay.contains(&needle) {
                return Err(format!(
                    "assertContains failed: expected {:?} to contain {:?}",
                    hay, needle
                ));
            }
            Ok(Value::Nothing)
        }
        "assertStartsWith" => {
            let text = args.first().map(Value::as_text).unwrap_or_default();
            let prefix = args.get(1).map(Value::as_text).unwrap_or_default();
            if !text.starts_with(&prefix) {
                return Err(format!(
                    "assertStartsWith failed: expected {:?} to start with {:?}",
                    text, prefix
                ));
            }
            Ok(Value::Nothing)
        }
        "assertEndsWith" => {
            let text = args.first().map(Value::as_text).unwrap_or_default();
            let suffix = args.get(1).map(Value::as_text).unwrap_or_default();
            if !text.ends_with(&suffix) {
                return Err(format!(
                    "assertEndsWith failed: expected {:?} to end with {:?}",
                    text, suffix
                ));
            }
            Ok(Value::Nothing)
        }
        "assertBetween" => {
            let val = args.first().map(Value::as_int).transpose()?.unwrap_or(0);
            let lo = args.get(1).map(Value::as_int).transpose()?.unwrap_or(0);
            let hi = args.get(2).map(Value::as_int).transpose()?.unwrap_or(0);
            if val < lo || val > hi {
                return Err(format!(
                    "assertBetween failed: expected {val} to be between {lo} and {hi}"
                ));
            }
            Ok(Value::Nothing)
        }
        "assertApprox" => {
            let actual = args.first().map(Value::as_float).transpose()?.unwrap_or(0.0);
            let expected = args.get(1).map(Value::as_float).transpose()?.unwrap_or(0.0);
            let tol = args
                .get(2)
                .map(Value::as_float)
                .transpose()?
                .unwrap_or(1e-6)
                .abs();
            if (actual - expected).abs() > tol {
                return Err(format!(
                    "assertApprox failed: actual {actual} differs from expected {expected} by more than {tol}"
                ));
            }
            Ok(Value::Nothing)
        }
        "assertOk" => match args.into_iter().next() {
            Some(Value::Ok(v)) => Ok(*v),
            Some(Value::Err(e)) => Err(format!(
                "assertOk failed: expected ok(...), got error({})",
                e.debug_repr()
            )),
            other => Err(format!("assertOk failed: expected Result, got {:?}", other)),
        },
        "assertError" => match args.into_iter().next() {
            Some(Value::Err(e)) => Ok(*e),
            Some(Value::Ok(v)) => Err(format!(
                "assertError failed: expected error(...), got ok({})",
                v.debug_repr()
            )),
            other => Err(format!(
                "assertError failed: expected Result, got {:?}",
                other
            )),
        },
        "assertSome" => match args.into_iter().next() {
            Some(Value::Some(v)) => Ok(*v),
            Some(Value::None) => Err("assertSome failed: expected some(...), got none".to_string()),
            other => Err(format!(
                "assertSome failed: expected optional value, got {:?}",
                other
            )),
        },
        "assertNone" => match args.first() {
            Some(Value::None) => Ok(Value::Nothing),
            Some(Value::Some(v)) => Err(format!(
                "assertNone failed: expected none, got some({})",
                v.debug_repr()
            )),
            other => Err(format!(
                "assertNone failed: expected optional value, got {:?}",
                other
            )),
        },
        "assertSnapshot" => {
            let label = args.first().map(Value::as_text).unwrap_or_default();
            let actual = args.get(1).map(Value::as_text).unwrap_or_default();
            let expected = args.get(2).map(Value::as_text).unwrap_or_default();
            if actual != expected {
                return Err(format_line_diff(&label, &actual, &expected));
            }
            Ok(Value::Nothing)
        }
        "failTest" | "fail" => {
            let reason = args
                .first()
                .map(Value::as_text)
                .unwrap_or_else(|| "test failed explicitly".to_string());
            Err(reason)
        }
        other => Err(format!("unknown clarity:test function '{other}'")),
    }
}

fn format_line_diff(label: &str, actual: &str, expected: &str) -> String {
    let a_lines: Vec<&str> = actual.lines().collect();
    let e_lines: Vec<&str> = expected.lines().collect();
    let max_n = a_lines.len().max(e_lines.len());
    let mut out = format!("assertSnapshot '{}' mismatch:\n", label);
    for i in 0..max_n {
        let a = a_lines.get(i).copied();
        let e = e_lines.get(i).copied();
        if a != e {
            if let Some(el) = e {
                out.push_str(&format!("  - expected L{}: {}\n", i + 1, el));
            }
            if let Some(al) = a {
                out.push_str(&format!("  + actual   L{}: {}\n", i + 1, al));
            }
        }
    }
    out.trim_end().to_string()
}

fn eval_node_path(name: &str, args: Vec<Value>) -> Result<Value, String> {
    match name {
        "join" => {
            let a = args.first().map(Value::as_text).unwrap_or_default();
            let b = args.get(1).map(Value::as_text).unwrap_or_default();
            Ok(Value::Text(
                Path::new(&a).join(&b).to_string_lossy().into_owned(),
            ))
        }
        "basename" => {
            let p = args.first().map(Value::as_text).unwrap_or_default();
            Ok(Value::Text(
                Path::new(&p)
                    .file_name()
                    .map(|s| s.to_string_lossy().into_owned())
                    .unwrap_or_default(),
            ))
        }
        "dirname" => {
            let p = args.first().map(Value::as_text).unwrap_or_default();
            Ok(Value::Text(
                Path::new(&p)
                    .parent()
                    .map(|s| s.to_string_lossy().into_owned())
                    .unwrap_or_else(|| ".".to_string()),
            ))
        }
        "extname" => {
            let p = args.first().map(Value::as_text).unwrap_or_default();
            Ok(Value::Text(
                Path::new(&p)
                    .extension()
                    .map(|s| format!(".{}", s.to_string_lossy()))
                    .unwrap_or_default(),
            ))
        }
        other => Err(format!("node:path.{other} not supported in runtime")),
    }
}

fn eval_node_fs(name: &str, args: Vec<Value>) -> Result<Value, String> {
    let p = args.first().map(Value::as_text).unwrap_or_default();
    match name {
        "readFileSync" | "readFile" => fs::read_to_string(&p)
            .map(Value::Text)
            .map_err(|e| format!("readFile failed for '{p}': {e}")),
        "writeFileSync" | "writeFile" => {
            let data = args.get(1).map(Value::as_text).unwrap_or_default();
            fs::write(&p, data)
                .map(|()| Value::Nothing)
                .map_err(|e| format!("writeFile failed for '{p}': {e}"))
        }
        "existsSync" | "exists" => Ok(Value::Bool(Path::new(&p).exists())),
        other => Err(format!("node:fs.{other} not supported in runtime")),
    }
}

fn eval_node_os(name: &str) -> Result<Value, String> {
    match name {
        "platform" => Ok(Value::Text(std::env::consts::OS.to_string())),
        "arch" => Ok(Value::Text(std::env::consts::ARCH.to_string())),
        "tmpdir" => Ok(Value::Text(
            std::env::temp_dir().to_string_lossy().into_owned(),
        )),
        other => Err(format!("node:os.{other} not supported in runtime")),
    }
}

// --- Value <-> TUI/GUI host struct conversions ---

fn val_to_string_list(v: Option<&Value>) -> Vec<String> {
    match v {
        Some(Value::List(xs)) => xs.iter().map(Value::as_text).collect(),
        _ => Vec::new(),
    }
}

fn val_to_string_table(v: Option<&Value>) -> Vec<Vec<String>> {
    match v {
        Some(Value::List(rows)) => rows
            .iter()
            .map(|r| match r {
                Value::List(cells) => cells.iter().map(Value::as_text).collect(),
                other => vec![other.as_text()],
            })
            .collect(),
        _ => Vec::new(),
    }
}

fn tui_size_to_val(s: &TuiSize) -> Value {
    Value::Record(BTreeMap::from([
        ("width".to_string(), Value::Int(s.width)),
        ("height".to_string(), Value::Int(s.height)),
    ]))
}

fn tui_key_to_val(ev: &TuiKeyEvent) -> Value {
    Value::Record(BTreeMap::from([
        ("key".to_string(), Value::Text(ev.key.clone())),
        ("ctrl".to_string(), Value::Bool(ev.ctrl)),
        ("alt".to_string(), Value::Bool(ev.alt)),
        ("width".to_string(), Value::Int(ev.width)),
        ("height".to_string(), Value::Int(ev.height)),
    ]))
}

fn val_to_tui_events(v: Option<&Value>) -> Result<Vec<TuiKeyEvent>, String> {
    let Some(Value::List(items)) = v else {
        return Ok(Vec::new());
    };
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        let Value::Record(m) = item else {
            return Err("expected TuiKeyEvent record".to_string());
        };
        out.push(TuiKeyEvent {
            key: m.get("key").map(Value::as_text).unwrap_or_default(),
            ctrl: m
                .get("ctrl")
                .and_then(|x| x.as_bool().ok())
                .unwrap_or(false),
            alt: m.get("alt").and_then(|x| x.as_bool().ok()).unwrap_or(false),
            width: m.get("width").and_then(|x| x.as_int().ok()).unwrap_or(80),
            height: m.get("height").and_then(|x| x.as_int().ok()).unwrap_or(24),
        });
    }
    Ok(out)
}

fn tui_node_to_val(n: &TuiNode) -> Value {
    Value::Record(BTreeMap::from([
        ("kind".to_string(), Value::Text(n.kind.clone())),
        ("text".to_string(), Value::Text(n.text.clone())),
        ("title".to_string(), Value::Text(n.title.clone())),
        ("fg".to_string(), Value::Text(n.fg.clone())),
        ("bg".to_string(), Value::Text(n.bg.clone())),
        ("bold".to_string(), Value::Bool(n.bold)),
        ("border".to_string(), Value::Text(n.border.clone())),
        ("width".to_string(), Value::Int(n.width)),
        ("height".to_string(), Value::Int(n.height)),
        ("value".to_string(), Value::Int(n.value)),
        ("max".to_string(), Value::Int(n.max)),
        (
            "items".to_string(),
            Value::List(n.items.iter().cloned().map(Value::Text).collect()),
        ),
        (
            "headers".to_string(),
            Value::List(n.headers.iter().cloned().map(Value::Text).collect()),
        ),
        (
            "rows".to_string(),
            Value::List(
                n.rows
                    .iter()
                    .map(|r| Value::List(r.iter().cloned().map(Value::Text).collect()))
                    .collect(),
            ),
        ),
        ("selected".to_string(), Value::Int(n.selected)),
        (
            "children".to_string(),
            Value::List(n.children.iter().map(tui_node_to_val).collect()),
        ),
    ]))
}

fn val_to_tui_node(v: Option<&Value>) -> Result<TuiNode, String> {
    let Some(Value::Record(m)) = v else {
        return Err("expected TuiNode record".to_string());
    };
    Ok(TuiNode {
        kind: m.get("kind").map(Value::as_text).unwrap_or_default(),
        text: m.get("text").map(Value::as_text).unwrap_or_default(),
        title: m.get("title").map(Value::as_text).unwrap_or_default(),
        fg: m.get("fg").map(Value::as_text).unwrap_or_default(),
        bg: m.get("bg").map(Value::as_text).unwrap_or_default(),
        bold: m.get("bold").and_then(|x| x.as_bool().ok()).unwrap_or(false),
        border: m.get("border").map(Value::as_text).unwrap_or_default(),
        width: m.get("width").and_then(|x| x.as_int().ok()).unwrap_or(0),
        height: m.get("height").and_then(|x| x.as_int().ok()).unwrap_or(0),
        value: m.get("value").and_then(|x| x.as_int().ok()).unwrap_or(0),
        max: m.get("max").and_then(|x| x.as_int().ok()).unwrap_or(100),
        items: val_to_string_list(m.get("items")),
        headers: val_to_string_list(m.get("headers")),
        rows: val_to_string_table(m.get("rows")),
        selected: m.get("selected").and_then(|x| x.as_int().ok()).unwrap_or(0),
        children: val_to_tui_nodes(m.get("children"))?,
    })
}

fn val_to_tui_nodes(v: Option<&Value>) -> Result<Vec<TuiNode>, String> {
    match v {
        Some(Value::List(xs)) => xs.iter().map(|x| val_to_tui_node(Some(x))).collect(),
        _ => Ok(Vec::new()),
    }
}

fn gui_options_to_val(o: &GuiOptions) -> Value {
    Value::Record(BTreeMap::from([
        ("title".to_string(), Value::Text(o.title.clone())),
        ("width".to_string(), Value::Int(o.width)),
        ("height".to_string(), Value::Int(o.height)),
        ("backend".to_string(), Value::Text(o.backend.clone())),
        ("theme".to_string(), Value::Text(o.theme.clone())),
        ("port".to_string(), Value::Int(o.port)),
    ]))
}

fn val_to_gui_options(v: Option<&Value>) -> Result<GuiOptions, String> {
    let Some(Value::Record(m)) = v else {
        return Err("expected GuiOptions record".to_string());
    };
    Ok(GuiOptions {
        title: m.get("title").map(Value::as_text).unwrap_or_default(),
        width: m.get("width").and_then(|x| x.as_int().ok()).unwrap_or(960),
        height: m.get("height").and_then(|x| x.as_int().ok()).unwrap_or(640),
        backend: m
            .get("backend")
            .map(Value::as_text)
            .unwrap_or_else(|| "native".to_string()),
        theme: m
            .get("theme")
            .map(Value::as_text)
            .unwrap_or_else(|| "system".to_string()),
        port: m.get("port").and_then(|x| x.as_int().ok()).unwrap_or(0),
    })
}

fn gui_event_to_val(ev: &GuiEvent) -> Value {
    Value::Record(BTreeMap::from([
        ("kind".to_string(), Value::Text(ev.kind.clone())),
        ("actionId".to_string(), Value::Text(ev.action_id.clone())),
        ("value".to_string(), Value::Text(ev.value.clone())),
    ]))
}

fn val_to_gui_events(v: Option<&Value>) -> Result<Vec<GuiEvent>, String> {
    let Some(Value::List(xs)) = v else {
        return Ok(Vec::new());
    };
    let mut out = Vec::with_capacity(xs.len());
    for item in xs {
        let Value::Record(m) = item else {
            return Err("expected GuiEvent record".to_string());
        };
        out.push(GuiEvent {
            kind: m.get("kind").map(Value::as_text).unwrap_or_default(),
            action_id: m.get("actionId").map(Value::as_text).unwrap_or_default(),
            value: m.get("value").map(Value::as_text).unwrap_or_default(),
        });
    }
    Ok(out)
}

fn gui_backend_info_to_val(info: &GuiBackendInfo) -> Value {
    Value::Record(BTreeMap::from([
        ("active".to_string(), Value::Text(info.active.clone())),
        (
            "nativeAvailable".to_string(),
            Value::Bool(info.native_available),
        ),
        (
            "nativeToolkit".to_string(),
            Value::Text(info.native_toolkit.clone()),
        ),
        (
            "chromiumAvailable".to_string(),
            Value::Bool(info.chromium_available),
        ),
        (
            "chromiumPath".to_string(),
            Value::Text(info.chromium_path.clone()),
        ),
        (
            "electronAvailable".to_string(),
            Value::Bool(info.electron_available),
        ),
        (
            "electronPath".to_string(),
            Value::Text(info.electron_path.clone()),
        ),
    ]))
}

fn gui_node_to_val(n: &GuiNode) -> Value {
    Value::Record(BTreeMap::from([
        ("kind".to_string(), Value::Text(n.kind.clone())),
        ("id".to_string(), Value::Text(n.id.clone())),
        ("text".to_string(), Value::Text(n.text.clone())),
        ("label".to_string(), Value::Text(n.label.clone())),
        ("value".to_string(), Value::Text(n.value.clone())),
        ("placeholder".to_string(), Value::Text(n.placeholder.clone())),
        ("tone".to_string(), Value::Text(n.tone.clone())),
        ("checked".to_string(), Value::Bool(n.checked)),
        ("numValue".to_string(), Value::Int(n.num_value)),
        ("min".to_string(), Value::Int(n.min)),
        ("max".to_string(), Value::Int(n.max)),
        (
            "items".to_string(),
            Value::List(n.items.iter().cloned().map(Value::Text).collect()),
        ),
        (
            "headers".to_string(),
            Value::List(n.headers.iter().cloned().map(Value::Text).collect()),
        ),
        (
            "rows".to_string(),
            Value::List(
                n.rows
                    .iter()
                    .map(|r| Value::List(r.iter().cloned().map(Value::Text).collect()))
                    .collect(),
            ),
        ),
        ("selected".to_string(), Value::Int(n.selected)),
        ("open".to_string(), Value::Bool(n.open)),
        (
            "children".to_string(),
            Value::List(n.children.iter().map(gui_node_to_val).collect()),
        ),
    ]))
}

fn val_to_gui_node(v: Option<&Value>) -> Result<GuiNode, String> {
    let Some(Value::Record(m)) = v else {
        return Err("expected GuiNode record".to_string());
    };
    Ok(GuiNode {
        kind: m.get("kind").map(Value::as_text).unwrap_or_default(),
        id: m.get("id").map(Value::as_text).unwrap_or_default(),
        text: m.get("text").map(Value::as_text).unwrap_or_default(),
        label: m.get("label").map(Value::as_text).unwrap_or_default(),
        value: m.get("value").map(Value::as_text).unwrap_or_default(),
        placeholder: m.get("placeholder").map(Value::as_text).unwrap_or_default(),
        tone: m.get("tone").map(Value::as_text).unwrap_or_default(),
        checked: m
            .get("checked")
            .and_then(|x| x.as_bool().ok())
            .unwrap_or(false),
        num_value: m.get("numValue").and_then(|x| x.as_int().ok()).unwrap_or(0),
        min: m.get("min").and_then(|x| x.as_int().ok()).unwrap_or(0),
        max: m.get("max").and_then(|x| x.as_int().ok()).unwrap_or(100),
        items: val_to_string_list(m.get("items")),
        headers: val_to_string_list(m.get("headers")),
        rows: val_to_string_table(m.get("rows")),
        selected: m.get("selected").and_then(|x| x.as_int().ok()).unwrap_or(0),
        open: m.get("open").and_then(|x| x.as_bool().ok()).unwrap_or(false),
        children: val_to_gui_nodes(m.get("children"))?,
    })
}

fn val_to_gui_nodes(v: Option<&Value>) -> Result<Vec<GuiNode>, String> {
    match v {
        Some(Value::List(xs)) => xs.iter().map(|x| val_to_gui_node(Some(x))).collect(),
        _ => Ok(Vec::new()),
    }
}

// --- Public Entrypoints ---

pub fn run_single_unit_test(
    program: &CheckedProgram,
    module: &CheckedModule,
    test: &CheckedTest,
) -> UnitTestOutcome {
    if test.skip {
        return UnitTestOutcome {
            module_name: module.name.clone(),
            test_name: test.name.clone(),
            tags: test.tags.clone(),
            span: test.span,
            verdict: UnitTestVerdict::Skipped,
            captured_output: Vec::new(),
        };
    }
    let t0 = Instant::now();
    let mut ctx = RuntimeCtx::new(program, true);
    let mut env = BTreeMap::new();
    let res = ctx.exec_stmts(&test.body, &mut env);
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let verdict = match res {
        Ok(Signal::Continue | Signal::Return(_)) => UnitTestVerdict::Passed { elapsed_ms },
        Ok(Signal::Fail(detail)) => UnitTestVerdict::Failed { detail, elapsed_ms },
        Ok(Signal::Break | Signal::SkipLoop) => UnitTestVerdict::Passed { elapsed_ms },
        Err(detail) => UnitTestVerdict::Failed { detail, elapsed_ms },
    };
    UnitTestOutcome {
        module_name: module.name.clone(),
        test_name: test.name.clone(),
        tags: test.tags.clone(),
        span: test.span,
        verdict,
        captured_output: ctx.stdout,
    }
}

pub fn run_program_unit_tests(program: &CheckedProgram) -> Vec<UnitTestOutcome> {
    let mut out = Vec::new();
    for module in &program.modules {
        for test in &module.tests {
            out.push(run_single_unit_test(program, module, test));
        }
    }
    out
}

/// Runs the entry module's `main()` function directly in Clarity's zero-dependency in-process runtime.
pub fn run_program_main(program: &CheckedProgram, capture_stdout: bool) -> Result<Vec<String>, String> {
    let (stdout, _exit_code) = run_program_main_with_exit(program, capture_stdout)?;
    Ok(stdout)
}

/// Runs `main()` and returns `(captured_stdout, exit_code)` where an `Integer` return value
/// becomes the process exit code (matching compiled ELF64, Mach-O, PE32+, and Wasm targets).
pub fn run_program_main_with_exit(
    program: &CheckedProgram,
    capture_stdout: bool,
) -> Result<(Vec<String>, i64), String> {
    let entry_idx = program.entry_module_index;
    if !program.has_main() {
        return Err("No 'main()' function found in entry module.".to_string());
    }
    let mut ctx = RuntimeCtx::new(program, capture_stdout);
    let ret = ctx.call_module_fn(entry_idx, "main", Vec::new())?;
    let exit_code = match ret {
        Value::Int(n) => n,
        _ => 0,
    };
    Ok((ctx.stdout, exit_code))
}

/// Evaluates a single `clarity:*` or `node:*` virtual builtin call directly for the
/// persistent `clarity __native-rt` coprocessor used by compiled native ELF64 binaries.
pub fn eval_host_std_call(
    canonical: &str,
    name: &str,
    args: Vec<Value>,
) -> Result<Value, String> {
    if canonical == "clarity:__builtin" {
        let s = args.first().map(Value::as_text).unwrap_or_default();
        return match name {
            "parseInteger" => match s.trim().parse::<i64>() {
                Ok(n) => Ok(Value::Ok(Box::new(Value::Int(n)))),
                Err(_) => Ok(Value::Err(Box::new(Value::Text(format!(
                    "Invalid integer: '{s}'"
                ))))),
            },
            "parseDecimal" => match s.trim().parse::<f64>() {
                Ok(f) if f.is_finite() => Ok(Value::Ok(Box::new(Value::Float(f)))),
                _ => Ok(Value::Err(Box::new(Value::Text(format!(
                    "Invalid decimal: '{s}'"
                ))))),
            },
            "textContains" => {
                let needle = args.get(1).map(Value::as_text).unwrap_or_default();
                Ok(Value::Bool(s.contains(&needle)))
            }
            other => Err(format!("unknown native builtin '{other}'")),
        };
    }
    let empty = CheckedProgram {
        config: crate::project::ProjectConfig::default_for_name(
            "native_rt",
            std::path::PathBuf::from("main.clarity"),
        ),
        modules: Vec::new(),
        entry_module_index: 0,
        local_native_files: Vec::new(),
    };
    let mut ctx = RuntimeCtx::new(&empty, true);
    ctx.eval_virtual_builtin(canonical, name, args)
}
