//! Deterministic property-based testing and delta/binary shrinking for Clarity `property` blocks.
//!
//! Runs zero-dependency, reproducible seeded trials over Clarity functions, shrinks any failing
//! input to a minimal counterexample, and issues deterministic `clr1_...` replay tokens.

use std::collections::BTreeMap;
use std::fmt;

use crate::ast::{BinaryOp, StateCheckKind, UnaryOp};
use crate::diagnostics::{Diagnostic, Span};
use crate::types::{
    BuiltinFunc, CallTarget, CheckedExpr, CheckedExprKind, CheckedFunctionBody, CheckedModule,
    CheckedPattern, CheckedProgram, CheckedProperty, CheckedPropertyParam, CheckedStmt,
    CheckedStmtKind, CheckedStringPart, Type,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PropValue {
    Int(i64),
    Bool(bool),
    Text(String),
    Variant(String),
    Record(BTreeMap<String, PropValue>),
    Ok(Box<PropValue>),
    Err(Box<PropValue>),
    Some(Box<PropValue>),
    None,
    List(Vec<PropValue>),
    Nothing,
}

impl fmt::Display for PropValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PropValue::Int(n) => write!(f, "{}", n),
            PropValue::Bool(b) => write!(f, "{}", b),
            PropValue::Text(s) => write!(f, "{:?}", s),
            PropValue::Variant(v) => write!(f, "{}", v),
            PropValue::Record(m) => {
                let inner = m
                    .iter()
                    .filter(|(key, _)| key.as_str() != VARIANT_TAG)
                    .map(|(k, v)| format!("{}: {}", k, v))
                    .collect::<Vec<_>>()
                    .join(", ");
                if let Some(PropValue::Variant(name)) = m.get(VARIANT_TAG) {
                    write!(f, "{name}({inner})")
                } else {
                    write!(f, "{{ {inner} }}")
                }
            }
            PropValue::Ok(v) => write!(f, "ok({})", v),
            PropValue::Err(v) => write!(f, "error({})", v),
            PropValue::Some(v) => write!(f, "some({})", v),
            PropValue::None => write!(f, "none"),
            PropValue::List(xs) => {
                let inner = xs
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(", ");
                write!(f, "[{}]", inner)
            }
            PropValue::Nothing => write!(f, "nothing"),
        }
    }
}

#[derive(Debug, Clone)]
pub struct PropertyRunOptions {
    pub default_seed: u64,
    pub default_trials: usize,
    pub replay: Option<String>,
}

impl Default for PropertyRunOptions {
    fn default() -> Self {
        Self {
            default_seed: 0,
            default_trials: 200,
            replay: None,
        }
    }
}

#[derive(Debug, Clone)]
pub enum PropertyVerdict {
    Passed {
        trials: usize,
        seed: u64,
    },
    Failed {
        trial: usize,
        seed: u64,
        shrink_steps: usize,
        original_inputs: BTreeMap<String, PropValue>,
        shrunk_inputs: BTreeMap<String, PropValue>,
        replay_token: String,
        detail: String,
    },
}

#[derive(Debug, Clone)]
pub struct PropertyOutcome {
    pub module_name: String,
    pub property_name: String,
    pub span: Span,
    pub verdict: PropertyVerdict,
}

impl PropertyOutcome {
    pub fn to_diagnostic(&self) -> Option<Diagnostic> {
        match &self.verdict {
            PropertyVerdict::Passed { .. } => None,
            PropertyVerdict::Failed {
                trial,
                shrink_steps,
                shrunk_inputs,
                replay_token,
                detail,
                ..
            } => {
                let inputs_str = shrunk_inputs
                    .iter()
                    .map(|(k, v)| format!("{} = {}", k, v))
                    .collect::<Vec<_>>()
                    .join(", ");
                let diagnostic = Diagnostic::error(
                    "E609",
                    format!(
                        "Property '{}' failed on trial {} (shrunk in {} step(s)): {} [{}]",
                        self.property_name, trial, shrink_steps, detail, inputs_str
                    ),
                    self.span,
                );
                Some(if replay_token.is_empty() {
                    diagnostic
                } else {
                    diagnostic.with_hint(format!(
                        "Replay deterministically with clarity verify <path> --replay '{replay_token}'"
                    ))
                })
            }
        }
    }
}

/// Runs all `property` declarations across the program with deterministic PRNG and shrinking.
pub fn run_program_properties(
    program: &CheckedProgram,
    options: &PropertyRunOptions,
) -> Vec<PropertyOutcome> {
    let mut outcomes = Vec::new();
    for module in &program.modules {
        for prop in &module.properties {
            let outcome = run_single_property(program, module, prop, options);
            outcomes.push(outcome);
        }
    }
    outcomes
}

#[derive(Debug, Clone)]
struct SplitMix64(u64);

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self(seed.wrapping_add(0x9e3779b97f4a7c15))
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }

    fn gen_range_i64(&mut self, lo: i64, hi_inclusive: i64) -> i64 {
        if hi_inclusive <= lo {
            return lo;
        }
        let span = (hi_inclusive as i128 - lo as i128 + 1) as u128;
        let offset = (self.next_u64() as u128) % span;
        (lo as i128 + offset as i128) as i64
    }
}

fn param_int_bounds(p: &CheckedPropertyParam) -> (i64, i64) {
    if let Some((lo, hi, inclusive)) = p.range {
        let hi_inc = if inclusive { hi } else { hi.saturating_sub(1) };
        return (lo, hi_inc.max(lo));
    }
    if let Some(refinement) = &p.refinement
        && let Some((lo, hi)) = refinement.int_bounds
    {
        return (lo, hi.max(lo));
    }
    (-1000, 1000)
}

// '$' cannot occur in a Clarity field name. Keep the public PropValue enum exhaustive.
const VARIANT_TAG: &str = "$variant";

fn choice_value(name: &str, mut fields: BTreeMap<String, PropValue>) -> PropValue {
    let tag = PropValue::Variant(name.into());
    if fields.is_empty() {
        return tag;
    }
    fields.insert(VARIANT_TAG.into(), tag);
    PropValue::Record(fields)
}

fn instantiate(ty: &Type, params: &[String], args: &[Type]) -> Type {
    let resolve = |ty: &Type| instantiate(ty, params, args);
    match ty {
        Type::TypeParam(name) => params
            .iter()
            .position(|p| p == name)
            .and_then(|i| args.get(i))
            .unwrap_or(ty)
            .clone(),
        Type::List(t) => Type::List(Box::new(resolve(t))),
        Type::Optional(t) => Type::Optional(Box::new(resolve(t))),
        Type::Record {
            module_id,
            name,
            type_args,
        } => Type::Record {
            module_id: *module_id,
            name: name.clone(),
            type_args: type_args.iter().map(resolve).collect(),
        },
        Type::Choice {
            module_id,
            name,
            type_args,
        } => Type::Choice {
            module_id: *module_id,
            name: name.clone(),
            type_args: type_args.iter().map(resolve).collect(),
        },
        _ => ty.clone(),
    }
}

fn generate_value(
    program: &CheckedProgram,
    ty: &Type,
    bounds: (i64, i64),
    rng: &mut SplitMix64,
    trial: usize,
    depth: usize,
) -> Result<PropValue, String> {
    if depth > 32 {
        return Err(format!("cannot construct a finite value of type '{ty}'"));
    }
    let nested = |ty: &Type, rng: &mut SplitMix64, probe| {
        generate_value(program, ty, (-1000, 1000), rng, probe, depth + 1)
    };
    let fields =
        |defs: &[(String, Type)], params: &[String], args: &[Type], rng: &mut SplitMix64| {
            defs.iter()
                .map(|(key, ty)| {
                    let value = nested(&instantiate(ty, params, args), rng, trial)?;
                    Ok((key.clone(), value))
                })
                .collect::<Result<BTreeMap<_, _>, String>>()
        };
    Ok(match ty {
        Type::Whole => {
            let (lo, hi) = bounds;
            let n = [lo, hi, 0, 1, -1]
                .get(trial)
                .copied()
                .filter(|n| (lo..=hi).contains(n))
                .unwrap_or_else(|| rng.gen_range_i64(lo, hi));
            PropValue::Int(n)
        }
        Type::Flag => PropValue::Bool(match trial {
            0 => false,
            1 => true,
            _ => rng.next_u64() & 1 == 1,
        }),
        Type::Text => {
            let probes = [
                "",
                "a",
                "az",
                " ",
                "\n",
                "\t",
                "\"\\",
                "\0",
                "~",
                "0123456789abcdef",
            ];
            let s = if let Some(s) = probes.get(trial) {
                s.to_string()
            } else {
                let (lo, hi) = if rng.next_u64() & 1 == 0 {
                    (b'a', b'z')
                } else {
                    (b' ', b'~')
                };
                (0..rng.gen_range_i64(0, 16))
                    .map(|_| rng.gen_range_i64(lo.into(), hi.into()) as u8 as char)
                    .collect()
            };
            PropValue::Text(s)
        }
        Type::List(elem) => {
            let len = match trial {
                _ if depth >= 6 => 0,
                0 => 0,
                1 => 1,
                2 => 8,
                _ => rng.gen_range_i64(0, 8) as usize,
            };
            PropValue::List(
                (0..len)
                    .map(|i| nested(elem, rng, trial + i))
                    .collect::<Result<_, _>>()?,
            )
        }
        Type::Optional(inner) => {
            if depth >= 6 || trial == 0 || (trial > 1 && rng.next_u64() & 1 == 0) {
                PropValue::None
            } else {
                PropValue::Some(Box::new(nested(inner, rng, trial - 1)?))
            }
        }
        Type::Record {
            module_id,
            name,
            type_args,
        } => {
            let def = program
                .record_def(*module_id, name)
                .ok_or_else(|| format!("unknown record '{name}'"))?;
            PropValue::Record(fields(&def.fields, &def.type_params, type_args, rng)?)
        }
        Type::Choice {
            module_id,
            name,
            type_args,
        } => {
            let def = program
                .choice_def(*module_id, name)
                .ok_or_else(|| format!("unknown choice '{name}'"))?;
            let variants = &def.variants;
            let variant = if depth >= 6 {
                variants.iter().min_by_key(|v| v.fields.len())
            } else if trial < variants.len() {
                variants.get(trial)
            } else {
                variants.get(rng.gen_range_i64(0, variants.len() as i64 - 1) as usize)
            }
            .ok_or_else(|| format!("empty choice '{name}'"))?;
            choice_value(
                &variant.name,
                fields(&variant.fields, &def.type_params, type_args, rng)?,
            )
        }
        _ => return Err(format!("unsupported property parameter type '{ty}'")),
    })
}

fn encode_fields(fields: &BTreeMap<String, PropValue>, separator: &str) -> String {
    fields
        .iter()
        .map(|(key, value)| format!("{key}={}", encode_value(value)))
        .collect::<Vec<_>>()
        .join(separator)
}

fn encode_value(value: &PropValue) -> String {
    match value {
        PropValue::Int(n) => format!("i{n}"),
        PropValue::Bool(b) => format!("b{}", u8::from(*b)),
        PropValue::Variant(name) => format!("v{name}"),
        PropValue::Text(s) => format!(
            "s:{}",
            s.as_bytes()
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect::<String>()
        ),
        PropValue::List(items) => format!(
            "[{}]",
            items.iter().map(encode_value).collect::<Vec<_>>().join(",")
        ),
        PropValue::Record(fields) => format!("{{{}}}", encode_fields(fields, ",")),
        PropValue::None => "none".into(),
        PropValue::Some(v) => format!("some({})", encode_value(v)),
        PropValue::Ok(v) => format!("ok({})", encode_value(v)),
        PropValue::Err(v) => format!("err({})", encode_value(v)),
        PropValue::Nothing => "nothing".into(),
    }
}

fn encode_replay_token(seed: u64, trial: usize, inputs: &BTreeMap<String, PropValue>) -> String {
    format!("clr1_{seed}_{trial}_{}", encode_fields(inputs, ";"))
}

// Values use hex text, so only containers can embed a separator.
fn entries(raw: &str) -> Option<Vec<&str>> {
    if raw.is_empty() {
        return Some(Vec::new());
    }
    let mut parts = Vec::new();
    let mut start = 0;
    let mut depth = 0usize;
    for (i, b) in raw.bytes().enumerate() {
        match b {
            b'[' | b'{' | b'(' => {
                depth += 1;
                if depth > 64 {
                    return None;
                }
            }
            b']' | b'}' | b')' => depth = depth.checked_sub(1)?,
            b',' | b';' if depth == 0 => {
                parts.push(&raw[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    parts.push(&raw[start..]);
    (depth == 0).then_some(parts)
}

fn decode_fields(raw: &str) -> Option<BTreeMap<String, PropValue>> {
    let mut fields = BTreeMap::new();
    for pair in entries(raw)? {
        let (key, value) = pair.split_once('=')?;
        if key.is_empty() || fields.insert(key.into(), decode_value(value)?).is_some() {
            return None;
        }
    }
    Some(fields)
}

fn decode_value(raw: &str) -> Option<PropValue> {
    let inner = |prefix: &str, suffix: char| raw.strip_prefix(prefix)?.strip_suffix(suffix);
    Some(match raw {
        "b0" => PropValue::Bool(false),
        "b1" => PropValue::Bool(true),
        "none" => PropValue::None,
        "nothing" => PropValue::Nothing,
        _ if raw.starts_with('i') => PropValue::Int(raw[1..].parse().ok()?),
        _ if raw.starts_with('v') => PropValue::Variant(raw[1..].into()),
        _ if raw.starts_with("s:") => {
            let hex = &raw[2..];
            if !hex.is_ascii() || hex.len() % 2 != 0 {
                return None;
            }
            let bytes = (0..hex.len())
                .step_by(2)
                .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).ok())
                .collect::<Option<Vec<_>>>()?;
            PropValue::Text(String::from_utf8(bytes).ok()?)
        }
        _ if raw.starts_with('[') => PropValue::List(
            entries(inner("[", ']')?)?
                .into_iter()
                .map(decode_value)
                .collect::<Option<_>>()?,
        ),
        _ if raw.starts_with('{') => PropValue::Record(decode_fields(inner("{", '}')?)?),
        _ if raw.starts_with("some(") => {
            PropValue::Some(Box::new(decode_value(inner("some(", ')')?)?))
        }
        _ if raw.starts_with("ok(") => PropValue::Ok(Box::new(decode_value(inner("ok(", ')')?)?)),
        _ if raw.starts_with("err(") => {
            PropValue::Err(Box::new(decode_value(inner("err(", ')')?)?))
        }
        _ => return None,
    })
}

fn decode_replay_token(token: &str) -> Option<(u64, usize, BTreeMap<String, PropValue>)> {
    let mut parts = token.strip_prefix("clr1_")?.splitn(3, '_');
    Some((
        parts.next()?.parse().ok()?,
        parts.next()?.parse().ok()?,
        decode_fields(parts.next()?)?,
    ))
}

pub fn run_single_property(
    program: &CheckedProgram,
    module: &CheckedModule,
    prop: &CheckedProperty,
    options: &PropertyRunOptions,
) -> PropertyOutcome {
    let seed = prop.seed.unwrap_or(options.default_seed);
    let trials = prop.trials.unwrap_or(options.default_trials).max(1);

    let failed_run = |trial, detail| PropertyOutcome {
        module_name: module.name.clone(),
        property_name: prop.name.clone(),
        span: prop.span,
        verdict: PropertyVerdict::Failed {
            trial,
            seed,
            shrink_steps: 0,
            original_inputs: BTreeMap::new(),
            shrunk_inputs: BTreeMap::new(),
            replay_token: String::new(),
            detail,
        },
    };

    if let Some(token) = &options.replay {
        let Some((rseed, rtrial, inputs)) = decode_replay_token(token) else {
            return failed_run(0, "invalid clr1 replay token".into());
        };
        if let Err(detail) = eval_property_body(program, prop, &inputs) {
            return PropertyOutcome {
                module_name: module.name.clone(),
                property_name: prop.name.clone(),
                span: prop.span,
                verdict: PropertyVerdict::Failed {
                    trial: rtrial,
                    seed: rseed,
                    shrink_steps: 0,
                    original_inputs: inputs.clone(),
                    shrunk_inputs: inputs,
                    replay_token: token.clone(),
                    detail,
                },
            };
        }
        return PropertyOutcome {
            module_name: module.name.clone(),
            property_name: prop.name.clone(),
            span: prop.span,
            verdict: PropertyVerdict::Passed {
                trials: 1,
                seed: rseed,
            },
        };
    }

    let mut rng = SplitMix64::new(seed);
    for trial in 0..trials {
        let generated = prop
            .params
            .iter()
            .map(|p| {
                let value =
                    generate_value(program, &p.ty, param_int_bounds(p), &mut rng, trial, 0)?;
                Ok((p.name.clone(), value))
            })
            .collect::<Result<BTreeMap<_, _>, String>>();
        let inputs = match generated {
            Ok(inputs) => inputs,
            Err(detail) => return failed_run(trial, detail),
        };
        if let Err(detail) = eval_property_body(program, prop, &inputs) {
            let original = inputs.clone();
            let mut shrunk = inputs;
            let mut shrink_steps = 0usize;

            loop {
                let before = shrink_steps;
                for p in &prop.params {
                    let (lo, hi) = param_int_bounds(p);
                    let current = shrunk[&p.name].clone();
                    if shrink_value(&current, 0i64.clamp(lo, hi), &mut |candidate| {
                        let mut inputs = shrunk.clone();
                        inputs.insert(p.name.clone(), candidate);
                        if eval_property_body(program, prop, &inputs).as_ref().err()
                            == Some(&detail)
                        {
                            shrunk = inputs;
                            return true;
                        }
                        false
                    }) {
                        shrink_steps += 1;
                    }
                }
                if before == shrink_steps {
                    break;
                }
            }

            let replay_token = encode_replay_token(seed, trial, &shrunk);
            return PropertyOutcome {
                module_name: module.name.clone(),
                property_name: prop.name.clone(),
                span: prop.span,
                verdict: PropertyVerdict::Failed {
                    trial,
                    seed,
                    shrink_steps,
                    original_inputs: original,
                    shrunk_inputs: shrunk,
                    replay_token,
                    detail,
                },
            };
        }
    }

    PropertyOutcome {
        module_name: module.name.clone(),
        property_name: prop.name.clone(),
        span: prop.span,
        verdict: PropertyVerdict::Passed { trials, seed },
    }
}

// Try progressively smaller moves toward the target, including the final unit step.
fn reduce_number(n: i64, target: i64, mut accept: impl FnMut(i64) -> bool) -> bool {
    let mut distance = i128::from(n) - i128::from(target);
    while distance != 0 {
        if accept((i128::from(n) - distance) as i64) {
            return true;
        }
        distance /= 2;
    }
    false
}

fn delete_chunks<T: Clone>(items: &[T], mut accept: impl FnMut(Vec<T>) -> bool) -> bool {
    let mut size = items.len();
    while size > 0 {
        for start in (0..items.len()).step_by(size) {
            let end = (start + size).min(items.len());
            if accept([&items[..start], &items[end..]].concat()) {
                return true;
            }
        }
        if size == 1 {
            break;
        }
        size = size.div_ceil(2);
    }
    false
}

// Stop at the first failing candidate, without materializing the whole shrink tree.
fn shrink_value(value: &PropValue, target: i64, accept: &mut dyn FnMut(PropValue) -> bool) -> bool {
    match value {
        PropValue::Int(n) => reduce_number(*n, target, |v| accept(PropValue::Int(v))),
        PropValue::Bool(true) => accept(PropValue::Bool(false)),
        PropValue::Text(s) => {
            let chars: Vec<_> = s.chars().collect();
            delete_chunks(&chars, |xs| {
                accept(PropValue::Text(xs.into_iter().collect()))
            }) || chars.iter().enumerate().any(|(i, &ch)| {
                reduce_number(ch as i64, 'a' as i64, |v| {
                    let Some(c) = char::from_u32(v as u32) else {
                        return false;
                    };
                    let mut next = chars.clone();
                    next[i] = c;
                    accept(PropValue::Text(next.into_iter().collect()))
                })
            })
        }
        PropValue::List(xs) => {
            delete_chunks(xs, |ys| accept(PropValue::List(ys)))
                || xs.iter().enumerate().any(|(i, item)| {
                    shrink_value(item, 0, &mut |v| {
                        let mut next = xs.clone();
                        next[i] = v;
                        accept(PropValue::List(next))
                    })
                })
        }
        PropValue::Some(inner) => {
            accept(PropValue::None)
                || shrink_value(inner, 0, &mut |v| accept(PropValue::Some(Box::new(v))))
        }
        PropValue::Record(fields) => fields.iter().any(|(key, item)| {
            shrink_value(item, 0, &mut |v| {
                let mut next = fields.clone();
                next.insert(key.clone(), v);
                accept(PropValue::Record(next))
            })
        }),
        _ => false,
    }
}

enum ExecSignal {
    Continue,
    Return(PropValue),
    AssertionFailed(String),
}

fn eval_property_body(
    program: &CheckedProgram,
    prop: &CheckedProperty,
    inputs: &BTreeMap<String, PropValue>,
) -> Result<(), String> {
    let mut env = inputs.clone();
    match exec_stmts(program, &prop.body, &mut env, 0) {
        Ok(ExecSignal::AssertionFailed(msg)) => Err(msg),
        Ok(_) => Ok(()),
        Err(err) => Err(err),
    }
}

fn exec_stmts(
    program: &CheckedProgram,
    stmts: &[CheckedStmt],
    env: &mut BTreeMap<String, PropValue>,
    depth: usize,
) -> Result<ExecSignal, String> {
    if depth > 64 {
        return Err("recursion limit exceeded during property execution".to_string());
    }
    for stmt in stmts {
        match &stmt.kind {
            CheckedStmtKind::Let { name, value, .. } | CheckedStmtKind::Set { name, value } => {
                let v = eval_expr(program, value, env, depth)?;
                env.insert(name.clone(), v);
            }
            CheckedStmtKind::LetMatch { match_stmt, .. } => {
                match exec_stmts(
                    program,
                    std::slice::from_ref(match_stmt.as_ref()),
                    env,
                    depth,
                )? {
                    ExecSignal::Continue => {}
                    sig => return Ok(sig),
                }
            }
            CheckedStmtKind::Append { value, target, .. } => {
                let item = eval_expr(program, value, env, depth)?;
                let Some(PropValue::List(items)) = env.get_mut(target) else {
                    return Err(format!("cannot append to '{target}'"));
                };
                items.push(item);
            }
            CheckedStmtKind::ForEachList {
                var, list, body, ..
            } => {
                let PropValue::List(items) = eval_expr(program, list, env, depth)? else {
                    return Err("for each expects a list".into());
                };
                for item in items {
                    env.insert(var.clone(), item);
                    match exec_stmts(program, body, env, depth)? {
                        ExecSignal::Continue => {}
                        sig => return Ok(sig),
                    }
                }
            }
            CheckedStmtKind::Prove(expr) => {
                let v = eval_expr(program, expr, env, depth)?;
                if v != PropValue::Bool(true) {
                    return Ok(ExecSignal::AssertionFailed(
                        "property assertion evaluated to false".to_string(),
                    ));
                }
            }
            CheckedStmtKind::If {
                condition,
                then_stmts,
                else_stmts,
            } => {
                let c = eval_expr(program, condition, env, depth)?;
                if c == PropValue::Bool(true) {
                    match exec_stmts(program, then_stmts, env, depth)? {
                        ExecSignal::Continue => {}
                        sig => return Ok(sig),
                    }
                } else if let Some(es) = else_stmts {
                    match exec_stmts(program, es, env, depth)? {
                        ExecSignal::Continue => {}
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
                let PropValue::Int(s) = eval_expr(program, start, env, depth)? else {
                    return Err("range start must be Integer".to_string());
                };
                let PropValue::Int(e) = eval_expr(program, end, env, depth)? else {
                    return Err("range end must be Integer".to_string());
                };
                let hi = if *inclusive { e } else { e.saturating_sub(1) };
                let mut steps = 0usize;
                let mut cur = s;
                while cur <= hi && steps < 10_000 {
                    env.insert(var.clone(), PropValue::Int(cur));
                    match exec_stmts(program, body, env, depth)? {
                        ExecSignal::Continue => {}
                        sig => return Ok(sig),
                    }
                    cur = cur.saturating_add(1);
                    steps += 1;
                }
            }
            CheckedStmtKind::Match { subject, arms } => {
                let sv = eval_expr(program, subject, env, depth)?;
                for arm in arms {
                    let mut bindings = BTreeMap::new();
                    if match_pattern(&arm.pattern, &sv, &mut bindings) {
                        let saved = env.clone();
                        env.extend(bindings);
                        let guard_ok = match &arm.guard {
                            Some(g) => eval_expr(program, g, env, depth)? == PropValue::Bool(true),
                            None => true,
                        };
                        if guard_ok {
                            match exec_stmts(program, &arm.body, env, depth)? {
                                ExecSignal::Continue => break,
                                sig => return Ok(sig),
                            }
                        }
                        *env = saved;
                    }
                }
            }
            CheckedStmtKind::Return(Some(e)) => {
                let v = eval_expr(program, e, env, depth)?;
                return Ok(ExecSignal::Return(v));
            }
            CheckedStmtKind::Return(None) => return Ok(ExecSignal::Return(PropValue::Nothing)),
            CheckedStmtKind::Provide { body, .. } => match exec_stmts(program, body, env, depth)? {
                ExecSignal::Continue => {}
                sig => return Ok(sig),
            },
            CheckedStmtKind::Expr(e) | CheckedStmtKind::Discard(e) => {
                let _ = eval_expr(program, e, env, depth)?;
            }
            _ => {}
        }
    }
    Ok(ExecSignal::Continue)
}

fn match_pattern(
    pat: &CheckedPattern,
    val: &PropValue,
    bindings: &mut BTreeMap<String, PropValue>,
) -> bool {
    match pat {
        CheckedPattern::Wildcard => true,
        CheckedPattern::Bind { name, .. } => {
            bindings.insert(name.clone(), val.clone());
            true
        }
        CheckedPattern::IntLit(n) => val == &PropValue::Int(*n),
        CheckedPattern::BoolLit(b) => val == &PropValue::Bool(*b),
        CheckedPattern::StringLit(s) => val == &PropValue::Text(s.clone()),
        CheckedPattern::Ok(inner) => match val {
            PropValue::Ok(v) => match_pattern(inner, v, bindings),
            _ => false,
        },
        CheckedPattern::Error(inner) => match val {
            PropValue::Err(v) => match_pattern(inner, v, bindings),
            _ => false,
        },
        CheckedPattern::Some(inner) => match val {
            PropValue::Some(v) => match_pattern(inner, v, bindings),
            _ => false,
        },
        CheckedPattern::None => val == &PropValue::None,
        CheckedPattern::Variant {
            variant_name,
            fields,
            ..
        } => {
            let tag = PropValue::Variant(variant_name.clone());
            match val {
                PropValue::Record(map) if map.get(VARIANT_TAG) == Some(&tag) => {
                    fields.iter().all(|(name, _, pat)| {
                        map.get(name)
                            .is_some_and(|v| match_pattern(pat, v, bindings))
                    })
                }
                _ => fields.is_empty() && val == &tag,
            }
        }
        CheckedPattern::Record { fields, .. } => {
            let PropValue::Record(map) = val else {
                return false;
            };
            fields.iter().all(|(name, _, pat)| {
                map.get(name)
                    .is_some_and(|v| match_pattern(pat, v, bindings))
            })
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
        _ => false,
    }
}

fn as_text(value: PropValue) -> String {
    match value {
        PropValue::Text(s) => s,
        other => other.to_string(),
    }
}

fn eval_expr(
    program: &CheckedProgram,
    expr: &CheckedExpr,
    env: &mut BTreeMap<String, PropValue>,
    depth: usize,
) -> Result<PropValue, String> {
    match &expr.kind {
        CheckedExprKind::IntLit(n) => Ok(PropValue::Int(*n)),
        CheckedExprKind::BoolLit(b) => Ok(PropValue::Bool(*b)),
        CheckedExprKind::StringLit(s) => Ok(PropValue::Text(s.clone())),
        CheckedExprKind::InterpolatedString(parts) => {
            let mut text = String::new();
            for part in parts {
                match part {
                    CheckedStringPart::Literal(s) => text.push_str(s),
                    CheckedStringPart::Expr(e) => {
                        text.push_str(&as_text(eval_expr(program, e, env, depth)?))
                    }
                }
            }
            Ok(PropValue::Text(text))
        }
        CheckedExprKind::ListLit(items) => items
            .iter()
            .map(|e| eval_expr(program, e, env, depth))
            .collect::<Result<Vec<_>, _>>()
            .map(PropValue::List),
        CheckedExprKind::LengthOf(e) => {
            let len = match eval_expr(program, e, env, depth)? {
                PropValue::Text(s) => s.chars().count(),
                PropValue::List(xs) => xs.len(),
                _ => return Err("size expects Text or List".into()),
            };
            Ok(PropValue::Int(len as i64))
        }
        CheckedExprKind::ItemAt { list, index } => {
            let PropValue::List(xs) = eval_expr(program, list, env, depth)? else {
                return Err("indexing expects a list".into());
            };
            let PropValue::Int(i) = eval_expr(program, index, env, depth)? else {
                return Err("index must be an integer".into());
            };
            Ok(usize::try_from(i)
                .ok()
                .and_then(|i| xs.get(i))
                .map_or(PropValue::None, |v| PropValue::Some(Box::new(v.clone()))))
        }
        CheckedExprKind::SumOf {
            list,
            is_float: false,
            ..
        } => {
            let PropValue::List(xs) = eval_expr(program, list, env, depth)? else {
                return Err("sum expects a list".into());
            };
            let sum = xs.into_iter().try_fold(0i64, |sum, x| match x {
                PropValue::Int(n) => Ok(sum.saturating_add(n)),
                _ => Err("expected integer in sum"),
            })?;
            Ok(PropValue::Int(sum))
        }
        CheckedExprKind::OrDefault {
            expr: inner,
            fallback,
            ..
        } => match eval_expr(program, inner, env, depth)? {
            PropValue::Some(v) | PropValue::Ok(v) => Ok(*v),
            PropValue::None | PropValue::Err(_) => eval_expr(program, fallback, env, depth),
            _ => Err("or default expects an option or result".into()),
        },
        CheckedExprKind::NoneLit => Ok(PropValue::None),
        CheckedExprKind::LocalVar(name) => env
            .get(name)
            .cloned()
            .ok_or_else(|| format!("unbound variable '{}'", name)),
        CheckedExprKind::ChoiceUnit { variant_name, .. } => {
            Ok(PropValue::Variant(variant_name.clone()))
        }
        CheckedExprKind::ChoiceConstruct {
            variant_name, args, ..
        } => {
            let mut fields = BTreeMap::new();
            for (name, value) in args {
                fields.insert(name.clone(), eval_expr(program, value, env, depth)?);
            }
            Ok(choice_value(variant_name, fields))
        }
        CheckedExprKind::RecordLit { fields, .. } => {
            let mut map = BTreeMap::new();
            for (k, e) in fields {
                map.insert(k.clone(), eval_expr(program, e, env, depth)?);
            }
            Ok(PropValue::Record(map))
        }
        CheckedExprKind::RecordUpdate { base, updates, .. } => {
            let PropValue::Record(mut map) = eval_expr(program, base, env, depth)? else {
                return Err("record update target is not a record".to_string());
            };
            for (k, e) in updates {
                map.insert(k.clone(), eval_expr(program, e, env, depth)?);
            }
            Ok(PropValue::Record(map))
        }
        CheckedExprKind::FieldAccess { target, field } => {
            let PropValue::Record(map) = eval_expr(program, target, env, depth)? else {
                return Err(format!("cannot access field '{}' on non-record", field));
            };
            map.get(field)
                .cloned()
                .ok_or_else(|| format!("missing field '{}'", field))
        }
        CheckedExprKind::Unary { op, expr: inner } => {
            let v = eval_expr(program, inner, env, depth)?;
            match (op, v) {
                (UnaryOp::Neg, PropValue::Int(n)) => Ok(PropValue::Int(n.wrapping_neg())),
                (UnaryOp::Not, PropValue::Bool(b)) => Ok(PropValue::Bool(!b)),
                _ => Err("invalid unary operand".to_string()),
            }
        }
        CheckedExprKind::Binary { op, left, right } => {
            if *op == BinaryOp::And {
                if eval_expr(program, left, env, depth)? == PropValue::Bool(false) {
                    return Ok(PropValue::Bool(false));
                }
                return eval_expr(program, right, env, depth);
            }
            if *op == BinaryOp::Or {
                if eval_expr(program, left, env, depth)? == PropValue::Bool(true) {
                    return Ok(PropValue::Bool(true));
                }
                return eval_expr(program, right, env, depth);
            }
            let l = eval_expr(program, left, env, depth)?;
            let r = eval_expr(program, right, env, depth)?;
            match (op, l, r) {
                (BinaryOp::JoinText, a, b) => Ok(PropValue::Text(as_text(a) + &as_text(b))),
                (BinaryOp::Add, PropValue::Text(a), PropValue::Text(b)) => {
                    Ok(PropValue::Text(a + &b))
                }
                (BinaryOp::Add, PropValue::Int(a), PropValue::Int(b)) => {
                    Ok(PropValue::Int(a.saturating_add(b)))
                }
                (BinaryOp::Sub, PropValue::Int(a), PropValue::Int(b)) => {
                    Ok(PropValue::Int(a.saturating_sub(b)))
                }
                (BinaryOp::Mul, PropValue::Int(a), PropValue::Int(b)) => {
                    Ok(PropValue::Int(a.saturating_mul(b)))
                }
                (BinaryOp::Div, PropValue::Int(a), PropValue::Int(b)) => {
                    if b == 0 {
                        return Err("division by zero".to_string());
                    }
                    a.checked_div(b)
                        .map(PropValue::Int)
                        .ok_or_else(|| "integer division overflow".into())
                }
                (BinaryOp::Mod, PropValue::Int(a), PropValue::Int(b)) => {
                    if b == 0 {
                        return Err("modulo by zero".to_string());
                    }
                    a.checked_rem(b)
                        .map(PropValue::Int)
                        .ok_or_else(|| "integer remainder overflow".into())
                }
                (BinaryOp::Eq, a, b) => Ok(PropValue::Bool(a == b)),
                (BinaryOp::Neq, a, b) => Ok(PropValue::Bool(a != b)),
                (BinaryOp::Lt, PropValue::Int(a), PropValue::Int(b)) => Ok(PropValue::Bool(a < b)),
                (BinaryOp::Lte, PropValue::Int(a), PropValue::Int(b)) => {
                    Ok(PropValue::Bool(a <= b))
                }
                (BinaryOp::Gt, PropValue::Int(a), PropValue::Int(b)) => Ok(PropValue::Bool(a > b)),
                (BinaryOp::Gte, PropValue::Int(a), PropValue::Int(b)) => {
                    Ok(PropValue::Bool(a >= b))
                }
                _ => Err("unsupported binary operation in property evaluator".to_string()),
            }
        }
        CheckedExprKind::Between {
            value,
            low,
            high,
            negated,
        } => {
            let PropValue::Int(v) = eval_expr(program, value, env, depth)? else {
                return Err("'between' expects Integer".to_string());
            };
            let PropValue::Int(lo) = eval_expr(program, low, env, depth)? else {
                return Err("'between' bound expects Integer".to_string());
            };
            let PropValue::Int(hi) = eval_expr(program, high, env, depth)? else {
                return Err("'between' bound expects Integer".to_string());
            };
            let inside = v >= lo && v <= hi;
            Ok(PropValue::Bool(if *negated { !inside } else { inside }))
        }
        CheckedExprKind::Clamp { value, low, high } => {
            let PropValue::Int(v) = eval_expr(program, value, env, depth)? else {
                return Err("'clamp' expects Integer".to_string());
            };
            let PropValue::Int(lo) = eval_expr(program, low, env, depth)? else {
                return Err("'clamp' bound expects Integer".to_string());
            };
            let PropValue::Int(hi) = eval_expr(program, high, env, depth)? else {
                return Err("'clamp' bound expects Integer".to_string());
            };
            if lo > hi {
                return Err("clamp lower bound exceeds upper bound".into());
            }
            Ok(PropValue::Int(v.clamp(lo, hi)))
        }
        CheckedExprKind::Percent {
            value,
            rate,
            subtract,
        } => {
            let PropValue::Int(v) = eval_expr(program, value, env, depth)? else {
                return Err("percent expects Integer".to_string());
            };
            let PropValue::Int(r) = eval_expr(program, rate, env, depth)? else {
                return Err("percent rate expects Integer".to_string());
            };
            let factor = if *subtract {
                100i128 - r as i128
            } else {
                100i128 + r as i128
            };
            let res = (v as i128 * factor + 50).div_euclid(100) as i64;
            Ok(PropValue::Int(res))
        }
        CheckedExprKind::IfExpr {
            condition,
            then_expr,
            else_expr,
        } => {
            if eval_expr(program, condition, env, depth)? == PropValue::Bool(true) {
                eval_expr(program, then_expr, env, depth)
            } else {
                eval_expr(program, else_expr, env, depth)
            }
        }
        CheckedExprKind::StateCheck { expr: inner, check } => {
            let v = eval_expr(program, inner, env, depth)?;
            let b = match check {
                StateCheckKind::IsOk => matches!(v, PropValue::Ok(_)),
                StateCheckKind::IsError => matches!(v, PropValue::Err(_)),
                StateCheckKind::IsSome => matches!(v, PropValue::Some(_)),
                StateCheckKind::IsNone => matches!(v, PropValue::None),
            };
            Ok(PropValue::Bool(b))
        }
        CheckedExprKind::Call { callee, args } => {
            let mut arg_vals = Vec::with_capacity(args.len());
            for a in args {
                arg_vals.push(eval_expr(program, a, env, depth)?);
            }
            match callee {
                CallTarget::Builtin(BuiltinFunc::Contains) => match arg_vals.as_slice() {
                    [PropValue::Text(s), PropValue::Text(part)] => {
                        Ok(PropValue::Bool(s.contains(part)))
                    }
                    [PropValue::List(xs), item] => Ok(PropValue::Bool(xs.contains(item))),
                    _ => Err("contains expects Text or List".into()),
                },
                CallTarget::Builtin(BuiltinFunc::ToText) => {
                    Ok(PropValue::Text(as_text(arg_vals.remove(0))))
                }
                CallTarget::Builtin(BuiltinFunc::Ok) => Ok(PropValue::Ok(Box::new(
                    arg_vals.into_iter().next().unwrap_or(PropValue::Nothing),
                ))),
                CallTarget::Builtin(BuiltinFunc::Error) => Ok(PropValue::Err(Box::new(
                    arg_vals.into_iter().next().unwrap_or(PropValue::Nothing),
                ))),
                CallTarget::Builtin(BuiltinFunc::Some) => Ok(PropValue::Some(Box::new(
                    arg_vals.into_iter().next().unwrap_or(PropValue::Nothing),
                ))),
                CallTarget::ModuleFunc { module_id, name } => {
                    let func = program
                        .modules
                        .get(*module_id)
                        .and_then(|m| m.functions.iter().find(|f| f.name == *name))
                        .ok_or_else(|| format!("function '{}' not found", name))?;
                    let CheckedFunctionBody::Portable(stmts) = &func.body else {
                        return Err(format!(
                            "cannot interpret target-specific function '{}'",
                            name
                        ));
                    };
                    let mut call_env = BTreeMap::new();
                    for ((pname, _), aval) in func.params.iter().zip(arg_vals) {
                        call_env.insert(pname.clone(), aval);
                    }
                    match exec_stmts(program, stmts, &mut call_env, depth + 1)? {
                        ExecSignal::Return(v) => Ok(v),
                        ExecSignal::Continue => Ok(PropValue::Nothing),
                        ExecSignal::AssertionFailed(msg) => Err(msg),
                    }
                }
                _ => Ok(PropValue::Nothing),
            }
        }
        _ => Err("unsupported expression in property evaluator".to_string()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{ast::Target, compile_source};

    fn run(source: &str, replay: Option<String>) -> PropertyVerdict {
        let (_, program) = compile_source("property.clarity", source, &Target::all()).unwrap();
        run_program_properties(
            &program,
            &PropertyRunOptions {
                replay,
                ..Default::default()
            },
        )
        .remove(0)
        .verdict
    }

    fn check_failure(source: &str, expected: PropValue) {
        let PropertyVerdict::Failed {
            shrunk_inputs,
            replay_token,
            detail,
            ..
        } = run(source, None)
        else {
            panic!("expected counterexample");
        };
        assert_eq!(detail, "property assertion evaluated to false");
        assert_eq!(shrunk_inputs["x"], expected);
        assert!(
            matches!(run(source, Some(replay_token)), PropertyVerdict::Failed {
            original_inputs, shrink_steps: 0, .. } if original_inputs == shrunk_inputs)
        );
    }

    #[test]
    fn shrinks_text_and_replays() {
        check_failure(
            r#"property "no z" for (x: Text) { prove not (x contains "z") }"#,
            PropValue::Text("z".into()),
        );
    }

    #[test]
    fn shrinks_list_length_and_elements() {
        check_failure(
            r#"property "short" for (x: List of Integer) { prove size of x < 3 }"#,
            PropValue::List(vec![PropValue::Int(0); 3]),
        );
    }

    #[test]
    fn reduces_sum_and_respects_exclusive_negative_bounds() {
        check_failure(
            r#"property "small sum" for (x: List of Integer) { prove sum of x <= 10 }"#,
            PropValue::List(vec![PropValue::Int(11)]),
        );
        check_failure(
            r#"property "range" for (x: Integer in -1000..-10) { prove false }"#,
            PropValue::Int(-11),
        );
        check_failure(
            r#"property "threshold" for (x: Integer in 0..=1000) { prove x < 50 }"#,
            PropValue::Int(50),
        );
    }

    #[test]
    fn shrinks_optional_integers() {
        check_failure(
            r#"property "none" for (x: optional Integer) { prove x is none }"#,
            PropValue::Some(Box::new(PropValue::Int(0))),
        );
        let mut candidate = None;
        assert!(shrink_value(
            &PropValue::Some(Box::new(PropValue::Text("x".into()))),
            0,
            &mut |v| {
                candidate = Some(v);
                true
            }
        ));
        assert_eq!(candidate, Some(PropValue::None));
    }

    #[test]
    fn nested_and_legacy_replay() {
        let inputs = BTreeMap::from([(
            "a_b".into(),
            PropValue::Record(BTreeMap::from([
                (
                    "items".into(),
                    PropValue::List(vec![
                        PropValue::None,
                        PropValue::Some(Box::new(PropValue::Text("☃;=,()[]{},\0".into()))),
                    ]),
                ),
                ("empty".into(), PropValue::Text(String::new())),
            ])),
        )]);
        let token = encode_replay_token(42, 3, &inputs);
        assert_eq!(decode_replay_token(&token), Some((42, 3, inputs)));
        for separator in [";", ","] {
            let token = format!("clr1_7_4_x=i-4{separator}y=b1");
            assert_eq!(
                decode_replay_token(&token),
                Some((
                    7,
                    4,
                    BTreeMap::from([
                        ("x".into(), PropValue::Int(-4)),
                        ("y".into(), PropValue::Bool(true))
                    ])
                ))
            );
        }
    }

    #[test]
    fn malformed_replay_does_not_run_unrelated_trials() {
        let source = r#"property "valid" for (x: Text) { prove true }"#;
        for data in ["s:0", "s:ff", "[i1,", "some(i1]", "b2", "i1,x=i2"] {
            let verdict = run(source, Some(format!("clr1_7_4_x={data}")));
            assert!(
                matches!(verdict, PropertyVerdict::Failed { detail, .. } if detail.contains("invalid clr1"))
            );
        }
    }

    #[test]
    fn interprets_lists_options_and_text() {
        let verdict = run(
            r#"
record Label { title: Text }
property "values" for (xs: List of Integer, s: Text, n: optional Integer) {
    let label = Label { title: s }
    prove label.title == s
    var copy = xs
    append 31 to copy
    prove size of copy == (size of xs) + 1
    let lastValue = copy[size of xs] or default 0
    prove lastValue == 31
    prove xs[size of xs] is none
    let emptyList = xs is empty
    prove emptyList == ((size of xs) == 0)
    let hasText = s is not empty
    prove hasText == ((size of s) > 0)
    prove size of "☃" == 1
    prove "{s}!" == s + "!"
    let present = some(5) or default 7
    prove present == 5
    prove n is some or ((n or default 7) == 7)
}"#,
            None,
        );
        assert!(
            matches!(verdict, PropertyVerdict::Passed { .. }),
            "{verdict:?}"
        );
    }

    #[test]
    fn generates_and_matches_choice_payloads_and_records() {
        check_failure(
            r#"
record Sample { label: Text }
choice Pick { absent chosen(value: Sample) }
function valid(p: Pick) returns Boolean {
    check p {
        when absent { return true }
        when chosen(value) { return value.label is empty }
    }
}
property "empty labels" for (x: Pick) { prove valid(x) }"#,
            PropValue::Record(BTreeMap::from([
                ("$variant".into(), PropValue::Variant("chosen".into())),
                (
                    "value".into(),
                    PropValue::Record(BTreeMap::from([(
                        "label".into(),
                        PropValue::Text("a".into()),
                    )])),
                ),
            ])),
        );
    }
}
