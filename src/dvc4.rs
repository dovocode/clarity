//! DVC4 (Dovo Verification Core 4): Clarity's zero-dependency, safe-Rust SMT-LIB2 theorem prover.
//!
//! Parses standard SMT-LIB2 scripts (`set-logic`, `declare-const`, `declare-fun`, `define-fun`,
//! `assert`, `push`, `pop`, `check-sat`, `get-model`, `get-value`, `reset`, `exit`) and solves
//! them using the in-process `crate::formal::smt` LIA + Boolean + EUF decision procedure.

use std::collections::BTreeMap;

use crate::formal::smt::{
    Counterexample, CounterexampleValue, Formula, SatResult, SolverMode, Term, VarSort, check_sat,
};

#[derive(Debug, Clone)]
enum SExpr {
    Atom(String),
    List(Vec<SExpr>),
}

#[derive(Debug, Clone)]
struct DefinedFun {
    params: Vec<(String, VarSort)>,
    ret_sort: VarSort,
    body: SExpr,
}

#[derive(Debug, Clone)]
struct ScopeFrame {
    vars: BTreeMap<String, VarSort>,
    defined_funs: BTreeMap<String, DefinedFun>,
    assertions: Vec<Formula>,
}

/// Interactive / scriptable DVC4 SMT-LIB2 session.
#[derive(Debug, Default)]
pub struct Dvc4Session {
    frames: Vec<ScopeFrame>,
    vars: BTreeMap<String, VarSort>,
    defined_funs: BTreeMap<String, DefinedFun>,
    assertions: Vec<Formula>,
    last_sat: Option<SatResult>,
}

impl Dvc4Session {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn run_script(&mut self, script: &str) -> Result<String, String> {
        let sexprs = parse_sexprs(script)?;
        let mut outputs = Vec::new();
        for cmd in sexprs {
            let SExpr::List(items) = cmd else {
                return Err("Expected SMT-LIB2 command list '(...)'".to_string());
            };
            if items.is_empty() {
                continue;
            }
            let SExpr::Atom(head) = &items[0] else {
                return Err("Expected command name at head of list".to_string());
            };
            match head.as_str() {
                "set-logic" | "set-option" | "set-info" => {}
                "declare-const" => {
                    if items.len() != 3 {
                        return Err("declare-const expects 2 arguments: (declare-const name sort)".to_string());
                    }
                    let name = atom_str(&items[1])?;
                    let sort = parse_sort(&items[2])?;
                    self.vars.insert(name.to_string(), sort);
                }
                "declare-fun" => {
                    if items.len() != 4 {
                        return Err("declare-fun expects 3 arguments: (declare-fun name (sorts...) sort)".to_string());
                    }
                    let name = atom_str(&items[1])?;
                    let SExpr::List(arg_sorts) = &items[2] else {
                        return Err("declare-fun expects parameter sort list".to_string());
                    };
                    let ret_sort = parse_sort(&items[3])?;
                    if arg_sorts.is_empty() {
                        self.vars.insert(name.to_string(), ret_sort);
                    }
                }
                "define-fun" => {
                    if items.len() != 5 {
                        return Err("define-fun expects 4 arguments".to_string());
                    }
                    let name = atom_str(&items[1])?.to_string();
                    let SExpr::List(param_list) = &items[2] else {
                        return Err("define-fun expects parameter list".to_string());
                    };
                    let mut params = Vec::new();
                    for p in param_list {
                        let SExpr::List(pair) = p else {
                            return Err("define-fun parameter must be (name sort)".to_string());
                        };
                        if pair.len() != 2 {
                            return Err("define-fun parameter must be (name sort)".to_string());
                        }
                        params.push((atom_str(&pair[0])?.to_string(), parse_sort(&pair[1])?));
                    }
                    let ret_sort = parse_sort(&items[3])?;
                    let body = items[4].clone();
                    self.defined_funs.insert(
                        name,
                        DefinedFun {
                            params,
                            ret_sort,
                            body,
                        },
                    );
                }
                "assert" => {
                    if items.len() != 2 {
                        return Err("assert expects 1 argument".to_string());
                    }
                    let env = BTreeMap::new();
                    let formula = self.lower_formula(&items[1], &env)?;
                    self.assertions.push(formula);
                    self.last_sat = None;
                }
                "push" => {
                    let count = if items.len() >= 2 {
                        atom_str(&items[1])?.parse::<usize>().unwrap_or(1)
                    } else {
                        1
                    };
                    for _ in 0..count {
                        self.frames.push(ScopeFrame {
                            vars: self.vars.clone(),
                            defined_funs: self.defined_funs.clone(),
                            assertions: self.assertions.clone(),
                        });
                    }
                }
                "pop" => {
                    let count = if items.len() >= 2 {
                        atom_str(&items[1])?.parse::<usize>().unwrap_or(1)
                    } else {
                        1
                    };
                    for _ in 0..count {
                        let Some(frame) = self.frames.pop() else {
                            return Err("pop on empty assertion stack".to_string());
                        };
                        self.vars = frame.vars;
                        self.defined_funs = frame.defined_funs;
                        self.assertions = frame.assertions;
                        self.last_sat = None;
                    }
                }
                "reset" => {
                    self.frames.clear();
                    self.vars.clear();
                    self.defined_funs.clear();
                    self.assertions.clear();
                    self.last_sat = None;
                }
                "check-sat" => {
                    let conj = if self.assertions.is_empty() {
                        Formula::True
                    } else if self.assertions.len() == 1 {
                        self.assertions[0].clone()
                    } else {
                        Formula::And(self.assertions.clone())
                    };
                    let res = check_sat(&conj, &self.vars, SolverMode::Builtin);
                    match &res {
                        SatResult::Sat(_) => outputs.push("sat".to_string()),
                        SatResult::Unsat => outputs.push("unsat".to_string()),
                        SatResult::Unknown(_) => outputs.push("unknown".to_string()),
                    }
                    self.last_sat = Some(res);
                }
                "get-model" => match &self.last_sat {
                    Some(SatResult::Sat(ce)) => {
                        outputs.push(format_smtlib2_model(ce, &self.vars));
                    }
                    Some(SatResult::Unsat) => {
                        return Err("model is not available after unsat".to_string());
                    }
                    _ => {
                        return Err("model is not available (run check-sat first)".to_string());
                    }
                },
                "get-value" => {
                    let Some(SatResult::Sat(ce)) = &self.last_sat else {
                        return Err("get-value requires a prior sat result".to_string());
                    };
                    if items.len() != 2 {
                        return Err("get-value expects a list of terms".to_string());
                    }
                    let SExpr::List(targets) = &items[1] else {
                        return Err("get-value expects a list of terms".to_string());
                    };
                    let mut pairs = Vec::new();
                    let empty_env = BTreeMap::new();
                    for t in targets {
                        let rendered = format_sexpr(t);
                        let val = match t {
                            SExpr::Atom(name) => ce
                                .values
                                .get(name)
                                .map(format_smtlib2_val)
                                .unwrap_or_else(|| match self.vars.get(name) {
                                    Some(VarSort::Bool) => "false".to_string(),
                                    _ => "0".to_string(),
                                }),
                            SExpr::List(_) => {
                                if self.is_bool_sexpr(t, &empty_env) {
                                    let f = self.lower_formula(t, &empty_env)?;
                                    if eval_formula_in_model(&f, ce, &self.vars) {
                                        "true".to_string()
                                    } else {
                                        "false".to_string()
                                    }
                                } else {
                                    let term = self.lower_term(t, &empty_env)?;
                                    let n = eval_term_in_model(&term, ce, &self.vars)?;
                                    format_smtlib2_val(&CounterexampleValue::Int(n))
                                }
                            }
                        };
                        pairs.push(format!("({} {})", rendered, val));
                    }
                    outputs.push(format!("({})", pairs.join(" ")));
                }
                "echo" => {
                    if items.len() == 2 {
                        let s = atom_str(&items[1])?;
                        outputs.push(s.trim_matches('"').to_string());
                    }
                }
                "exit" => break,
                other => {
                    return Err(format!("Unsupported SMT-LIB2 command '{}'", other));
                }
            }
        }
        Ok(outputs.join("\n"))
    }

    fn lower_formula(
        &self,
        expr: &SExpr,
        env: &BTreeMap<String, BoundVal>,
    ) -> Result<Formula, String> {
        match expr {
            SExpr::Atom(a) => match a.as_str() {
                "true" => Ok(Formula::True),
                "false" => Ok(Formula::False),
                name => {
                    if let Some(BoundVal::Form(f)) = env.get(name) {
                        return Ok(f.clone());
                    }
                    if let Some(df) = self.defined_funs.get(name)
                        && df.params.is_empty()
                        && df.ret_sort == VarSort::Bool
                    {
                        return self.lower_formula(&df.body, env);
                    }
                    Ok(Formula::BoolVar(name.to_string()))
                }
            },
            SExpr::List(items) => {
                if items.is_empty() {
                    return Err("Empty S-expression where formula expected".to_string());
                }
                let head = atom_str(&items[0])?;
                match head {
                    "let" => self.lower_let_formula(items, env),
                    "not" => {
                        if items.len() != 2 {
                            return Err("'not' expects 1 argument".to_string());
                        }
                        Ok(Formula::Not(Box::new(self.lower_formula(&items[1], env)?)))
                    }
                    "and" => {
                        let mut parts = Vec::new();
                        for it in &items[1..] {
                            parts.push(self.lower_formula(it, env)?);
                        }
                        Ok(Formula::And(parts))
                    }
                    "or" => {
                        let mut parts = Vec::new();
                        for it in &items[1..] {
                            parts.push(self.lower_formula(it, env)?);
                        }
                        Ok(Formula::Or(parts))
                    }
                    "=>" => {
                        if items.len() < 3 {
                            return Err("'=>' expects at least 2 arguments".to_string());
                        }
                        let mut acc = self.lower_formula(items.last().unwrap(), env)?;
                        for it in items[1..items.len() - 1].iter().rev() {
                            let lhs = self.lower_formula(it, env)?;
                            acc = Formula::Implies(Box::new(lhs), Box::new(acc));
                        }
                        Ok(acc)
                    }
                    "ite" => {
                        if items.len() != 4 {
                            return Err("'ite' expects 3 arguments".to_string());
                        }
                        let c = self.lower_formula(&items[1], env)?;
                        let t = self.lower_formula(&items[2], env)?;
                        let e = self.lower_formula(&items[3], env)?;
                        Ok(Formula::Or(vec![
                            Formula::And(vec![c.clone(), t]),
                            Formula::And(vec![Formula::Not(Box::new(c)), e]),
                        ]))
                    }
                    "=" => {
                        if items.len() != 3 {
                            return Err("'=' expects 2 arguments".to_string());
                        }
                        if self.is_bool_sexpr(&items[1], env) || self.is_bool_sexpr(&items[2], env) {
                            let a = self.lower_formula(&items[1], env)?;
                            let b = self.lower_formula(&items[2], env)?;
                            Ok(Formula::Iff(Box::new(a), Box::new(b)))
                        } else {
                            let a = self.lower_term(&items[1], env)?;
                            let b = self.lower_term(&items[2], env)?;
                            Ok(Formula::Eq(a, b))
                        }
                    }
                    "distinct" => {
                        if items.len() < 3 {
                            return Err("'distinct' expects at least 2 arguments".to_string());
                        }
                        let mut clauses = Vec::new();
                        let terms: Result<Vec<_>, _> =
                            items[1..].iter().map(|i| self.lower_term(i, env)).collect();
                        let terms = terms?;
                        for i in 0..terms.len() {
                            for j in (i + 1)..terms.len() {
                                clauses.push(Formula::Neq(terms[i].clone(), terms[j].clone()));
                            }
                        }
                        Ok(Formula::And(clauses))
                    }
                    "<" | "<=" | ">" | ">=" => {
                        if items.len() < 3 {
                            return Err(format!("'{}' expects at least 2 arguments", head));
                        }
                        let terms: Result<Vec<_>, _> =
                            items[1..].iter().map(|i| self.lower_term(i, env)).collect();
                        let terms = terms?;
                        let mut parts = Vec::new();
                        for pair in terms.windows(2) {
                            let f = match head {
                                "<" => Formula::Lt(pair[0].clone(), pair[1].clone()),
                                "<=" => Formula::Lte(pair[0].clone(), pair[1].clone()),
                                ">" => Formula::Gt(pair[0].clone(), pair[1].clone()),
                                _ => Formula::Gte(pair[0].clone(), pair[1].clone()),
                            };
                            parts.push(f);
                        }
                        if parts.len() == 1 {
                            Ok(parts.pop().unwrap())
                        } else {
                            Ok(Formula::And(parts))
                        }
                    }
                    other => {
                        if let Some(df) = self.defined_funs.get(other)
                            && df.ret_sort == VarSort::Bool
                        {
                            let bound = self.bind_defined_fun(df, &items[1..], env)?;
                            return self.lower_formula(&df.body, &bound);
                        }
                        Err(format!("Unsupported boolean operator '{}'", other))
                    }
                }
            }
        }
    }

    fn lower_term(&self, expr: &SExpr, env: &BTreeMap<String, BoundVal>) -> Result<Term, String> {
        match expr {
            SExpr::Atom(a) => {
                if let Ok(n) = a.parse::<i128>() {
                    return Ok(Term::IntConst(n));
                }
                if let Some(BoundVal::Int(t)) = env.get(a) {
                    return Ok(t.clone());
                }
                if let Some(df) = self.defined_funs.get(a)
                    && df.params.is_empty()
                    && matches!(df.ret_sort, VarSort::Int | VarSort::Array)
                {
                    return self.lower_term(&df.body, env);
                }
                Ok(Term::Var(a.clone()))
            }
            SExpr::List(items) => {
                if items.is_empty() {
                    return Err("Empty S-expression where term expected".to_string());
                }
                let head = atom_str(&items[0])?;
                match head {
                    "let" => self.lower_let_term(items, env),
                    "+" => {
                        let mut iter = items[1..].iter();
                        let first = iter
                            .next()
                            .ok_or_else(|| "'+' expects at least 1 argument".to_string())?;
                        let mut acc = self.lower_term(first, env)?;
                        for it in iter {
                            acc = Term::Add(Box::new(acc), Box::new(self.lower_term(it, env)?));
                        }
                        Ok(acc)
                    }
                    "-" => {
                        if items.len() == 2 {
                            let inner = self.lower_term(&items[1], env)?;
                            match inner {
                                Term::IntConst(n) => Ok(Term::IntConst(-n)),
                                other => Ok(Term::Neg(Box::new(other))),
                            }
                        } else if items.len() >= 3 {
                            let mut acc = self.lower_term(&items[1], env)?;
                            for it in &items[2..] {
                                acc = Term::Sub(Box::new(acc), Box::new(self.lower_term(it, env)?));
                            }
                            Ok(acc)
                        } else {
                            Err("'-' expects at least 1 argument".to_string())
                        }
                    }
                    "*" => {
                        let mut iter = items[1..].iter();
                        let first = iter
                            .next()
                            .ok_or_else(|| "'*' expects at least 1 argument".to_string())?;
                        let mut acc = self.lower_term(first, env)?;
                        for it in iter {
                            acc = Term::Mul(Box::new(acc), Box::new(self.lower_term(it, env)?));
                        }
                        Ok(acc)
                    }
                    "div" => {
                        if items.len() != 3 {
                            return Err("'div' expects 2 arguments".to_string());
                        }
                        let a = self.lower_term(&items[1], env)?;
                        let b = self.lower_term(&items[2], env)?;
                        // SMT-LIB2 `div` is Euclidean division (non-negative remainder), whereas
                        // `Term::Div` / `Term::Mod` truncate toward zero.
                        let q = Term::Div(Box::new(a.clone()), Box::new(b.clone()));
                        let r = Term::Mod(Box::new(a), Box::new(b.clone()));
                        let adjusted = Term::Ite(
                            Box::new(Formula::Gt(b, Term::IntConst(0))),
                            Box::new(Term::Sub(Box::new(q.clone()), Box::new(Term::IntConst(1)))),
                            Box::new(Term::Add(Box::new(q.clone()), Box::new(Term::IntConst(1)))),
                        );
                        Ok(Term::Ite(
                            Box::new(Formula::Lt(r, Term::IntConst(0))),
                            Box::new(adjusted),
                            Box::new(q),
                        ))
                    }
                    "mod" => {
                        if items.len() != 3 {
                            return Err("'mod' expects 2 arguments".to_string());
                        }
                        let a = self.lower_term(&items[1], env)?;
                        let b = self.lower_term(&items[2], env)?;
                        // SMT-LIB2 `mod` is Euclidean remainder (always >= 0).
                        let r = Term::Mod(Box::new(a), Box::new(b.clone()));
                        let adjusted = Term::Ite(
                            Box::new(Formula::Gt(b.clone(), Term::IntConst(0))),
                            Box::new(Term::Add(Box::new(r.clone()), Box::new(b.clone()))),
                            Box::new(Term::Sub(Box::new(r.clone()), Box::new(b))),
                        );
                        Ok(Term::Ite(
                            Box::new(Formula::Lt(r.clone(), Term::IntConst(0))),
                            Box::new(adjusted),
                            Box::new(r),
                        ))
                    }
                    "abs" => {
                        if items.len() != 2 {
                            return Err("'abs' expects 1 argument".to_string());
                        }
                        let x = self.lower_term(&items[1], env)?;
                        Ok(Term::Ite(
                            Box::new(Formula::Lt(x.clone(), Term::IntConst(0))),
                            Box::new(Term::Neg(Box::new(x.clone()))),
                            Box::new(x),
                        ))
                    }
                    "ite" => {
                        if items.len() != 4 {
                            return Err("'ite' expects 3 arguments".to_string());
                        }
                        let c = self.lower_formula(&items[1], env)?;
                        let t = self.lower_term(&items[2], env)?;
                        let e = self.lower_term(&items[3], env)?;
                        Ok(Term::Ite(Box::new(c), Box::new(t), Box::new(e)))
                    }
                    "select" => {
                        if items.len() != 3 {
                            return Err("'select' expects 2 arguments".to_string());
                        }
                        let arr = self.lower_term(&items[1], env)?;
                        let idx = self.lower_term(&items[2], env)?;
                        Ok(Term::Select(Box::new(arr), Box::new(idx)))
                    }
                    "store" => {
                        if items.len() != 4 {
                            return Err("'store' expects 3 arguments".to_string());
                        }
                        let arr = self.lower_term(&items[1], env)?;
                        let idx = self.lower_term(&items[2], env)?;
                        let val = self.lower_term(&items[3], env)?;
                        Ok(Term::Store(Box::new(arr), Box::new(idx), Box::new(val)))
                    }
                    "clarity_len" => {
                        if items.len() != 2 {
                            return Err("'clarity_len' expects 1 argument".to_string());
                        }
                        let arr = self.lower_term(&items[1], env)?;
                        Ok(Term::Len(Box::new(arr)))
                    }
                    other => {
                        if let Some(df) = self.defined_funs.get(other)
                            && matches!(df.ret_sort, VarSort::Int | VarSort::Array)
                        {
                            let bound = self.bind_defined_fun(df, &items[1..], env)?;
                            return self.lower_term(&df.body, &bound);
                        }
                        let args: Result<Vec<_>, _> =
                            items[1..].iter().map(|i| self.lower_term(i, env)).collect();
                        Ok(Term::App(other.to_string(), args?))
                    }
                }
            }
        }
    }

    fn bind_defined_fun(
        &self,
        df: &DefinedFun,
        args: &[SExpr],
        env: &BTreeMap<String, BoundVal>,
    ) -> Result<BTreeMap<String, BoundVal>, String> {
        if args.len() != df.params.len() {
            return Err(format!(
                "Function expects {} argument(s), got {}",
                df.params.len(),
                args.len()
            ));
        }
        let mut next = env.clone();
        for ((pname, sort), arg) in df.params.iter().zip(args) {
            let v = match sort {
                VarSort::Int | VarSort::Array => BoundVal::Int(self.lower_term(arg, env)?),
                VarSort::Bool => BoundVal::Form(self.lower_formula(arg, env)?),
            };
            next.insert(pname.clone(), v);
        }
        Ok(next)
    }

    fn lower_let_env(
        &self,
        bindings: &SExpr,
        env: &BTreeMap<String, BoundVal>,
    ) -> Result<BTreeMap<String, BoundVal>, String> {
        let SExpr::List(pairs) = bindings else {
            return Err("'let' expects a binding list".to_string());
        };
        let mut next = env.clone();
        for pair in pairs {
            let SExpr::List(kv) = pair else {
                return Err("'let' binding must be (name expr)".to_string());
            };
            if kv.len() != 2 {
                return Err("'let' binding must be (name expr)".to_string());
            }
            let name = atom_str(&kv[0])?.to_string();
            let val = if self.is_bool_sexpr(&kv[1], env) {
                BoundVal::Form(self.lower_formula(&kv[1], env)?)
            } else {
                BoundVal::Int(self.lower_term(&kv[1], env)?)
            };
            next.insert(name, val);
        }
        Ok(next)
    }

    fn lower_let_formula(
        &self,
        items: &[SExpr],
        env: &BTreeMap<String, BoundVal>,
    ) -> Result<Formula, String> {
        if items.len() != 3 {
            return Err("'let' expects 2 arguments".to_string());
        }
        let next = self.lower_let_env(&items[1], env)?;
        self.lower_formula(&items[2], &next)
    }

    fn lower_let_term(
        &self,
        items: &[SExpr],
        env: &BTreeMap<String, BoundVal>,
    ) -> Result<Term, String> {
        if items.len() != 3 {
            return Err("'let' expects 2 arguments".to_string());
        }
        let next = self.lower_let_env(&items[1], env)?;
        self.lower_term(&items[2], &next)
    }

    fn is_bool_sexpr(&self, expr: &SExpr, env: &BTreeMap<String, BoundVal>) -> bool {
        match expr {
            SExpr::Atom(a) => {
                matches!(a.as_str(), "true" | "false")
                    || matches!(env.get(a), Some(BoundVal::Form(_)))
                    || self.vars.get(a) == Some(&VarSort::Bool)
                    || self
                        .defined_funs
                        .get(a)
                        .is_some_and(|d| d.ret_sort == VarSort::Bool)
            }
            SExpr::List(items) => items.first().and_then(|x| atom_str(x).ok()).is_some_and(|h| {
                matches!(
                    h,
                    "not" | "and" | "or" | "=>" | "=" | "distinct" | "<" | "<=" | ">" | ">="
                ) || self
                    .defined_funs
                    .get(h)
                    .is_some_and(|d| d.ret_sort == VarSort::Bool)
            }),
        }
    }
}

#[derive(Debug, Clone)]
enum BoundVal {
    Int(Term),
    Form(Formula),
}

fn atom_str(expr: &SExpr) -> Result<&str, String> {
    match expr {
        SExpr::Atom(s) => Ok(s.as_str()),
        SExpr::List(_) => Err("Expected atom, found list".to_string()),
    }
}

fn parse_sort(expr: &SExpr) -> Result<VarSort, String> {
    match expr {
        SExpr::Atom(s) => match s.as_str() {
            "Int" => Ok(VarSort::Int),
            "Bool" => Ok(VarSort::Bool),
            other => Err(format!(
                "Unsupported SMT-LIB2 sort '{}' (dvc4 supports Int, Bool, and (Array Int Int))",
                other
            )),
        },
        SExpr::List(items)
            if items.len() == 3
                && atom_str(&items[0]).ok() == Some("Array")
                && atom_str(&items[1]).ok() == Some("Int")
                && atom_str(&items[2]).ok() == Some("Int") =>
        {
            Ok(VarSort::Array)
        }
        other => Err(format!(
            "Unsupported SMT-LIB2 sort '{}' (dvc4 supports Int, Bool, and (Array Int Int))",
            format_sexpr(other)
        )),
    }
}

fn format_smtlib2_val(v: &CounterexampleValue) -> String {
    match v {
        CounterexampleValue::Int(n) if *n < 0 => format!("(- {})", n.unsigned_abs()),
        CounterexampleValue::Int(n) => n.to_string(),
        CounterexampleValue::Bool(b) => b.to_string(),
    }
}

fn format_smtlib2_model(ce: &Counterexample, vars: &BTreeMap<String, VarSort>) -> String {
    let mut lines = vec!["(".to_string()];
    let mut emitted = std::collections::BTreeSet::new();
    for (name, val) in &ce.values {
        let sort = match val {
            CounterexampleValue::Int(_) => "Int",
            CounterexampleValue::Bool(_) => "Bool",
        };
        lines.push(format!(
            "  (define-fun {} () {} {})",
            name,
            sort,
            format_smtlib2_val(val)
        ));
        emitted.insert(name.clone());
    }
    for (name, sort) in vars {
        if emitted.contains(name) {
            continue;
        }
        let (s, def) = match sort {
            VarSort::Int => ("Int", "0"),
            VarSort::Bool => ("Bool", "false"),
            VarSort::Array => ("(Array Int Int)", "((as const (Array Int Int)) 0)"),
        };
        lines.push(format!("  (define-fun {} () {} {})", name, s, def));
    }
    lines.push(")".to_string());
    lines.join("\n")
}

fn parse_sexprs(input: &str) -> Result<Vec<SExpr>, String> {
    let tokens = tokenize_sexprs(input)?;
    let mut pos = 0;
    let mut out = Vec::new();
    while pos < tokens.len() {
        out.push(parse_one_sexpr(&tokens, &mut pos)?);
    }
    Ok(out)
}

fn parse_one_sexpr(tokens: &[String], pos: &mut usize) -> Result<SExpr, String> {
    let tok = tokens
        .get(*pos)
        .ok_or_else(|| "Unexpected end of SMT-LIB2 input".to_string())?;
    *pos += 1;
    if tok == "(" {
        let mut items = Vec::new();
        while let Some(next) = tokens.get(*pos) {
            if next == ")" {
                *pos += 1;
                return Ok(SExpr::List(items));
            }
            items.push(parse_one_sexpr(tokens, pos)?);
        }
        Err("Unclosed '(' in SMT-LIB2 input".to_string())
    } else if tok == ")" {
        Err("Unexpected ')' in SMT-LIB2 input".to_string())
    } else {
        Ok(SExpr::Atom(tok.clone()))
    }
}

fn tokenize_sexprs(input: &str) -> Result<Vec<String>, String> {
    let mut tokens = Vec::new();
    let chars: Vec<char> = input.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        if c == ';' {
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
            continue;
        }
        if c == '(' || c == ')' {
            tokens.push(c.to_string());
            i += 1;
            continue;
        }
        if c == '"' {
            let mut s = String::from("\"");
            i += 1;
            while i < chars.len() {
                if chars[i] == '"' {
                    if i + 1 < chars.len() && chars[i + 1] == '"' {
                        s.push('"');
                        i += 2;
                    } else {
                        s.push('"');
                        i += 1;
                        break;
                    }
                } else {
                    s.push(chars[i]);
                    i += 1;
                }
            }
            tokens.push(s);
            continue;
        }
        if c == '|' {
            let mut s = String::new();
            i += 1;
            while i < chars.len() && chars[i] != '|' {
                s.push(chars[i]);
                i += 1;
            }
            if i >= chars.len() {
                return Err("Unclosed quoted symbol '|...|' in SMT-LIB2 input".to_string());
            }
            i += 1;
            tokens.push(s);
            continue;
        }
        let mut atom = String::new();
        while i < chars.len()
            && !chars[i].is_whitespace()
            && chars[i] != '('
            && chars[i] != ')'
            && chars[i] != ';'
        {
            atom.push(chars[i]);
            i += 1;
        }
        tokens.push(atom);
    }
    Ok(tokens)
}

fn format_sexpr(expr: &SExpr) -> String {
    match expr {
        SExpr::Atom(s) => s.clone(),
        SExpr::List(items) => {
            let parts: Vec<String> = items.iter().map(format_sexpr).collect();
            format!("({})", parts.join(" "))
        }
    }
}

fn render_term_key(term: &Term) -> String {
    match term {
        Term::IntConst(n) => n.to_string(),
        Term::Var(name) => name.clone(),
        Term::Neg(inner) => format!("-({})", render_term_key(inner)),
        Term::Add(a, b) => format!("({} + {})", render_term_key(a), render_term_key(b)),
        Term::Sub(a, b) => format!("({} - {})", render_term_key(a), render_term_key(b)),
        Term::Mul(a, b) => format!("({} * {})", render_term_key(a), render_term_key(b)),
        Term::Div(a, b) => format!("({} / {})", render_term_key(a), render_term_key(b)),
        Term::Mod(a, b) => format!("({} % {})", render_term_key(a), render_term_key(b)),
        Term::Ite(_, t, e) => format!("ite({}, {})", render_term_key(t), render_term_key(e)),
        Term::Clamp { value, low, high } => format!(
            "clamp({}, {}, {})",
            render_term_key(value),
            render_term_key(low),
            render_term_key(high)
        ),
        Term::PercentRound {
            value,
            rate,
            subtract,
        } => format!(
            "percent_round({}, {}, {})",
            render_term_key(value),
            render_term_key(rate),
            subtract
        ),
        Term::App(name, args) => {
            let rendered: Vec<String> = args.iter().map(render_term_key).collect();
            format!("{}({})", name, rendered.join(", "))
        }
        Term::Select(arr, idx) => {
            format!("select({}, {})", render_term_key(arr), render_term_key(idx))
        }
        Term::Store(arr, idx, val) => format!(
            "store({}, {}, {})",
            render_term_key(arr),
            render_term_key(idx),
            render_term_key(val)
        ),
        Term::Len(arr) => format!("len({})", render_term_key(arr)),
    }
}

fn eval_term_in_model(
    term: &Term,
    ce: &Counterexample,
    vars: &BTreeMap<String, VarSort>,
) -> Result<i128, String> {
    match term {
        Term::IntConst(n) => Ok(*n),
        Term::Var(name) => match ce.values.get(name) {
            Some(CounterexampleValue::Int(n)) => Ok(*n),
            Some(CounterexampleValue::Bool(b)) => Ok(if *b { 1 } else { 0 }),
            None => Ok(0),
        },
        Term::Neg(inner) => Ok(-eval_term_in_model(inner, ce, vars)?),
        Term::Add(a, b) => Ok(eval_term_in_model(a, ce, vars)? + eval_term_in_model(b, ce, vars)?),
        Term::Sub(a, b) => Ok(eval_term_in_model(a, ce, vars)? - eval_term_in_model(b, ce, vars)?),
        Term::Mul(a, b) => Ok(eval_term_in_model(a, ce, vars)? * eval_term_in_model(b, ce, vars)?),
        Term::Div(a, b) => {
            let av = eval_term_in_model(a, ce, vars)?;
            let bv = eval_term_in_model(b, ce, vars)?;
            if bv == 0 {
                return Err("Division by zero while evaluating get-value term".to_string());
            }
            Ok(av / bv)
        }
        Term::Mod(a, b) => {
            let av = eval_term_in_model(a, ce, vars)?;
            let bv = eval_term_in_model(b, ce, vars)?;
            if bv == 0 {
                return Err("Modulo by zero while evaluating get-value term".to_string());
            }
            Ok(av % bv)
        }
        Term::Ite(c, t, e) => {
            if eval_formula_in_model(c, ce, vars) {
                eval_term_in_model(t, ce, vars)
            } else {
                eval_term_in_model(e, ce, vars)
            }
        }
        Term::Clamp { value, low, high } => {
            let v = eval_term_in_model(value, ce, vars)?;
            let lo = eval_term_in_model(low, ce, vars)?;
            let hi = eval_term_in_model(high, ce, vars)?;
            Ok(v.max(lo).min(hi))
        }
        Term::PercentRound {
            value,
            rate,
            subtract,
        } => {
            let v = eval_term_in_model(value, ce, vars)?;
            let r = eval_term_in_model(rate, ce, vars)?;
            let factor = if *subtract { 100 - r } else { 100 + r };
            Ok((v * factor + 50).div_euclid(100))
        }
        Term::App(name, args) => {
            let key = render_term_key(term);
            if let Some(CounterexampleValue::Int(n)) = ce.values.get(&key) {
                return Ok(*n);
            }
            let arg_vals: Result<Vec<String>, String> = args
                .iter()
                .map(|a| eval_term_in_model(a, ce, vars).map(|n| n.to_string()))
                .collect();
            let val_key = format!("{}({})", name, arg_vals?.join(", "));
            if let Some(CounterexampleValue::Int(n)) = ce.values.get(&val_key) {
                return Ok(*n);
            }
            Ok(0)
        }
        Term::Select(arr, idx) => {
            let iv = eval_term_in_model(idx, ce, vars)?;
            eval_select_in_model(arr, iv, ce, vars)
        }
        Term::Len(arr) => eval_len_in_model(arr, ce, vars),
        Term::Store(_, _, _) => Err("Cannot evaluate array term as an integer".to_string()),
    }
}

fn eval_select_in_model(
    arr: &Term,
    idx_val: i128,
    ce: &Counterexample,
    vars: &BTreeMap<String, VarSort>,
) -> Result<i128, String> {
    match arr {
        Term::Store(base, si, sv) => {
            if eval_term_in_model(si, ce, vars)? == idx_val {
                eval_term_in_model(sv, ce, vars)
            } else {
                eval_select_in_model(base, idx_val, ce, vars)
            }
        }
        Term::Ite(c, a1, a2) => {
            if eval_formula_in_model(c, ce, vars) {
                eval_select_in_model(a1, idx_val, ce, vars)
            } else {
                eval_select_in_model(a2, idx_val, ce, vars)
            }
        }
        Term::Var(name) => {
            let key = format!("select({}, {})", name, idx_val);
            match ce.values.get(&key) {
                Some(CounterexampleValue::Int(n)) => Ok(*n),
                _ => Ok(0),
            }
        }
        _ => Ok(0),
    }
}

fn eval_len_in_model(
    arr: &Term,
    ce: &Counterexample,
    vars: &BTreeMap<String, VarSort>,
) -> Result<i128, String> {
    match arr {
        Term::Store(base, _, _) => eval_len_in_model(base, ce, vars),
        Term::Ite(c, a1, a2) => {
            if eval_formula_in_model(c, ce, vars) {
                eval_len_in_model(a1, ce, vars)
            } else {
                eval_len_in_model(a2, ce, vars)
            }
        }
        Term::Var(name) => {
            let key = format!("len({})", name);
            match ce.values.get(&key) {
                Some(CounterexampleValue::Int(n)) => Ok(*n),
                _ => Ok(0),
            }
        }
        _ => Ok(0),
    }
}

fn eval_formula_in_model(
    formula: &Formula,
    ce: &Counterexample,
    vars: &BTreeMap<String, VarSort>,
) -> bool {
    match formula {
        Formula::True => true,
        Formula::False => false,
        Formula::BoolVar(name) => match ce.values.get(name) {
            Some(CounterexampleValue::Bool(b)) => *b,
            Some(CounterexampleValue::Int(n)) => *n != 0,
            None => false,
        },
        Formula::Eq(a, b) => eval_term_in_model(a, ce, vars) == eval_term_in_model(b, ce, vars),
        Formula::Neq(a, b) => eval_term_in_model(a, ce, vars) != eval_term_in_model(b, ce, vars),
        Formula::Lt(a, b) => match (eval_term_in_model(a, ce, vars), eval_term_in_model(b, ce, vars)) {
            (Ok(x), Ok(y)) => x < y,
            _ => false,
        },
        Formula::Lte(a, b) => match (eval_term_in_model(a, ce, vars), eval_term_in_model(b, ce, vars)) {
            (Ok(x), Ok(y)) => x <= y,
            _ => false,
        },
        Formula::Gt(a, b) => match (eval_term_in_model(a, ce, vars), eval_term_in_model(b, ce, vars)) {
            (Ok(x), Ok(y)) => x > y,
            _ => false,
        },
        Formula::Gte(a, b) => match (eval_term_in_model(a, ce, vars), eval_term_in_model(b, ce, vars)) {
            (Ok(x), Ok(y)) => x >= y,
            _ => false,
        },
        Formula::Not(inner) => !eval_formula_in_model(inner, ce, vars),
        Formula::And(parts) => parts.iter().all(|p| eval_formula_in_model(p, ce, vars)),
        Formula::Or(parts) => parts.iter().any(|p| eval_formula_in_model(p, ce, vars)),
        Formula::Implies(a, b) => {
            !eval_formula_in_model(a, ce, vars) || eval_formula_in_model(b, ce, vars)
        }
        Formula::Iff(a, b) => {
            eval_formula_in_model(a, ce, vars) == eval_formula_in_model(b, ce, vars)
        }
    }
}

/// Convenience helper for running an SMT-LIB2 script through DVC4.
pub fn run_smtlib2(script: &str) -> Result<String, String> {
    let mut session = Dvc4Session::new();
    session.run_script(script)
}
