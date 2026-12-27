//! `dvc4` (Dovo Verification Core 4): a zero-dependency satisfiability solver for linear integer
//! arithmetic, booleans, equality, uninterpreted functions, arrays, and bounded nonlinear products.
//!
//! The built-in solver is a CDCL(T) search over an exact rational simplex:
//!
//! 1. `Encoder` turns the formula into clauses over boolean literals. An arithmetic literal is always
//!    an integer bound on one theory variable.
//! 2. `Engine` runs clause learning and asserts those bounds in `Theory`, the simplex.
//! 3. `Engine::branch` completes each boolean model with branch and bound, Diophantine elimination,
//!    and product cuts.
//!
//! Two rules keep the answers trustworthy. A model counts only after `evaluate_formula` confirms it on
//! the original formula. Any step that gives up turns a would-be `Unsat` into `Unknown`.
//!
//! An array is a total map from integers to integers plus a length of at least zero. Two arrays are
//! equal when both parts are equal. Reading or writing outside `0..len` is legal here, so callers that
//! need bounds checks must state them.
//!
//! Integers are mathematical integers. Callers that need machine-width behavior must assume bounds.
//! Division by zero has no value: a proof must hold for any result, and a counterexample may not
//! depend on one.

use std::cell::Cell;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt;
use std::io::{Read, Write};
use std::path::Path;
use std::process::{Command, Stdio};
use std::rc::Rc;
use std::time::{Duration, Instant};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VarSort {
    Int,
    Bool,
    /// A list of integers: a cell for every integer index and a length.
    Array,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Term {
    IntConst(i128),
    /// A variable. One of sort `Bool` reads as 1 when true and 0 when false.
    Var(String),
    Neg(Box<Term>),
    Add(Box<Term>, Box<Term>),
    Sub(Box<Term>, Box<Term>),
    Mul(Box<Term>, Box<Term>),
    /// Integer division truncating toward zero, like `/` on integers in Clarity, Rust, and Go.
    Div(Box<Term>, Box<Term>),
    /// Integer remainder with the sign of the dividend, like `%` in Clarity, Rust, and Go.
    Mod(Box<Term>, Box<Term>),
    /// Conditional integer term: if cond then then_t else else_t.
    Ite(Box<Formula>, Box<Term>, Box<Term>),
    /// Clarity `clamp value between low and high`.
    Clamp {
        value: Box<Term>,
        low: Box<Term>,
        high: Box<Term>,
    },
    /// Clarity `value plus/minus rate percent rounded to nearest`, with ties toward +infinity:
    /// `floor((value * (100 +/- rate) + 50) / 100)`.
    PercentRound {
        value: Box<Term>,
        rate: Box<Term>,
        subtract: bool,
    },
    /// Uninterpreted function application (pure helpers, record fields, string lengths).
    App(String, Vec<Term>),
    /// Array/list read: `select(array, index)`.
    Select(Box<Term>, Box<Term>),
    /// Functional array/list update: `store(array, index, value)`. It keeps the length.
    Store(Box<Term>, Box<Term>, Box<Term>),
    /// Non-negative length of an array/list: `len(array) >= 0`.
    Len(Box<Term>),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Formula {
    True,
    False,
    BoolVar(String),
    Eq(Term, Term),
    Neq(Term, Term),
    Lt(Term, Term),
    Lte(Term, Term),
    Gt(Term, Term),
    Gte(Term, Term),
    Not(Box<Formula>),
    And(Vec<Formula>),
    Or(Vec<Formula>),
    Implies(Box<Formula>, Box<Formula>),
    Iff(Box<Formula>, Box<Formula>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CounterexampleValue {
    Int(i128),
    Bool(bool),
}

impl fmt::Display for CounterexampleValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Int(value) => write!(f, "{value}"),
            Self::Bool(value) => write!(f, "{value}"),
        }
    }
}

/// Values for every variable that occurs in the formula. An uninterpreted application appears under
/// its rendered call, such as `length(name)`. An array appears as its length `len(items)` and its
/// cells `select(items, 0)`, always with the value of the index. A length or cell that is missing is 0.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Counterexample {
    pub values: BTreeMap<String, CounterexampleValue>,
}

impl Counterexample {
    /// Renders the values on one line, such as `cents = 1, discount = 101`.
    pub fn format_inline(&self) -> String {
        self.values
            .iter()
            .map(|(name, value)| format!("{name} = {value}"))
            .collect::<Vec<_>>()
            .join(", ")
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SatResult {
    Sat(Counterexample),
    Unsat,
    Unknown(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProofResult {
    Proved,
    Disproved(Counterexample),
    Unknown(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum SolverMode {
    /// Built-in pure-Rust prover `dvc4` only (zero external tools).
    Builtin,
    /// Built-in prover first; if Unknown, fall back to z3 or cvc5 if available on PATH.
    #[default]
    Auto,
    /// Force external Z3 subprocess via SMT-LIB2.
    Z3,
    /// Force external CVC5 subprocess via SMT-LIB2.
    Cvc5,
}

impl SolverMode {
    pub fn parse_name(s: &str) -> Option<Self> {
        match s {
            "dvc4" | "builtin" => Some(Self::Builtin),
            "auto" => Some(Self::Auto),
            "z3" => Some(Self::Z3),
            "cvc5" => Some(Self::Cvc5),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Builtin => "dvc4",
            Self::Auto => "auto",
            Self::Z3 => "z3",
            Self::Cvc5 => "cvc5",
        }
    }
}

/// Checks satisfiability of `formula`. Variables missing from `vars` get their sort from use.
pub fn check_sat(
    formula: &Formula,
    vars: &BTreeMap<String, VarSort>,
    mode: SolverMode,
) -> SatResult {
    let symbols = match Symbols::collect(formula, vars) {
        Ok(symbols) => symbols,
        Err(reason) => return SatResult::Unknown(reason),
    };
    let external = |solver: &str| check_sat_externally(formula, &symbols, solver);
    match mode {
        SolverMode::Builtin => check_sat_builtin(formula, &symbols),
        SolverMode::Auto => match check_sat_builtin(formula, &symbols) {
            SatResult::Unknown(builtin_reason) => match external_solver_available(mode) {
                None => SatResult::Unknown(builtin_reason),
                Some(solver) => match external(solver) {
                    SatResult::Unknown(reason) => {
                        SatResult::Unknown(format!("{builtin_reason}; {reason}"))
                    }
                    decided => decided,
                },
            },
            decided => decided,
        },
        SolverMode::Z3 | SolverMode::Cvc5 => match external_solver_available(mode) {
            None => SatResult::Unknown(format!("{} is not available on PATH", mode.as_str())),
            Some(solver) => external(solver),
        },
    }
}

/// Proves that `assumptions => goal` holds for all variable assignments, by checking that
/// `assumptions /\ !goal` is unsatisfiable.
pub fn prove_valid(
    assumptions: &[Formula],
    goal: &Formula,
    vars: &BTreeMap<String, VarSort>,
    mode: SolverMode,
) -> ProofResult {
    let negated_goal = Formula::Not(Box::new(goal.clone()));
    let query = Formula::And(
        assumptions
            .iter()
            .cloned()
            .chain(std::iter::once(negated_goal))
            .collect(),
    );
    match check_sat(&query, vars, mode) {
        SatResult::Unsat => ProofResult::Proved,
        SatResult::Sat(counterexample) => ProofResult::Disproved(counterexample),
        SatResult::Unknown(reason) => ProofResult::Unknown(reason),
    }
}

// ---------------------------------------------------------------------------
// Variables, applications, and sorts of one query
// ---------------------------------------------------------------------------

enum Node<'a> {
    Formula(&'a Formula),
    Term(&'a Term),
}

/// Visits every formula and term, children before their parent.
fn walk_formula<'a>(formula: &'a Formula, visit: &mut impl FnMut(Node<'a>)) {
    match formula {
        Formula::True | Formula::False | Formula::BoolVar(_) => {}
        Formula::Eq(a, b)
        | Formula::Neq(a, b)
        | Formula::Lt(a, b)
        | Formula::Lte(a, b)
        | Formula::Gt(a, b)
        | Formula::Gte(a, b) => {
            walk_term(a, visit);
            walk_term(b, visit);
        }
        Formula::Not(inner) => walk_formula(inner, visit),
        Formula::And(parts) | Formula::Or(parts) => {
            for part in parts {
                walk_formula(part, visit);
            }
        }
        Formula::Implies(a, b) | Formula::Iff(a, b) => {
            walk_formula(a, visit);
            walk_formula(b, visit);
        }
    }
    visit(Node::Formula(formula));
}

fn walk_term<'a>(term: &'a Term, visit: &mut impl FnMut(Node<'a>)) {
    if let Term::Ite(cond, _, _) = term {
        walk_formula(cond, visit);
    }
    for part in subterms(term) {
        walk_term(part, visit);
    }
    visit(Node::Term(term));
}

/// The direct term operands. The condition of an `Ite` is a formula, so it is not listed.
fn subterms(term: &Term) -> Vec<&Term> {
    match term {
        Term::IntConst(_) | Term::Var(_) => Vec::new(),
        Term::Neg(inner) | Term::Len(inner) => vec![inner],
        Term::Add(a, b)
        | Term::Sub(a, b)
        | Term::Mul(a, b)
        | Term::Div(a, b)
        | Term::Mod(a, b)
        | Term::Ite(_, a, b)
        | Term::Select(a, b) => vec![a, b],
        Term::Clamp {
            value: a,
            low: b,
            high: c,
        }
        | Term::Store(a, b, c) => vec![a, b, c],
        Term::PercentRound { value, rate, .. } => vec![value, rate],
        Term::App(_, args) => args.iter().collect(),
    }
}

fn is_array(term: &Term, is_array_var: &impl Fn(&str) -> bool) -> bool {
    match term {
        Term::Var(name) => is_array_var(name),
        Term::Store(..) => true,
        Term::Ite(_, a, b) => is_array(a, is_array_var) || is_array(b, is_array_var),
        _ => false,
    }
}

fn insert_array_vars(term: &Term, arrays: &mut BTreeSet<String>) {
    match term {
        Term::Var(name) => {
            arrays.insert(name.clone());
        }
        Term::Ite(_, a, b) => {
            insert_array_vars(a, arrays);
            insert_array_vars(b, arrays);
        }
        _ => {}
    }
}

/// Finds every array variable. Equality and `Ite` carry the sort from one side to the other.
fn infer_arrays(formula: &Formula, declared: &BTreeMap<String, VarSort>) -> BTreeSet<String> {
    let mut arrays: BTreeSet<String> = declared
        .iter()
        .filter(|(_, sort)| **sort == VarSort::Array)
        .map(|(name, _)| name.clone())
        .collect();
    let mut same_sort = Vec::new();
    walk_formula(formula, &mut |node| match node {
        Node::Term(Term::Select(array, _) | Term::Store(array, _, _) | Term::Len(array)) => {
            insert_array_vars(array, &mut arrays);
        }
        Node::Term(Term::Ite(_, a, b)) => same_sort.push((&**a, &**b)),
        Node::Formula(Formula::Eq(a, b) | Formula::Neq(a, b)) => same_sort.push((a, b)),
        _ => {}
    });
    loop {
        let known = arrays.len();
        for (a, b) in &same_sort {
            let is_array_var = |name: &str| arrays.contains(name);
            if is_array(a, &is_array_var) || is_array(b, &is_array_var) {
                insert_array_vars(a, &mut arrays);
                insert_array_vars(b, &mut arrays);
            }
        }
        if arrays.len() == known {
            return arrays;
        }
    }
}

/// Visits both sides of every equality that must hold whenever `formula` has the value `holds`.
fn visit_required_equalities<'a>(
    formula: &'a Formula,
    holds: bool,
    visit: &mut impl FnMut(&'a Term, &'a Term),
) {
    match (formula, holds) {
        (Formula::Eq(a, b), true) | (Formula::Neq(a, b), false) => visit(a, b),
        (Formula::Not(inner), _) => visit_required_equalities(inner, !holds, visit),
        (Formula::And(parts), true) | (Formula::Or(parts), false) => {
            for part in parts {
                visit_required_equalities(part, holds, visit);
            }
        }
        (Formula::Implies(a, b), false) => {
            visit_required_equalities(a, true, visit);
            visit_required_equalities(b, false, visit);
        }
        _ => {}
    }
}

/// Reads a required `b == store(a, i, v)` as the definition of `b`. No definition depends on itself,
/// so replacing a variable by its definition always ends.
fn define_arrays(formula: &Formula, symbols: &Symbols) -> BTreeMap<String, Term> {
    let mut definitions = BTreeMap::new();
    visit_required_equalities(formula, true, &mut |a, b| {
        if !symbols.is_array(a) {
            return;
        }
        for (variable, value) in [(a, b), (b, a)] {
            if let Term::Var(name) = variable
                && !definitions.contains_key(name)
                && !depends_on(value, name, &definitions)
            {
                definitions.insert(name.clone(), value.clone());
                return;
            }
        }
    });
    definitions
}

fn depends_on(term: &Term, target: &str, definitions: &BTreeMap<String, Term>) -> bool {
    let mut reached: BTreeSet<&str> = BTreeSet::new();
    let mut pending = vec![term];
    while let Some(term) = pending.pop() {
        walk_term(term, &mut |node| {
            if let Node::Term(Term::Var(name)) = node
                && reached.insert(name)
            {
                pending.extend(definitions.get(name));
            }
        });
    }
    reached.contains(target)
}

/// Every unknown a model must assign. `apps` lists nested applications before the outer ones.
#[derive(Debug, Clone, Default)]
struct Symbols {
    declared: BTreeMap<String, VarSort>,
    used: BTreeSet<String>,
    apps: Vec<Term>,
    /// Every `Select` and `Len` term.
    array_reads: Vec<Term>,
    stores: Vec<Term>,
    constants: BTreeSet<i128>,
}

impl Symbols {
    fn collect(formula: &Formula, vars: &BTreeMap<String, VarSort>) -> Result<Self, String> {
        let mut symbols = Self {
            declared: vars.clone(),
            ..Self::default()
        };
        let mut boolean_uses = BTreeSet::new();
        let push_new = |terms: &mut Vec<Term>, term: &Term| {
            if !terms.contains(term) {
                terms.push(term.clone());
            }
        };
        walk_formula(formula, &mut |node| match node {
            Node::Formula(Formula::BoolVar(name)) => {
                symbols.used.insert(name.clone());
                boolean_uses.insert(name.clone());
            }
            Node::Term(Term::Var(name)) => {
                symbols.used.insert(name.clone());
            }
            Node::Term(Term::IntConst(value)) => {
                symbols.constants.insert(*value);
            }
            Node::Term(term @ Term::App(..)) => push_new(&mut symbols.apps, term),
            Node::Term(term @ (Term::Select(..) | Term::Len(_))) => {
                push_new(&mut symbols.array_reads, term);
            }
            Node::Term(term @ Term::Store(..)) => push_new(&mut symbols.stores, term),
            _ => {}
        });
        let array_uses = infer_arrays(formula, vars);
        for name in &symbols.used {
            let is_boolean = boolean_uses.contains(name);
            let is_array = array_uses.contains(name);
            let inferred = match (is_boolean, is_array) {
                (true, _) => VarSort::Bool,
                (false, true) => VarSort::Array,
                (false, false) => VarSort::Int,
            };
            let sort = *symbols.declared.entry(name.clone()).or_insert(inferred);
            let conflicting_use = if is_boolean && sort != VarSort::Bool {
                Some("a boolean")
            } else if is_array && sort != VarSort::Array {
                Some("an array")
            } else {
                None
            };
            if let Some(conflicting_use) = conflicting_use {
                let declared = match sort {
                    VarSort::Int => "an integer",
                    VarSort::Bool => "a boolean",
                    VarSort::Array => "an array",
                };
                return Err(format!(
                    "variable '{name}' is declared as {declared} but used as {conflicting_use}"
                ));
            }
        }
        symbols.check_operand_sorts(formula)?;
        Ok(symbols)
    }

    /// Rejects an array where an integer belongs and the reverse.
    fn check_operand_sorts(&self, formula: &Formula) -> Result<(), String> {
        let is_array = |term: &Term| self.is_array(term);
        let mut misused = None;
        walk_formula(formula, &mut |node| {
            let is_consistent = match node {
                Node::Term(Term::App(..)) => true,
                Node::Term(Term::Ite(_, a, b)) => is_array(a) == is_array(b),
                Node::Formula(Formula::Eq(a, b) | Formula::Neq(a, b)) => is_array(a) == is_array(b),
                Node::Term(term @ (Term::Select(..) | Term::Store(..) | Term::Len(_))) => {
                    let operands = subterms(term);
                    is_array(operands[0]) && !operands[1..].iter().any(|part| is_array(part))
                }
                Node::Term(term) => !subterms(term).into_iter().any(is_array),
                Node::Formula(
                    Formula::Lt(a, b) | Formula::Lte(a, b) | Formula::Gt(a, b) | Formula::Gte(a, b),
                ) => !is_array(a) && !is_array(b),
                Node::Formula(_) => true,
            };
            if !is_consistent && misused.is_none() {
                misused = Some(match node {
                    Node::Formula(formula) => render_formula(formula),
                    Node::Term(term) => render_term(term),
                });
            }
        });
        match misused {
            Some(place) => Err(format!("'{place}' confuses an array with an integer")),
            None => Ok(()),
        }
    }

    fn is_array(&self, term: &Term) -> bool {
        is_array(term, &|name| self.sort_of(name) == VarSort::Array)
    }

    fn reads_a_length(&self) -> bool {
        self.array_reads
            .iter()
            .any(|read| matches!(read, Term::Len(_)))
    }

    fn sort_of(&self, name: &str) -> VarSort {
        self.declared.get(name).copied().unwrap_or(VarSort::Int)
    }

    fn used_of_sort(&self, sort: VarSort) -> impl Iterator<Item = &String> {
        self.used
            .iter()
            .filter(move |name| self.sort_of(name) == sort)
    }

    fn default_assignment(&self) -> Assignment {
        Assignment {
            ints: self
                .used_of_sort(VarSort::Int)
                .map(|name| (name.clone(), 0))
                .collect(),
            bools: self
                .used_of_sort(VarSort::Bool)
                .map(|name| (name.clone(), false))
                .collect(),
            arrays: self
                .used_of_sort(VarSort::Array)
                .map(|name| (name.clone(), ArrayValue::default()))
                .collect(),
            apps: self.apps.iter().map(|app| (app.clone(), 0)).collect(),
        }
    }
}

// ---------------------------------------------------------------------------
// Reference evaluator: the only authority on whether a model is real
// ---------------------------------------------------------------------------

/// A concrete array. `cells` holds the nonzero cells only, so equal arrays compare equal.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
struct ArrayValue {
    length: i128,
    cells: BTreeMap<i128, i128>,
}

impl ArrayValue {
    fn cell(&self, index: i128) -> i128 {
        self.cells.get(&index).copied().unwrap_or(0)
    }

    fn with_cell(mut self, index: i128, value: i128) -> Self {
        if value == 0 {
            self.cells.remove(&index);
        } else {
            self.cells.insert(index, value);
        }
        self
    }

    fn with_length(self, length: i128) -> Self {
        Self { length, ..self }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Assignment {
    ints: BTreeMap<String, i128>,
    bools: BTreeMap<String, bool>,
    arrays: BTreeMap<String, ArrayValue>,
    apps: Vec<(Term, i128)>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum Value {
    Int(i128),
    Array(ArrayValue),
}

type FunctionTable = HashMap<(String, Vec<Value>), i128>;

/// Where a read lands after stepping over the stores to other indexes.
enum CellSource<'t> {
    Written(&'t Term),
    Original(&'t str),
}

struct Interpretation<'a> {
    assignment: &'a Assignment,
    functions: FunctionTable,
}

impl Assignment {
    fn satisfies(&self, formula: &Formula) -> bool {
        self.interpret()
            .and_then(|interpretation| interpretation.evaluate_formula(formula))
            == Some(true)
    }

    /// Fails when two applications of one function receive equal arguments but different results, or
    /// when an array has a negative length.
    fn interpret(&self) -> Option<Interpretation<'_>> {
        if self.arrays.values().any(|array| array.length < 0) {
            return None;
        }
        let mut interpretation = Interpretation {
            assignment: self,
            functions: HashMap::new(),
        };
        for (app, value) in &self.apps {
            let Term::App(name, args) = app else {
                continue;
            };
            let Some(args) = interpretation.evaluate_args(args) else {
                continue;
            };
            let previous = interpretation
                .functions
                .insert((name.clone(), args), *value);
            if previous.is_some_and(|previous| previous != *value) {
                return None;
            }
        }
        Some(interpretation)
    }

    fn to_counterexample(&self, symbols: &Symbols) -> Counterexample {
        let ints = self
            .ints
            .iter()
            .map(|(name, value)| (name.clone(), CounterexampleValue::Int(*value)));
        let bools = self
            .bools
            .iter()
            .map(|(name, value)| (name.clone(), CounterexampleValue::Bool(*value)));
        let apps = self
            .apps
            .iter()
            .map(|(app, value)| (render_term(app), CounterexampleValue::Int(*value)));
        Counterexample {
            values: ints
                .chain(bools)
                .chain(apps)
                .chain(self.array_values(symbols))
                .collect(),
        }
    }

    /// Every length and cell that is nonzero or that the formula reads.
    fn array_values(&self, symbols: &Symbols) -> BTreeMap<String, CounterexampleValue> {
        let mut lengths: BTreeSet<&str> = BTreeSet::new();
        let mut cells: BTreeSet<(&str, i128)> = BTreeSet::new();
        for (name, array) in &self.arrays {
            if array.length != 0 {
                lengths.insert(name);
            }
            cells.extend(array.cells.keys().map(|&index| (name.as_str(), index)));
        }
        if let Some(interpretation) = self.interpret() {
            for read in &symbols.array_reads {
                match read {
                    Term::Select(array, index) => {
                        if let Some(index) = interpretation.evaluate_term(index)
                            && let Some(CellSource::Original(name)) =
                                interpretation.find_cell(array, index)
                        {
                            cells.insert((name, index));
                        }
                    }
                    Term::Len(array) => lengths.extend(interpretation.find_original(array)),
                    _ => {}
                }
            }
        }
        let lengths = lengths
            .into_iter()
            .map(|name| (format!("len({name})"), self.arrays[name].length));
        let cells = cells.into_iter().map(|(name, index)| {
            (
                format!("select({name}, {index})"),
                self.arrays[name].cell(index),
            )
        });
        lengths
            .chain(cells)
            .map(|(name, value)| (name, CounterexampleValue::Int(value)))
            .collect()
    }

    fn largest_magnitude(&self) -> u128 {
        self.ints
            .values()
            .chain(self.apps.iter().map(|(_, value)| value))
            .chain(
                self.arrays
                    .values()
                    .flat_map(|array| std::iter::once(&array.length).chain(array.cells.values())),
            )
            .map(|value| value.unsigned_abs())
            .max()
            .unwrap_or(0)
    }
}

/// Evaluation is three-valued: `None` means overflow or division by zero.
impl Interpretation<'_> {
    fn is_array(&self, term: &Term) -> bool {
        is_array(term, &|name| self.assignment.arrays.contains_key(name))
    }

    fn evaluate_args(&self, args: &[Term]) -> Option<Vec<Value>> {
        args.iter()
            .map(|arg| {
                if self.is_array(arg) {
                    self.evaluate_array(arg).map(Value::Array)
                } else {
                    self.evaluate_term(arg).map(Value::Int)
                }
            })
            .collect()
    }

    fn evaluate_array(&self, array: &Term) -> Option<ArrayValue> {
        match array {
            Term::Var(name) => self.assignment.arrays.get(name).cloned(),
            Term::Store(base, index, value) => Some(
                self.evaluate_array(base)?
                    .with_cell(self.evaluate_term(index)?, self.evaluate_term(value)?),
            ),
            Term::Ite(cond, a, b) => {
                self.evaluate_array(if self.evaluate_formula(cond)? { a } else { b })
            }
            _ => None,
        }
    }

    fn find_cell<'t>(&self, array: &'t Term, index: i128) -> Option<CellSource<'t>> {
        match array {
            Term::Var(name) => Some(CellSource::Original(name)),
            Term::Store(_, at, value) if self.evaluate_term(at)? == index => {
                Some(CellSource::Written(value))
            }
            Term::Store(base, _, _) => self.find_cell(base, index),
            Term::Ite(cond, a, b) => {
                self.find_cell(if self.evaluate_formula(cond)? { a } else { b }, index)
            }
            _ => None,
        }
    }

    /// The variable whose length `array` has.
    fn find_original<'t>(&self, array: &'t Term) -> Option<&'t str> {
        match array {
            Term::Var(name) => Some(name),
            Term::Store(base, _, _) => self.find_original(base),
            Term::Ite(cond, a, b) => {
                self.find_original(if self.evaluate_formula(cond)? { a } else { b })
            }
            _ => None,
        }
    }

    fn evaluate_equality(&self, a: &Term, b: &Term) -> Option<bool> {
        if self.is_array(a) || self.is_array(b) {
            Some(self.evaluate_array(a)? == self.evaluate_array(b)?)
        } else {
            Some(self.evaluate_term(a)? == self.evaluate_term(b)?)
        }
    }

    fn evaluate_term(&self, term: &Term) -> Option<i128> {
        let value = |term: &Term| self.evaluate_term(term);
        match term {
            Term::IntConst(constant) => Some(*constant),
            Term::Var(name) => match self.assignment.ints.get(name) {
                Some(number) => Some(*number),
                None => self
                    .assignment
                    .bools
                    .get(name)
                    .map(|flag| i128::from(*flag)),
            },
            Term::Neg(inner) => value(inner)?.checked_neg(),
            Term::Add(a, b) => value(a)?.checked_add(value(b)?),
            Term::Sub(a, b) => value(a)?.checked_sub(value(b)?),
            Term::Mul(a, b) => value(a)?.checked_mul(value(b)?),
            Term::Div(a, b) => value(a)?.checked_div(value(b)?),
            Term::Mod(a, b) => value(a)?.checked_rem(value(b)?),
            Term::Ite(cond, a, b) => {
                if self.evaluate_formula(cond)? {
                    value(a)
                } else {
                    value(b)
                }
            }
            Term::Clamp {
                value: inner,
                low,
                high,
            } => {
                let (number, low, high) = (value(inner)?, value(low)?, value(high)?);
                Some(if number < low {
                    low
                } else if number > high {
                    high
                } else {
                    number
                })
            }
            Term::PercentRound {
                value: inner,
                rate,
                subtract,
            } => {
                let rate = value(rate)?;
                let factor = if *subtract {
                    100i128.checked_sub(rate)?
                } else {
                    100i128.checked_add(rate)?
                };
                let scaled = value(inner)?.checked_mul(factor)?.checked_add(50)?;
                Some(scaled.div_euclid(100))
            }
            Term::App(name, args) => self
                .functions
                .get(&(name.clone(), self.evaluate_args(args)?))
                .copied(),
            Term::Select(array, index) => {
                let index = value(index)?;
                match self.find_cell(array, index)? {
                    CellSource::Written(written) => value(written),
                    CellSource::Original(name) => {
                        Some(self.assignment.arrays.get(name)?.cell(index))
                    }
                }
            }
            Term::Len(array) => {
                let name = self.find_original(array)?;
                Some(self.assignment.arrays.get(name)?.length)
            }
            Term::Store(..) => None,
        }
    }

    fn evaluate_formula(&self, formula: &Formula) -> Option<bool> {
        let compare = |a: &Term, b: &Term| -> Option<Ordering> {
            Some(self.evaluate_term(a)?.cmp(&self.evaluate_term(b)?))
        };
        match formula {
            Formula::True => Some(true),
            Formula::False => Some(false),
            Formula::BoolVar(name) => self.assignment.bools.get(name).copied(),
            Formula::Eq(a, b) => self.evaluate_equality(a, b),
            Formula::Neq(a, b) => self.evaluate_equality(a, b).map(|equal| !equal),
            Formula::Lt(a, b) => compare(a, b).map(Ordering::is_lt),
            Formula::Lte(a, b) => compare(a, b).map(Ordering::is_le),
            Formula::Gt(a, b) => compare(a, b).map(Ordering::is_gt),
            Formula::Gte(a, b) => compare(a, b).map(Ordering::is_ge),
            Formula::Not(inner) => self.evaluate_formula(inner).map(|holds| !holds),
            Formula::And(parts) => self.evaluate_until(parts, false),
            Formula::Or(parts) => self.evaluate_until(parts, true),
            Formula::Implies(a, b) => match (self.evaluate_formula(a), self.evaluate_formula(b)) {
                (Some(false), _) | (_, Some(true)) => Some(true),
                (Some(true), Some(false)) => Some(false),
                _ => None,
            },
            Formula::Iff(a, b) => Some(self.evaluate_formula(a)? == self.evaluate_formula(b)?),
        }
    }

    /// `deciding` is the value of a single part that settles the whole connective.
    fn evaluate_until(&self, parts: &[Formula], deciding: bool) -> Option<bool> {
        let mut all_defined = true;
        for part in parts {
            match self.evaluate_formula(part) {
                Some(holds) if holds == deciding => return Some(deciding),
                Some(_) => {}
                None => all_defined = false,
            }
        }
        all_defined.then_some(!deciding)
    }
}

fn render_term(term: &Term) -> String {
    let nested = |term: &Term| match term {
        Term::Add(..) | Term::Sub(..) | Term::Mul(..) | Term::Div(..) | Term::Mod(..) => {
            format!("({})", render_term(term))
        }
        _ => render_term(term),
    };
    let infix = |a: &Term, op: &str, b: &Term| format!("{} {op} {}", nested(a), nested(b));
    match term {
        Term::IntConst(value) => value.to_string(),
        Term::Var(name) => name.clone(),
        Term::Neg(inner) => format!("-{}", nested(inner)),
        Term::Add(a, b) => infix(a, "+", b),
        Term::Sub(a, b) => infix(a, "-", b),
        Term::Mul(a, b) => infix(a, "*", b),
        Term::Div(a, b) => infix(a, "/", b),
        Term::Mod(a, b) => infix(a, "%", b),
        Term::Ite(cond, a, b) => format!(
            "(if {} then {} else {})",
            render_formula(cond),
            render_term(a),
            render_term(b)
        ),
        Term::Clamp { value, low, high } => format!(
            "clamp({}, {}, {})",
            render_term(value),
            render_term(low),
            render_term(high)
        ),
        Term::PercentRound {
            value,
            rate,
            subtract,
        } => format!(
            "({} {} {} percent)",
            nested(value),
            if *subtract { "minus" } else { "plus" },
            nested(rate)
        ),
        Term::App(name, args) => {
            let args: Vec<String> = args.iter().map(render_term).collect();
            format!("{name}({})", args.join(", "))
        }
        Term::Select(array, index) => {
            format!("select({}, {})", render_term(array), render_term(index))
        }
        Term::Store(array, index, value) => format!(
            "store({}, {}, {})",
            render_term(array),
            render_term(index),
            render_term(value)
        ),
        Term::Len(array) => format!("len({})", render_term(array)),
    }
}

fn render_formula(formula: &Formula) -> String {
    let compare =
        |a: &Term, op: &str, b: &Term| format!("{} {op} {}", render_term(a), render_term(b));
    let join = |parts: &[Formula], op: &str, empty: &str| match parts {
        [] => empty.to_string(),
        _ => format!(
            "({})",
            parts
                .iter()
                .map(render_formula)
                .collect::<Vec<_>>()
                .join(op)
        ),
    };
    match formula {
        Formula::True => "true".to_string(),
        Formula::False => "false".to_string(),
        Formula::BoolVar(name) => name.clone(),
        Formula::Eq(a, b) => compare(a, "==", b),
        Formula::Neq(a, b) => compare(a, "!=", b),
        Formula::Lt(a, b) => compare(a, "<", b),
        Formula::Lte(a, b) => compare(a, "<=", b),
        Formula::Gt(a, b) => compare(a, ">", b),
        Formula::Gte(a, b) => compare(a, ">=", b),
        Formula::Not(inner) => format!("not ({})", render_formula(inner)),
        Formula::And(parts) => join(parts, " and ", "true"),
        Formula::Or(parts) => join(parts, " or ", "false"),
        Formula::Implies(a, b) => format!("({} => {})", render_formula(a), render_formula(b)),
        Formula::Iff(a, b) => format!("({} <=> {})", render_formula(a), render_formula(b)),
    }
}

// ---------------------------------------------------------------------------
// Exact arithmetic. `None` always means i128 overflow.
// ---------------------------------------------------------------------------

fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.unsigned_abs(), b.unsigned_abs());
    while b != 0 {
        if let (Ok(mut small_a), Ok(mut small_b)) = (u64::try_from(a), u64::try_from(b)) {
            while small_b != 0 {
                (small_a, small_b) = (small_b, small_a % small_b);
            }
            return i128::from(small_a);
        }
        (a, b) = (b, a % b);
    }
    i128::try_from(a).unwrap_or(1)
}

/// A reduced fraction with a positive denominator.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Rat {
    num: i128,
    den: i128,
}

impl Rat {
    const ZERO: Self = Self { num: 0, den: 1 };

    fn int(value: i128) -> Self {
        Self { num: value, den: 1 }
    }

    fn new(num: i128, den: i128) -> Option<Self> {
        if den == 0 {
            return None;
        }
        let divisor = gcd(num, den);
        let (num, den) = (num / divisor, den / divisor);
        if den < 0 {
            Some(Self {
                num: num.checked_neg()?,
                den: den.checked_neg()?,
            })
        } else {
            Some(Self { num, den })
        }
    }

    fn add(self, other: Self) -> Option<Self> {
        if self.den == 1 && other.den == 1 {
            return Some(Self::int(self.num.checked_add(other.num)?));
        }
        let shared = gcd(self.den, other.den);
        let left = self.num.checked_mul(other.den / shared)?;
        let right = other.num.checked_mul(self.den / shared)?;
        Self::new(
            left.checked_add(right)?,
            self.den.checked_mul(other.den / shared)?,
        )
    }

    fn neg(self) -> Option<Self> {
        Some(Self {
            num: self.num.checked_neg()?,
            den: self.den,
        })
    }

    fn sub(self, other: Self) -> Option<Self> {
        self.add(other.neg()?)
    }

    fn mul(self, other: Self) -> Option<Self> {
        if self.den == 1 && other.den == 1 {
            return Some(Self::int(self.num.checked_mul(other.num)?));
        }
        let left = gcd(self.num, other.den);
        let right = gcd(other.num, self.den);
        Some(Self {
            num: (self.num / left).checked_mul(other.num / right)?,
            den: (self.den / right).checked_mul(other.den / left)?,
        })
    }

    fn recip(self) -> Option<Self> {
        Self::new(self.den, self.num)
    }

    fn compare_int(self, value: i128) -> Ordering {
        self.floor().cmp(&value).then(if self.is_integer() {
            Ordering::Equal
        } else {
            Ordering::Greater
        })
    }

    fn is_zero(self) -> bool {
        self.num == 0
    }

    fn is_positive(self) -> bool {
        self.num > 0
    }

    fn is_negative(self) -> bool {
        self.num < 0
    }

    fn is_integer(self) -> bool {
        self.den == 1
    }

    fn floor(self) -> i128 {
        self.num.div_euclid(self.den)
    }
}

/// `constant + sum(coefficient * theory variable)` without zero coefficients.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
struct Linear {
    coefs: BTreeMap<usize, i128>,
    constant: i128,
}

impl Linear {
    fn constant(value: i128) -> Self {
        Self {
            coefs: BTreeMap::new(),
            constant: value,
        }
    }

    fn var(var: usize) -> Self {
        Self {
            coefs: BTreeMap::from([(var, 1)]),
            constant: 0,
        }
    }

    fn as_constant(&self) -> Option<i128> {
        self.coefs.is_empty().then_some(self.constant)
    }

    fn plus_scaled(&self, other: &Self, factor: i128) -> Option<Self> {
        let mut sum = self.clone();
        sum.constant = sum
            .constant
            .checked_add(other.constant.checked_mul(factor)?)?;
        for (&var, &coef) in &other.coefs {
            sum.add_coef(var, coef.checked_mul(factor)?)?;
        }
        Some(sum)
    }

    fn add_coef(&mut self, var: usize, delta: i128) -> Option<()> {
        let updated = self
            .coefs
            .get(&var)
            .copied()
            .unwrap_or(0)
            .checked_add(delta)?;
        if updated == 0 {
            self.coefs.remove(&var);
        } else {
            self.coefs.insert(var, updated);
        }
        Some(())
    }

    fn plus(&self, other: &Self) -> Option<Self> {
        self.plus_scaled(other, 1)
    }

    fn minus(&self, other: &Self) -> Option<Self> {
        self.plus_scaled(other, -1)
    }

    fn scaled(&self, factor: i128) -> Option<Self> {
        Self::default().plus_scaled(self, factor)
    }

    fn offset(&self, delta: i128) -> Option<Self> {
        self.plus(&Self::constant(delta))
    }

    /// Multiplies two expressions. `monomial` names the variable that stands for a product.
    fn times(
        &self,
        other: &Self,
        mut monomial: impl FnMut(usize, usize) -> Option<usize>,
    ) -> Option<Self> {
        let mut product = other
            .scaled(self.constant)?
            .plus_scaled(self, other.constant)?
            .offset(self.constant.checked_mul(other.constant)?.checked_neg()?)?;
        for (&left, &left_coef) in &self.coefs {
            for (&right, &right_coef) in &other.coefs {
                product.add_coef(monomial(left, right)?, left_coef.checked_mul(right_coef)?)?;
            }
        }
        Some(product)
    }
}

// ---------------------------------------------------------------------------
// Literals and stop reasons
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Lit(u32);

impl Lit {
    const TRUE: Self = Self(0);
    const FALSE: Self = Self(1);
    /// Codes from here on mark branch-and-bound decisions, which no clause may mention.
    const FIRST_BRANCH: u32 = 1 << 30;

    fn positive(var: usize) -> Self {
        Self((var as u32) << 1)
    }

    fn var(self) -> usize {
        (self.0 >> 1) as usize
    }

    fn is_positive(self) -> bool {
        self.0 & 1 == 0
    }

    fn index(self) -> usize {
        self.0 as usize
    }
}

impl std::ops::Not for Lit {
    type Output = Self;

    fn not(self) -> Self {
        Self(self.0 ^ 1)
    }
}

/// The asserted literals that together justify a bound or a conflict.
type Core = BTreeSet<Lit>;

#[derive(Debug)]
enum Stop {
    Conflict(Core),
    GaveUp(&'static str),
}

const OVERFLOW: &str = "solver arithmetic overflow";
const BRANCH_LIMIT: &str = "solver branch limit exceeded";
const STEP_LIMIT: &str = "solver step limit exceeded";
const MISPLACED_ARRAY: &str = "an array is used where the solver expects an integer";
const UNDEFINED_MODEL: &str = "the only models found depend on division by zero or overflow";

fn no_overflow<T>(value: Option<T>) -> Result<T, Stop> {
    value.ok_or(Stop::GaveUp(OVERFLOW))
}

fn join_cores<'a>(cores: impl IntoIterator<Item = &'a Rc<Core>>) -> Core {
    cores
        .into_iter()
        .flat_map(|core| core.iter().copied())
        .collect()
}

// ---------------------------------------------------------------------------
// Theory: incremental simplex with integer bounds and product cuts
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Side {
    Lower,
    Upper,
}

#[derive(Debug, Clone)]
struct Bound {
    value: i128,
    why: Rc<Core>,
}

/// `var` equals the primitive integer combination `coefs` of earlier variables.
#[derive(Debug, Clone)]
struct Form {
    var: usize,
    coefs: Rc<BTreeMap<usize, i128>>,
}

#[derive(Debug, Clone, Copy)]
struct Product {
    left: usize,
    right: usize,
    result: usize,
}

/// An integer inequality reduced to one variable.
enum Reduced {
    Constant(bool),
    Bound(usize, Side, i128),
}

/// Every variable is integer valued, so every bound is an integer. Rows express basic variables
/// over nonbasic ones, and nonbasic variables always stay within their bounds.
#[derive(Debug, Clone)]
struct Theory {
    lower: Vec<Option<Bound>>,
    upper: Vec<Option<Bound>>,
    value: Vec<Rat>,
    rows: BTreeMap<usize, BTreeMap<usize, Rat>>,
    forms: Vec<Form>,
    form_vars: BTreeMap<Rc<BTreeMap<usize, i128>>, usize>,
    products: Vec<Product>,
    product_vars: BTreeMap<(usize, usize), usize>,
    remaining_work: Rc<Cell<u64>>,
}

impl Theory {
    fn new(work: u64) -> Self {
        Self {
            lower: Vec::new(),
            upper: Vec::new(),
            value: Vec::new(),
            rows: BTreeMap::new(),
            forms: Vec::new(),
            form_vars: BTreeMap::new(),
            products: Vec::new(),
            product_vars: BTreeMap::new(),
            remaining_work: Rc::new(Cell::new(work)),
        }
    }

    fn spend(&self, work: usize) -> Result<(), Stop> {
        let remaining = self.remaining_work.get().saturating_sub(work as u64);
        self.remaining_work.set(remaining);
        if remaining == 0 {
            Err(Stop::GaveUp(STEP_LIMIT))
        } else {
            Ok(())
        }
    }

    fn new_var(&mut self) -> usize {
        self.lower.push(None);
        self.upper.push(None);
        self.value.push(Rat::ZERO);
        self.value.len() - 1
    }

    fn product_var(&mut self, a: usize, b: usize) -> usize {
        let key = (a.min(b), a.max(b));
        if let Some(&result) = self.product_vars.get(&key) {
            return result;
        }
        let result = self.new_var();
        self.product_vars.insert(key, result);
        self.products.push(Product {
            left: key.0,
            right: key.1,
            result,
        });
        result
    }

    fn known_product(&self, a: usize, b: usize) -> Option<usize> {
        self.product_vars.get(&(a.min(b), a.max(b))).copied()
    }

    /// Returns the variable equal to `coefs`, adding a simplex row when the combination is new.
    fn form_var(&mut self, coefs: BTreeMap<usize, i128>) -> Result<usize, Stop> {
        if coefs.len() == 1
            && let Some((&var, &1)) = coefs.first_key_value()
        {
            return Ok(var);
        }
        if let Some(&var) = self.form_vars.get(&coefs) {
            return Ok(var);
        }
        let mut row = BTreeMap::new();
        let mut value = Rat::ZERO;
        for (&var, &coef) in &coefs {
            let coef = Rat::int(coef);
            value = no_overflow(self.value[var].mul(coef).and_then(|part| value.add(part)))?;
            match self.rows.get(&var) {
                Some(definition) => no_overflow(add_scaled_row(&mut row, definition, coef))?,
                None => no_overflow(add_to_row(&mut row, var, coef))?,
            }
        }
        let var = self.new_var();
        self.value[var] = value;
        self.rows.insert(var, row);
        let coefs = Rc::new(coefs);
        self.forms.push(Form {
            var,
            coefs: Rc::clone(&coefs),
        });
        self.form_vars.insert(coefs, var);
        Ok(var)
    }

    /// Reduces `expr <= 0` to a bound, tightening the constant to the nearest integer.
    fn reduce(&mut self, expr: &Linear) -> Result<Reduced, Stop> {
        let Some((_, &leading)) = expr.coefs.first_key_value() else {
            return Ok(Reduced::Constant(expr.constant <= 0));
        };
        let divisor = expr.coefs.values().fold(0, |acc, &coef| gcd(acc, coef));
        let limit = no_overflow(expr.constant.checked_neg())?.div_euclid(divisor);
        let sign = if leading < 0 { -1 } else { 1 };
        let coefs = no_overflow(
            expr.coefs
                .iter()
                .map(|(&var, &coef)| Some((var, (coef / divisor).checked_mul(sign)?)))
                .collect::<Option<BTreeMap<_, _>>>(),
        )?;
        let var = self.form_var(coefs)?;
        if sign == 1 {
            Ok(Reduced::Bound(var, Side::Upper, limit))
        } else {
            let limit = no_overflow(limit.checked_neg())?;
            Ok(Reduced::Bound(var, Side::Lower, limit))
        }
    }

    fn bound(&self, var: usize, side: Side) -> Option<&Bound> {
        match side {
            Side::Lower => self.lower[var].as_ref(),
            Side::Upper => self.upper[var].as_ref(),
        }
    }

    fn set_bound(&mut self, var: usize, side: Side, bound: Option<Bound>) -> Option<Bound> {
        let slot = match side {
            Side::Lower => &mut self.lower[var],
            Side::Upper => &mut self.upper[var],
        };
        std::mem::replace(slot, bound)
    }

    fn fixed_value(&self, var: usize) -> Option<i128> {
        let (lower, upper) = (self.lower[var].as_ref()?, self.upper[var].as_ref()?);
        (lower.value == upper.value).then_some(lower.value)
    }

    fn width(&self, var: usize) -> Option<i128> {
        let (lower, upper) = (self.lower[var].as_ref()?, self.upper[var].as_ref()?);
        upper.value.checked_sub(lower.value)
    }

    /// Tightens a bound. Returns the replaced bound, or `None` when nothing changed.
    fn tighten(
        &mut self,
        var: usize,
        side: Side,
        value: i128,
        why: &Rc<Core>,
    ) -> Result<Option<Option<Bound>>, Stop> {
        let is_tighter = self.bound(var, side).is_none_or(|current| match side {
            Side::Lower => value > current.value,
            Side::Upper => value < current.value,
        });
        if !is_tighter {
            return Ok(None);
        }
        let opposite = match side {
            Side::Lower => self.bound(var, Side::Upper).filter(|b| b.value < value),
            Side::Upper => self.bound(var, Side::Lower).filter(|b| b.value > value),
        };
        if let Some(opposite) = opposite {
            return Err(Stop::Conflict(join_cores([why, &opposite.why])));
        }
        if !self.rows.contains_key(&var) {
            let is_outside = match side {
                Side::Lower => self.value[var].compare_int(value).is_lt(),
                Side::Upper => self.value[var].compare_int(value).is_gt(),
            };
            if is_outside {
                self.move_nonbasic(var, Rat::int(value))?;
            }
        }
        let bound = Bound {
            value,
            why: Rc::clone(why),
        };
        Ok(Some(self.set_bound(var, side, Some(bound))))
    }

    fn move_nonbasic(&mut self, var: usize, target: Rat) -> Result<(), Stop> {
        let delta = no_overflow(target.sub(self.value[var]))?;
        let mut updates = vec![(var, target)];
        for (&basic, row) in &self.rows {
            if let Some(coef) = row.get(&var) {
                let moved = coef.mul(delta).and_then(|step| self.value[basic].add(step));
                updates.push((basic, no_overflow(moved)?));
            }
        }
        self.spend(self.rows.len() + 1)?;
        for (changed, value) in updates {
            self.value[changed] = value;
        }
        Ok(())
    }

    /// Restores feasibility over the rationals. Bland's rule guarantees termination.
    fn check(&mut self) -> Result<(), Stop> {
        loop {
            self.spend(self.rows.len() + 1)?;
            let violated = self.rows.keys().find_map(|&basic| {
                let value = self.value[basic];
                match (&self.lower[basic], &self.upper[basic]) {
                    (Some(lower), _) if value.compare_int(lower.value).is_lt() => {
                        Some((basic, Side::Lower, lower.clone()))
                    }
                    (_, Some(upper)) if value.compare_int(upper.value).is_gt() => {
                        Some((basic, Side::Upper, upper.clone()))
                    }
                    _ => None,
                }
            });
            let Some((basic, side, bound)) = violated else {
                return Ok(());
            };
            let mut blockers = vec![Rc::clone(&bound.why)];
            let mut entering = None;
            for (&var, coef) in &self.rows[&basic] {
                let must_increase = coef.is_positive() == (side == Side::Lower);
                let blocker = if must_increase {
                    self.upper[var]
                        .as_ref()
                        .filter(|upper| self.value[var].compare_int(upper.value).is_ge())
                } else {
                    self.lower[var]
                        .as_ref()
                        .filter(|lower| self.value[var].compare_int(lower.value).is_le())
                };
                match blocker {
                    Some(blocker) => blockers.push(Rc::clone(&blocker.why)),
                    None => {
                        entering = Some(var);
                        break;
                    }
                }
            }
            match entering {
                Some(entering) => self.pivot(basic, entering, bound.value)?,
                None => return Err(Stop::Conflict(join_cores(&blockers))),
            }
        }
    }

    /// Swaps `leaving` and `entering` and moves `leaving` to `target`. Overflow leaves the state as is.
    fn pivot(&mut self, leaving: usize, entering: usize, target: i128) -> Result<(), Stop> {
        let old_row = &self.rows[&leaving];
        let inverse = no_overflow(old_row[&entering].recip())?;
        let step = no_overflow(
            Rat::int(target)
                .sub(self.value[leaving])
                .and_then(|distance| distance.mul(inverse)),
        )?;
        let negated_inverse = no_overflow(inverse.neg())?;
        let mut entering_row = BTreeMap::from([(leaving, inverse)]);
        for (&var, coef) in old_row {
            if var != entering {
                entering_row.insert(var, no_overflow(coef.mul(negated_inverse))?);
            }
        }

        let mut values = vec![
            (leaving, Rat::int(target)),
            (entering, no_overflow(self.value[entering].add(step))?),
        ];
        let mut rows = Vec::new();
        let mut work = entering_row.len();
        for (&basic, row) in &self.rows {
            let Some(&coef) = row.get(&entering).filter(|_| basic != leaving) else {
                continue;
            };
            let moved = coef.mul(step).and_then(|part| self.value[basic].add(part));
            values.push((basic, no_overflow(moved)?));
            let mut row = row.clone();
            row.remove(&entering);
            no_overflow(add_scaled_row(&mut row, &entering_row, coef))?;
            work += row.len() + entering_row.len();
            rows.push((basic, row));
        }
        self.spend(work)?;

        self.rows.remove(&leaving);
        self.rows.insert(entering, entering_row);
        self.rows.extend(rows);
        for (var, value) in values {
            self.value[var] = value;
        }
        Ok(())
    }

    /// Derives integer bounds from forms and products. Stops after a few passes because mutually
    /// dependent unbounded variables could tighten forever.
    fn propagate(&mut self) -> Result<(), Stop> {
        const MAX_PASSES: usize = 4;
        for _ in 0..MAX_PASSES {
            let mut changed = false;
            for form in self.forms.clone() {
                let mut parts: Vec<(usize, i128)> =
                    form.coefs.iter().map(|(&var, &coef)| (var, coef)).collect();
                parts.push((form.var, -1));
                self.spend(parts.len() * parts.len())?;
                for target in 0..parts.len() {
                    changed |= self.propagate_part(&parts, target, Side::Lower)?;
                    changed |= self.propagate_part(&parts, target, Side::Upper)?;
                }
            }
            for product in self.products.clone() {
                changed |= self.propagate_product(product)?;
            }
            if !changed {
                break;
            }
        }
        Ok(())
    }

    /// Bounds one variable of `sum(coef * var) == 0` by the extreme of all the others.
    fn propagate_part(
        &mut self,
        parts: &[(usize, i128)],
        target: usize,
        side: Side,
    ) -> Result<bool, Stop> {
        let (var, coef) = parts[target];
        // Upper bounds on `coef * var` come from the minimum of the other parts.
        let wants_minimum = (coef > 0) == (side == Side::Upper);
        let mut total: i128 = 0;
        let mut reasons = Vec::new();
        for (index, &(other, other_coef)) in parts.iter().enumerate() {
            if index == target {
                continue;
            }
            let other_side = if (other_coef > 0) == wants_minimum {
                Side::Lower
            } else {
                Side::Upper
            };
            let Some(bound) = self.bound(other, other_side) else {
                return Ok(false);
            };
            let sum = other_coef
                .checked_mul(bound.value)
                .and_then(|part| total.checked_add(part));
            let Some(sum) = sum else {
                return Ok(false);
            };
            total = sum;
            reasons.push(&bound.why);
        }
        let Some(limit) = total.checked_neg().and_then(|sum| Rat::new(sum, coef)) else {
            return Ok(false);
        };
        let value = match side {
            Side::Upper => limit.floor(),
            Side::Lower if limit.is_integer() => limit.num,
            Side::Lower => limit.floor() + 1,
        };
        let improves = self.bound(var, side).is_none_or(|bound| match side {
            Side::Upper => value < bound.value,
            Side::Lower => value > bound.value,
        });
        if !improves {
            return Ok(false);
        }
        let why = Rc::new(join_cores(reasons));
        Ok(self.tighten(var, side, value, &why)?.is_some())
    }

    fn propagate_product(&mut self, product: Product) -> Result<bool, Stop> {
        let bounds = [
            &self.lower[product.left],
            &self.upper[product.left],
            &self.lower[product.right],
            &self.upper[product.right],
        ];
        let [Some(a), Some(b), Some(c), Some(d)] = bounds else {
            return Ok(false);
        };
        let corners = [(a, c), (a, d), (b, c), (b, d)]
            .iter()
            .map(|(x, y)| x.value.checked_mul(y.value))
            .collect::<Option<Vec<i128>>>();
        let Some(corners) = corners else {
            return Ok(false);
        };
        let why = Rc::new(join_cores([&a.why, &b.why, &c.why, &d.why]));
        let lowest = corners.iter().copied().min().unwrap_or(0);
        let highest = corners.iter().copied().max().unwrap_or(0);
        let raised = self.tighten(product.result, Side::Lower, lowest, &why)?;
        let lowered = self.tighten(product.result, Side::Upper, highest, &why)?;
        Ok(raised.is_some() || lowered.is_some())
    }

    /// Detects integer infeasibility of all fixed combinations by eliminating variables.
    fn check_divisibility(&self) -> Result<(), Stop> {
        let mut equations = Vec::new();
        let mut reasons = Vec::new();
        for var in 0..self.value.len() {
            if let (Some(value), Some(lower), Some(upper)) =
                (self.fixed_value(var), &self.lower[var], &self.upper[var])
            {
                equations.push(Linear {
                    coefs: BTreeMap::from([(var, 1)]),
                    constant: value.checked_neg().unwrap_or(0),
                });
                reasons.push(Rc::clone(&lower.why));
                reasons.push(Rc::clone(&upper.why));
            }
        }
        for form in &self.forms {
            let mut equation = Linear {
                coefs: (*form.coefs).clone(),
                constant: 0,
            };
            no_overflow(equation.add_coef(form.var, -1))?;
            equations.push(equation);
        }
        self.spend(equations.len() * equations.len() + 1)?;
        if has_integer_solution(equations, self.value.len()) == Some(false) {
            return Err(Stop::Conflict(join_cores(&reasons)));
        }
        Ok(())
    }

    fn evaluate(&self, expr: &Linear) -> Option<Rat> {
        expr.coefs
            .iter()
            .try_fold(Rat::int(expr.constant), |sum, (&var, &coef)| {
                sum.add(self.value[var].mul(Rat::int(coef))?)
            })
    }

    fn product_holds(&self, product: Product) -> bool {
        self.value[product.left].mul(self.value[product.right]) == Some(self.value[product.result])
    }

    /// Adds valid inequalities that the current point breaks. Returns whether it added any.
    fn add_product_cuts(&mut self) -> Result<bool, Stop> {
        const MAX_CUTS_PER_ROUND: usize = 32;
        let violated: Vec<Product> = self
            .products
            .iter()
            .copied()
            .filter(|&product| !self.product_holds(product))
            .collect();
        if violated.is_empty() {
            return Ok(false);
        }
        let mut cuts: Vec<Cut> = violated
            .iter()
            .flat_map(|&product| self.factor_cuts(product))
            .filter(|cut| self.breaks(cut))
            .collect();
        if cuts.is_empty() {
            cuts = self.relational_cuts();
            cuts.retain(|cut| self.breaks(cut));
        }
        self.spend((cuts.len() + 1) * 16)?;
        for cut in cuts.iter().take(MAX_CUTS_PER_ROUND) {
            let at_most_zero = no_overflow(cut.nonnegative.scaled(-1))?;
            match self.reduce(&at_most_zero)? {
                Reduced::Constant(true) => {}
                Reduced::Constant(false) => return Err(Stop::Conflict((*cut.why).clone())),
                Reduced::Bound(var, side, value) => {
                    self.tighten(var, side, value, &cut.why)?;
                }
            }
        }
        Ok(!cuts.is_empty())
    }

    fn breaks(&self, cut: &Cut) -> bool {
        self.evaluate(&cut.nonnegative)
            .is_some_and(Rat::is_negative)
    }

    /// Bounds that involve only the two factors of one product (McCormick envelopes).
    fn factor_cuts(&self, product: Product) -> Vec<Cut> {
        let Product { left, right, .. } = product;
        let mut cuts = Vec::new();
        for (fixed, free) in [(left, right), (right, left)] {
            cuts.extend(self.fixed_cuts(&Linear::var(fixed), fixed, free));
        }
        for left_gap in self.gaps(&Linear::var(left), left) {
            for right_gap in self.gaps(&Linear::var(right), right) {
                cuts.extend(self.multiply(&left_gap, &right_gap));
            }
        }
        if left == right {
            // No integer lies strictly between k and k + 1, so (x - k)(x - k - 1) >= 0.
            let floor = self.value[left].floor();
            let gap = |delta: Option<i128>| {
                Some(Cut {
                    nonnegative: Linear::var(left).offset(delta?)?,
                    why: Rc::default(),
                })
            };
            if let (Some(low), Some(high)) = (
                gap(floor.checked_neg()),
                gap(floor.checked_neg().and_then(|delta| delta.checked_sub(1))),
            ) {
                cuts.extend(self.multiply(&low, &high));
            }
        }
        cuts
    }

    /// Multiplies known linear facts by a factor, such as `a <= b` and `c >= 0` into `ac <= bc`.
    fn relational_cuts(&self) -> Vec<Cut> {
        let factors: BTreeSet<usize> = self
            .products
            .iter()
            .flat_map(|product| [product.left, product.right])
            .collect();
        let mut cuts = Vec::new();
        for form in &self.forms {
            let expr = Linear {
                coefs: (*form.coefs).clone(),
                constant: 0,
            };
            for &factor in &factors {
                let is_covered = form
                    .coefs
                    .keys()
                    .all(|&var| self.known_product(var, factor).is_some());
                if !is_covered {
                    continue;
                }
                cuts.extend(self.fixed_cuts(&expr, form.var, factor));
                for form_gap in self.gaps(&expr, form.var) {
                    for factor_gap in self.gaps(&Linear::var(factor), factor) {
                        cuts.extend(self.multiply(&form_gap, &factor_gap));
                    }
                }
            }
        }
        cuts
    }

    /// `expr - lower >= 0` and `upper - expr >= 0`, where `var` carries the bounds of `expr`.
    fn gaps(&self, expr: &Linear, var: usize) -> Vec<Cut> {
        let above = self.lower[var].as_ref().and_then(|lower| {
            Some(Cut {
                nonnegative: expr.offset(lower.value.checked_neg()?)?,
                why: Rc::clone(&lower.why),
            })
        });
        let below = self.upper[var].as_ref().and_then(|upper| {
            Some(Cut {
                nonnegative: expr.scaled(-1)?.offset(upper.value)?,
                why: Rc::clone(&upper.why),
            })
        });
        above.into_iter().chain(below).collect()
    }

    /// When `expr` is fixed to `c`, `(expr - c) * factor` is zero whatever `factor` is.
    fn fixed_cuts(&self, expr: &Linear, var: usize, factor: usize) -> Vec<Cut> {
        let build = || {
            let value = self.fixed_value(var)?;
            let why = Rc::new(join_cores([
                &self.lower[var].as_ref()?.why,
                &self.upper[var].as_ref()?.why,
            ]));
            let zero = expr
                .offset(value.checked_neg()?)?
                .times(&Linear::var(factor), |a, b| self.known_product(a, b))?;
            Some(vec![
                Cut {
                    nonnegative: zero.scaled(-1)?,
                    why: Rc::clone(&why),
                },
                Cut {
                    nonnegative: zero,
                    why,
                },
            ])
        };
        build().unwrap_or_default()
    }

    fn multiply(&self, a: &Cut, b: &Cut) -> Option<Cut> {
        Some(Cut {
            nonnegative: a
                .nonnegative
                .times(&b.nonnegative, |x, y| self.known_product(x, y))?,
            why: Rc::new(join_cores([&a.why, &b.why])),
        })
    }
}

/// A fact `nonnegative >= 0` that holds whenever the literals in `why` hold.
struct Cut {
    nonnegative: Linear,
    why: Rc<Core>,
}

fn add_to_row(row: &mut BTreeMap<usize, Rat>, var: usize, delta: Rat) -> Option<()> {
    let updated = row.get(&var).copied().unwrap_or(Rat::ZERO).add(delta)?;
    if updated.is_zero() {
        row.remove(&var);
    } else {
        row.insert(var, updated);
    }
    Some(())
}

fn add_scaled_row(
    row: &mut BTreeMap<usize, Rat>,
    other: &BTreeMap<usize, Rat>,
    factor: Rat,
) -> Option<()> {
    other
        .iter()
        .try_for_each(|(&var, coef)| add_to_row(row, var, coef.mul(factor)?))
}

/// Decides whether `equation == 0` for all equations has an integer solution. `None` on overflow.
///
/// Each step substitutes the variable with the smallest coefficient. When that coefficient is not
/// a unit, the substitution introduces a fresh variable and leaves smaller remainders behind.
fn has_integer_solution(mut equations: Vec<Linear>, first_fresh_var: usize) -> Option<bool> {
    let mut fresh = first_fresh_var;
    while let Some(equation) = equations.pop() {
        let divisor = equation.coefs.values().fold(0, |acc, &coef| gcd(acc, coef));
        if divisor == 0 {
            if equation.constant != 0 {
                return Some(false);
            }
            continue;
        }
        if equation.constant % divisor != 0 {
            return Some(false);
        }
        let equation = Linear {
            coefs: equation
                .coefs
                .iter()
                .map(|(&var, &coef)| (var, coef / divisor))
                .collect(),
            constant: equation.constant / divisor,
        };
        let (&pivot, &pivot_coef) = equation
            .coefs
            .iter()
            .min_by_key(|(_, coef)| coef.unsigned_abs())?;
        let modulus = pivot_coef.checked_abs()?;
        let sign = pivot_coef.signum();
        let mut replacement;
        if modulus == 1 {
            let mut rest = equation.clone();
            rest.coefs.remove(&pivot);
            replacement = rest.scaled(sign.checked_neg()?)?;
        } else {
            // modulus * t + remainders == 0, where t = sign * pivot + sum(quotient * var).
            replacement = Linear::var(fresh);
            let mut remainder = Linear {
                coefs: BTreeMap::from([(fresh, modulus)]),
                constant: equation.constant,
            };
            fresh += 1;
            for (&var, &coef) in equation.coefs.iter().filter(|(var, _)| **var != pivot) {
                replacement.add_coef(var, coef.div_euclid(modulus).checked_neg()?)?;
                remainder.add_coef(var, coef.rem_euclid(modulus))?;
            }
            replacement = replacement.scaled(sign)?;
            equations.push(remainder);
        }
        for other in &mut equations {
            if let Some(coef) = other.coefs.remove(&pivot) {
                *other = other.plus_scaled(&replacement, coef)?;
            }
        }
    }
    Some(true)
}

// ---------------------------------------------------------------------------
// Boolean search: conflict-driven clause learning with watched literals
// ---------------------------------------------------------------------------

#[derive(Debug, Default)]
struct BooleanSearch {
    clauses: Vec<Vec<Lit>>,
    watches: Vec<Vec<usize>>,
    values: Vec<Option<bool>>,
    levels: Vec<usize>,
    reasons: Vec<Option<usize>>,
    phases: Vec<bool>,
    activity: Vec<f64>,
    bump: f64,
    trail: Vec<Lit>,
    level_starts: Vec<usize>,
    next_to_propagate: usize,
    is_contradictory: bool,
}

impl BooleanSearch {
    /// Creates a search whose variable 0 is the constant true.
    fn new() -> Self {
        let mut search = Self {
            bump: 1.0,
            ..Self::default()
        };
        search.new_var();
        search.add_clause(vec![Lit::TRUE]);
        search
    }

    fn new_var(&mut self) -> Lit {
        self.watches.extend([Vec::new(), Vec::new()]);
        self.values.push(None);
        self.levels.push(0);
        self.reasons.push(None);
        self.phases.push(false);
        self.activity.push(0.0);
        Lit::positive(self.values.len() - 1)
    }

    fn value(&self, lit: Lit) -> Option<bool> {
        self.values[lit.var()].map(|value| value == lit.is_positive())
    }

    fn level(&self) -> usize {
        self.level_starts.len()
    }

    /// Adds an input clause. Only valid before the first decision.
    fn add_clause(&mut self, mut clause: Vec<Lit>) {
        clause.sort_unstable();
        clause.dedup();
        let is_tautology = clause.windows(2).any(|pair| pair[0] == !pair[1]);
        if is_tautology || clause.iter().any(|&lit| self.value(lit) == Some(true)) {
            return;
        }
        clause.retain(|&lit| self.value(lit).is_none());
        match clause.as_slice() {
            [] => self.is_contradictory = true,
            [unit] => self.assign(*unit, None),
            _ => {
                self.attach(clause);
            }
        }
    }

    fn attach(&mut self, clause: Vec<Lit>) -> usize {
        let index = self.clauses.len();
        self.watches[clause[0].index()].push(index);
        self.watches[clause[1].index()].push(index);
        self.clauses.push(clause);
        index
    }

    fn assign(&mut self, lit: Lit, reason: Option<usize>) {
        let var = lit.var();
        self.values[var] = Some(lit.is_positive());
        self.levels[var] = self.level();
        self.reasons[var] = reason;
        self.phases[var] = lit.is_positive();
        self.trail.push(lit);
    }

    fn decide(&mut self, lit: Lit) {
        self.level_starts.push(self.trail.len());
        self.assign(lit, None);
    }

    /// Applies unit propagation. Returns a clause whose literals are all false on conflict.
    fn propagate(&mut self) -> Option<Vec<Lit>> {
        while let Some(&lit) = self.trail.get(self.next_to_propagate) {
            self.next_to_propagate += 1;
            let falsified = !lit;
            let watching = std::mem::take(&mut self.watches[falsified.index()]);
            let mut kept = Vec::with_capacity(watching.len());
            let mut conflict = None;
            for &index in &watching {
                if conflict.is_some() {
                    kept.push(index);
                    continue;
                }
                if self.clauses[index][0] == falsified {
                    self.clauses[index].swap(0, 1);
                }
                let first = self.clauses[index][0];
                if self.value(first) == Some(true) {
                    kept.push(index);
                    continue;
                }
                let replacement = (2..self.clauses[index].len())
                    .find(|&position| self.value(self.clauses[index][position]) != Some(false));
                if let Some(position) = replacement {
                    self.clauses[index].swap(1, position);
                    let watched = self.clauses[index][1];
                    self.watches[watched.index()].push(index);
                    continue;
                }
                kept.push(index);
                if self.value(first) == Some(false) {
                    conflict = Some(self.clauses[index].clone());
                } else {
                    self.assign(first, Some(index));
                }
            }
            self.watches[falsified.index()] = kept;
            if conflict.is_some() {
                return conflict;
            }
        }
        None
    }

    fn backtrack(&mut self, level: usize) {
        if level >= self.level() {
            return;
        }
        let start = self.level_starts[level];
        for lit in self.trail.drain(start..) {
            self.values[lit.var()] = None;
            self.reasons[lit.var()] = None;
        }
        self.level_starts.truncate(level);
        self.next_to_propagate = start;
    }

    /// Resolves a conflict clause to its first unique implication point. The conflict must contain
    /// a literal of the current level. Returns the learned clause and the level to return to.
    fn learn(&mut self, conflict: Vec<Lit>) -> (Vec<Lit>, usize) {
        let mut seen = vec![false; self.values.len()];
        let mut lower_levels = Vec::new();
        let mut open = 0usize;
        let mut position = self.trail.len();
        let mut clause = conflict;
        let asserting = loop {
            for &lit in &clause {
                let var = lit.var();
                if seen[var] || self.levels[var] == 0 {
                    continue;
                }
                seen[var] = true;
                self.activity[var] += self.bump;
                if self.levels[var] == self.level() {
                    open += 1;
                } else {
                    lower_levels.push(lit);
                }
            }
            let implied = loop {
                position -= 1;
                if seen[self.trail[position].var()] {
                    break self.trail[position];
                }
            };
            open -= 1;
            if open == 0 {
                break !implied;
            }
            clause = match self.reasons[implied.var()] {
                Some(index) => self.clauses[index]
                    .iter()
                    .copied()
                    .filter(|&lit| lit != implied)
                    .collect(),
                None => Vec::new(),
            };
        };
        self.bump *= 1.05;
        if self.bump > 1e100 {
            for activity in &mut self.activity {
                *activity *= 1e-100;
            }
            self.bump *= 1e-100;
        }
        lower_levels.sort_by_key(|lit| std::cmp::Reverse(self.levels[lit.var()]));
        let level = lower_levels.first().map_or(0, |lit| self.levels[lit.var()]);
        let mut learned = vec![asserting];
        learned.extend(lower_levels);
        (learned, level)
    }

    fn next_decision(&self) -> Option<Lit> {
        let var = (0..self.values.len())
            .filter(|&var| self.values[var].is_none())
            .max_by(|&a, &b| {
                self.activity[a]
                    .total_cmp(&self.activity[b])
                    .then(b.cmp(&a))
            })?;
        let positive = Lit::positive(var);
        Some(if self.phases[var] {
            positive
        } else {
            !positive
        })
    }

    fn decisions(&self) -> Core {
        self.level_starts
            .iter()
            .map(|&start| self.trail[start])
            .collect()
    }
}

// ---------------------------------------------------------------------------
// Encoder: formula to clauses over integer bounds
// ---------------------------------------------------------------------------

struct Encoder<'a> {
    symbols: &'a Symbols,
    search: BooleanSearch,
    theory: Theory,
    /// For each boolean variable, the meaning `theory variable <= limit` when it has one.
    atoms: Vec<Option<(usize, i128)>>,
    atom_lits: BTreeMap<(usize, i128), Lit>,
    gates: HashMap<Vec<Lit>, Lit>,
    formula_lits: HashMap<Formula, Lit>,
    term_values: HashMap<Term, Linear>,
    int_vars: BTreeMap<String, usize>,
    bool_lits: BTreeMap<String, Lit>,
    apps: Vec<EncodedApp>,
    array_indexes: Vec<Linear>,
    array_equalities: Vec<ArrayEquality>,
    array_definitions: BTreeMap<String, Term>,
    cells: HashMap<(Term, Linear), Linear>,
    lengths: HashMap<Term, Linear>,
    quotients: HashMap<(Linear, Linear), Linear>,
    hundredths: HashMap<Linear, Linear>,
}

/// The cells and the length of an array variable are functions the solver knows nothing about.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Function {
    Named(String),
    Cell(String),
    Length(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Argument {
    Int(Linear),
    Array(Term),
}

#[derive(Debug, Clone)]
struct EncodedApp {
    function: Function,
    args: Vec<Argument>,
    result: Linear,
}

/// `holds` is true exactly when both arrays have the same length and the same cells.
#[derive(Debug, Clone)]
struct ArrayEquality {
    left: Term,
    right: Term,
    holds: Lit,
}

impl<'a> Encoder<'a> {
    fn new(symbols: &'a Symbols, work: u64) -> Self {
        Self {
            symbols,
            search: BooleanSearch::new(),
            theory: Theory::new(work),
            atoms: vec![None],
            atom_lits: BTreeMap::new(),
            gates: HashMap::new(),
            formula_lits: HashMap::new(),
            term_values: HashMap::new(),
            int_vars: BTreeMap::new(),
            bool_lits: BTreeMap::new(),
            apps: Vec::new(),
            array_indexes: Vec::new(),
            array_equalities: Vec::new(),
            array_definitions: BTreeMap::new(),
            cells: HashMap::new(),
            lengths: HashMap::new(),
            quotients: HashMap::new(),
            hundredths: HashMap::new(),
        }
    }

    fn assert_formula(&mut self, formula: &Formula) -> Result<(), Stop> {
        self.array_definitions = define_arrays(formula, self.symbols);
        let root = self.formula(formula)?;
        self.require(vec![root]);
        // Congruence between array arguments adds array equalities, and those add cell reads.
        self.require_congruence(|function| matches!(function, Function::Named(_)))?;
        self.require_array_equalities()?;
        self.require_congruence(|function| matches!(function, Function::Cell(_)))?;
        self.require_bound_order();
        Ok(())
    }

    fn require(&mut self, clause: Vec<Lit>) {
        self.search.add_clause(clause);
    }

    fn new_bool(&mut self, atom: Option<(usize, i128)>) -> Lit {
        self.atoms.push(atom);
        self.search.new_var()
    }

    fn fresh(&mut self) -> Linear {
        Linear::var(self.theory.new_var())
    }

    fn at_most_zero(&mut self, expr: &Linear) -> Result<Lit, Stop> {
        Ok(match self.theory.reduce(expr)? {
            Reduced::Constant(true) => Lit::TRUE,
            Reduced::Constant(false) => Lit::FALSE,
            Reduced::Bound(var, Side::Upper, limit) => self.atom(var, limit),
            Reduced::Bound(var, Side::Lower, limit) => {
                !self.atom(var, no_overflow(limit.checked_sub(1))?)
            }
        })
    }

    fn atom(&mut self, var: usize, limit: i128) -> Lit {
        if let Some(&lit) = self.atom_lits.get(&(var, limit)) {
            return lit;
        }
        let lit = self.new_bool(Some((var, limit)));
        self.atom_lits.insert((var, limit), lit);
        lit
    }

    fn at_most(&mut self, a: &Linear, b: &Linear) -> Result<Lit, Stop> {
        let difference = no_overflow(a.minus(b))?;
        self.at_most_zero(&difference)
    }

    fn less(&mut self, a: &Linear, b: &Linear) -> Result<Lit, Stop> {
        Ok(!self.at_most(b, a)?)
    }

    fn equal(&mut self, a: &Linear, b: &Linear) -> Result<Lit, Stop> {
        let not_above = self.at_most(a, b)?;
        let not_below = self.at_most(b, a)?;
        Ok(self.all(vec![not_above, not_below]))
    }

    fn all(&mut self, mut lits: Vec<Lit>) -> Lit {
        lits.sort_unstable();
        lits.dedup();
        lits.retain(|&lit| lit != Lit::TRUE);
        let is_impossible =
            lits.contains(&Lit::FALSE) || lits.windows(2).any(|pair| pair[0] == !pair[1]);
        if is_impossible {
            return Lit::FALSE;
        }
        match lits.as_slice() {
            [] => return Lit::TRUE,
            [only] => return *only,
            _ => {}
        }
        if let Some(&gate) = self.gates.get(&lits) {
            return gate;
        }
        let gate = self.new_bool(None);
        for &lit in &lits {
            self.require(vec![!gate, lit]);
        }
        self.require(
            lits.iter()
                .map(|&lit| !lit)
                .chain(std::iter::once(gate))
                .collect(),
        );
        self.gates.insert(lits, gate);
        gate
    }

    fn any(&mut self, lits: Vec<Lit>) -> Lit {
        !self.all(lits.into_iter().map(|lit| !lit).collect())
    }

    fn formula(&mut self, formula: &Formula) -> Result<Lit, Stop> {
        if let Some(&lit) = self.formula_lits.get(formula) {
            return Ok(lit);
        }
        let lit = match formula {
            Formula::True => Lit::TRUE,
            Formula::False => Lit::FALSE,
            Formula::BoolVar(name) => self.bool_var(name),
            Formula::Eq(a, b) => self.equality(a, b)?,
            Formula::Neq(a, b) => !self.equality(a, b)?,
            Formula::Lt(a, b) => self.compare(a, b, Self::less)?,
            Formula::Lte(a, b) => self.compare(a, b, Self::at_most)?,
            Formula::Gt(a, b) => !self.compare(a, b, Self::at_most)?,
            Formula::Gte(a, b) => !self.compare(a, b, Self::less)?,
            Formula::Not(inner) => !self.formula(inner)?,
            Formula::And(parts) => {
                let lits = self.formulas(parts)?;
                self.all(lits)
            }
            Formula::Or(parts) => {
                let lits = self.formulas(parts)?;
                self.any(lits)
            }
            Formula::Implies(a, b) => {
                let (a, b) = (self.formula(a)?, self.formula(b)?);
                self.any(vec![!a, b])
            }
            Formula::Iff(a, b) => {
                let (a, b) = (self.formula(a)?, self.formula(b)?);
                let forward = self.any(vec![!a, b]);
                let backward = self.any(vec![a, !b]);
                self.all(vec![forward, backward])
            }
        };
        self.formula_lits.insert(formula.clone(), lit);
        Ok(lit)
    }

    fn formulas(&mut self, formulas: &[Formula]) -> Result<Vec<Lit>, Stop> {
        formulas.iter().map(|part| self.formula(part)).collect()
    }

    fn equality(&mut self, a: &Term, b: &Term) -> Result<Lit, Stop> {
        if self.symbols.is_array(a) {
            self.array_equality(a, b)
        } else {
            self.compare(a, b, Self::equal)
        }
    }

    fn compare(
        &mut self,
        a: &Term,
        b: &Term,
        relation: fn(&mut Self, &Linear, &Linear) -> Result<Lit, Stop>,
    ) -> Result<Lit, Stop> {
        let (a, b) = (self.term(a)?, self.term(b)?);
        relation(self, &a, &b)
    }

    fn bool_var(&mut self, name: &str) -> Lit {
        if let Some(&lit) = self.bool_lits.get(name) {
            return lit;
        }
        let lit = self.new_bool(None);
        self.bool_lits.insert(name.to_string(), lit);
        lit
    }

    fn term(&mut self, term: &Term) -> Result<Linear, Stop> {
        if let Some(value) = self.term_values.get(term) {
            return Ok(value.clone());
        }
        let value = match term {
            Term::IntConst(value) => Linear::constant(*value),
            Term::Var(name) => self.variable(name)?,
            Term::Neg(inner) => no_overflow(self.term(inner)?.scaled(-1))?,
            Term::Add(a, b) => no_overflow(self.term(a)?.plus(&self.term(b)?))?,
            Term::Sub(a, b) => no_overflow(self.term(a)?.minus(&self.term(b)?))?,
            Term::Mul(a, b) => {
                let (a, b) = (self.term(a)?, self.term(b)?);
                self.product(&a, &b)?
            }
            Term::Div(a, b) => {
                let (a, b) = (self.term(a)?, self.term(b)?);
                self.quotient(&a, &b)?
            }
            Term::Mod(a, b) => {
                let (a, b) = (self.term(a)?, self.term(b)?);
                if b.as_constant() == Some(0) {
                    self.fresh()
                } else {
                    let quotient = self.quotient(&a, &b)?;
                    let whole = self.product(&b, &quotient)?;
                    no_overflow(a.minus(&whole))?
                }
            }
            Term::Ite(cond, a, b) => {
                let cond = self.formula(cond)?;
                let (a, b) = (self.term(a)?, self.term(b)?);
                self.choose(cond, a, b)?
            }
            Term::Clamp { value, low, high } => {
                let (value, low, high) = (self.term(value)?, self.term(low)?, self.term(high)?);
                let is_above = self.less(&high, &value)?;
                let capped = self.choose(is_above, high, value.clone())?;
                let is_below = self.less(&value, &low)?;
                self.choose(is_below, low, capped)?
            }
            Term::PercentRound {
                value,
                rate,
                subtract,
            } => {
                let (value, rate) = (self.term(value)?, self.term(rate)?);
                let direction = if *subtract { -1 } else { 1 };
                let factor = no_overflow(Linear::constant(100).plus_scaled(&rate, direction))?;
                let scaled = no_overflow(self.product(&value, &factor)?.offset(50))?;
                self.floor_hundredth(scaled)?
            }
            Term::App(name, args) => {
                let args = args
                    .iter()
                    .map(|arg| {
                        if self.symbols.is_array(arg) {
                            self.array(arg)?;
                            Ok(Argument::Array(arg.clone()))
                        } else {
                            self.term(arg).map(Argument::Int)
                        }
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                self.application(Function::Named(name.clone()), args)
            }
            Term::Select(array, index) => {
                self.array(array)?;
                let index = self.array_index(index)?;
                self.cell(array, &index)?
            }
            Term::Len(array) => {
                self.array(array)?;
                self.length(array)?
            }
            Term::Store(..) => return Err(Stop::GaveUp(MISPLACED_ARRAY)),
        };
        self.term_values.insert(term.clone(), value.clone());
        Ok(value)
    }

    fn variable(&mut self, name: &str) -> Result<Linear, Stop> {
        if self.symbols.sort_of(name) == VarSort::Bool {
            let flag = self.bool_var(name);
            return self.choose(flag, Linear::constant(1), Linear::constant(0));
        }
        let var = match self.int_vars.get(name) {
            Some(&var) => var,
            None => {
                let var = self.theory.new_var();
                self.int_vars.insert(name.to_string(), var);
                var
            }
        };
        Ok(Linear::var(var))
    }

    fn product(&mut self, a: &Linear, b: &Linear) -> Result<Linear, Stop> {
        no_overflow(a.times(b, |x, y| Some(self.theory.product_var(x, y))))
    }

    fn choose(&mut self, cond: Lit, a: Linear, b: Linear) -> Result<Linear, Stop> {
        if cond == Lit::TRUE || a == b {
            return Ok(a);
        }
        if cond == Lit::FALSE {
            return Ok(b);
        }
        let result = self.fresh();
        self.require_equal_when(&[cond], &result, &a)?;
        self.require_equal_when(&[!cond], &result, &b)?;
        Ok(result)
    }

    fn require_at_most_when(
        &mut self,
        conditions: &[Lit],
        a: &Linear,
        b: &Linear,
    ) -> Result<(), Stop> {
        let holds = self.at_most(a, b)?;
        self.require(
            conditions
                .iter()
                .map(|&condition| !condition)
                .chain(std::iter::once(holds))
                .collect(),
        );
        Ok(())
    }

    fn require_equal_when(
        &mut self,
        conditions: &[Lit],
        a: &Linear,
        b: &Linear,
    ) -> Result<(), Stop> {
        self.require_at_most_when(conditions, a, b)?;
        self.require_at_most_when(conditions, b, a)
    }

    /// `floor(value / 100)` as the unique q with `100q <= value <= 100q + 99`.
    fn floor_hundredth(&mut self, value: Linear) -> Result<Linear, Stop> {
        if let Some(constant) = value.as_constant() {
            return Ok(Linear::constant(constant.div_euclid(100)));
        }
        if let Some(known) = self.hundredths.get(&value) {
            return Ok(known.clone());
        }
        let result = self.fresh();
        let start = no_overflow(result.scaled(100))?;
        let end = no_overflow(start.offset(99))?;
        self.require_at_most_when(&[], &start, &value)?;
        self.require_at_most_when(&[], &value, &end)?;
        self.hundredths.insert(value, result.clone());
        Ok(result)
    }

    /// Division truncating toward zero. A zero divisor leaves the result unconstrained.
    fn quotient(&mut self, a: &Linear, b: &Linear) -> Result<Linear, Stop> {
        if let (Some(a), Some(b)) = (a.as_constant(), b.as_constant())
            && b != 0
        {
            return Ok(Linear::constant(no_overflow(a.checked_div(b))?));
        }
        let key = (a.clone(), b.clone());
        if let Some(known) = self.quotients.get(&key) {
            return Ok(known.clone());
        }
        let quotient = self.fresh();
        self.quotients.insert(key, quotient.clone());

        let zero = Linear::constant(0);
        let one = Linear::constant(1);
        let whole = self.product(b, &quotient)?;
        let remainder = no_overflow(a.minus(&whole))?;
        let is_nonnegative = self.at_most(&zero, a)?;
        let divisor_is_positive = self.at_most(&one, b)?;
        let divisor_is_negative = self.at_most(b, &Linear::constant(-1))?;

        for (divisor_sign, divisor) in [
            (divisor_is_positive, b.clone()),
            (divisor_is_negative, no_overflow(b.scaled(-1))?),
        ] {
            if divisor_sign == Lit::FALSE {
                continue;
            }
            let largest = no_overflow(divisor.offset(-1))?;
            let smallest = no_overflow(largest.scaled(-1))?;
            let dividend_magnitude = [(is_nonnegative, 1), (!is_nonnegative, -1)];

            self.require_at_most_when(&[divisor_sign], &remainder, &largest)?;
            self.require_at_most_when(&[divisor_sign], &smallest, &remainder)?;
            for (dividend_sign, direction) in dividend_magnitude {
                let conditions = [divisor_sign, dividend_sign];
                let signed_remainder = no_overflow(remainder.scaled(direction))?;
                self.require_at_most_when(&conditions, &zero, &signed_remainder)?;

                let same_direction = if divisor_sign == divisor_is_positive {
                    direction
                } else {
                    -direction
                };
                let magnitude = no_overflow(quotient.scaled(same_direction))?;
                let dividend = no_overflow(a.scaled(direction))?;
                self.require_at_most_when(&conditions, &zero, &magnitude)?;
                self.require_at_most_when(&conditions, &magnitude, &dividend)?;
            }
        }
        Ok(quotient)
    }

    fn application(&mut self, function: Function, args: Vec<Argument>) -> Linear {
        let known = self
            .apps
            .iter()
            .find(|app| app.function == function && app.args == args);
        if let Some(app) = known {
            return app.result.clone();
        }
        let result = self.fresh();
        self.apps.push(EncodedApp {
            function,
            args,
            result: result.clone(),
        });
        result
    }

    /// Equal arguments give equal results for every pair of applications of one function.
    fn require_congruence(&mut self, is_covered: fn(&Function) -> bool) -> Result<(), Stop> {
        let apps: Vec<EncodedApp> = self
            .apps
            .iter()
            .filter(|app| is_covered(&app.function))
            .cloned()
            .collect();
        for (index, first) in apps.iter().enumerate() {
            for second in &apps[index + 1..] {
                if first.function != second.function || first.args.len() != second.args.len() {
                    continue;
                }
                let same_args = first
                    .args
                    .iter()
                    .zip(&second.args)
                    .map(|(a, b)| match (a, b) {
                        (Argument::Int(a), Argument::Int(b)) => self.equal(a, b),
                        (Argument::Array(a), Argument::Array(b)) => self.array_equality(a, b),
                        (Argument::Int(_), Argument::Array(_))
                        | (Argument::Array(_), Argument::Int(_)) => Ok(Lit::FALSE),
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                self.require_equal_when(&same_args, &first.result, &second.result)?;
            }
        }
        Ok(())
    }

    /// Encodes every index, value, and condition inside an array term, including those that no read
    /// reaches. The model then assigns every application, and array equality knows every index.
    fn array(&mut self, array: &Term) -> Result<(), Stop> {
        match array {
            Term::Var(_) => Ok(()),
            Term::Store(base, index, value) => {
                self.array(base)?;
                self.array_index(index)?;
                self.term(value).map(|_| ())
            }
            Term::Ite(cond, a, b) => {
                self.formula(cond)?;
                self.array(a)?;
                self.array(b)
            }
            _ => Err(Stop::GaveUp(MISPLACED_ARRAY)),
        }
    }

    fn array_index(&mut self, index: &Term) -> Result<Linear, Stop> {
        let index = self.term(index)?;
        if !self.array_indexes.contains(&index) {
            self.array_indexes.push(index.clone());
        }
        Ok(index)
    }

    /// Reads one cell. A store answers at its own index and passes other indexes to its base.
    fn cell(&mut self, array: &Term, index: &Linear) -> Result<Linear, Stop> {
        let key = (array.clone(), index.clone());
        if let Some(known) = self.cells.get(&key) {
            return Ok(known.clone());
        }
        self.theory.spend(1)?;
        let value = match array {
            Term::Var(name) => match self.array_definitions.get(name).cloned() {
                Some(definition) => self.cell(&definition, index)?,
                None => self.application(
                    Function::Cell(name.clone()),
                    vec![Argument::Int(index.clone())],
                ),
            },
            Term::Store(base, at, value) => {
                let at = self.term(at)?;
                let is_written = self.equal(&at, index)?;
                let written = self.term(value)?;
                if is_written == Lit::TRUE {
                    written
                } else {
                    let original = self.cell(base, index)?;
                    self.choose(is_written, written, original)?
                }
            }
            Term::Ite(cond, a, b) => {
                let cond = self.formula(cond)?;
                let (a, b) = (self.cell(a, index)?, self.cell(b, index)?);
                self.choose(cond, a, b)?
            }
            _ => return Err(Stop::GaveUp(MISPLACED_ARRAY)),
        };
        self.cells.insert(key, value.clone());
        Ok(value)
    }

    fn length(&mut self, array: &Term) -> Result<Linear, Stop> {
        if let Some(known) = self.lengths.get(array) {
            return Ok(known.clone());
        }
        let length = match array {
            Term::Var(name) => match self.array_definitions.get(name).cloned() {
                Some(definition) => self.length(&definition)?,
                None => {
                    let length = self.application(Function::Length(name.clone()), Vec::new());
                    self.require_at_most_when(&[], &Linear::constant(0), &length)?;
                    length
                }
            },
            Term::Store(base, _, _) => self.length(base)?,
            Term::Ite(cond, a, b) => {
                let cond = self.formula(cond)?;
                let (a, b) = (self.length(a)?, self.length(b)?);
                self.choose(cond, a, b)?
            }
            _ => return Err(Stop::GaveUp(MISPLACED_ARRAY)),
        };
        self.lengths.insert(array.clone(), length.clone());
        Ok(length)
    }

    /// Names the equality. `require_array_equalities` gives it its meaning.
    fn array_equality(&mut self, a: &Term, b: &Term) -> Result<Lit, Stop> {
        self.array(a)?;
        self.array(b)?;
        if a == b || self.is_definition(a, b) || self.is_definition(b, a) {
            return Ok(Lit::TRUE);
        }
        let known = self.array_equalities.iter().find(|known| {
            (&known.left, &known.right) == (a, b) || (&known.left, &known.right) == (b, a)
        });
        if let Some(known) = known {
            return Ok(known.holds);
        }
        let holds = self.new_bool(None);
        self.array_equalities.push(ArrayEquality {
            left: a.clone(),
            right: b.clone(),
            holds,
        });
        Ok(holds)
    }

    fn is_definition(&self, variable: &Term, value: &Term) -> bool {
        matches!(variable, Term::Var(name) if self.array_definitions.get(name) == Some(value))
    }

    /// Unequal arrays differ in length or at some index, so each inequality gets a fresh index that
    /// witnesses it. Equal arrays agree at every index the query mentions, witnesses included. All
    /// other cells are free, so a model may leave them 0 and both directions stay exact.
    fn require_array_equalities(&mut self) -> Result<(), Stop> {
        if self.array_equalities.is_empty() {
            return Ok(());
        }
        // An equality that the formula already settles needs only one of the two directions.
        if self.search.propagate().is_some() {
            self.require(Vec::new());
            return Ok(());
        }
        let equalities = self.array_equalities.clone();
        let settled: Vec<Option<bool>> = equalities
            .iter()
            .map(|equality| self.search.value(equality.holds))
            .collect();
        for (ArrayEquality { left, right, holds }, settled) in equalities.iter().zip(&settled) {
            if *settled == Some(true) {
                continue;
            }
            let witness = self.fresh();
            self.array_indexes.push(witness.clone());
            let (left_length, right_length) = (self.length(left)?, self.length(right)?);
            let same_length = self.equal(&left_length, &right_length)?;
            let (left_cell, right_cell) = (self.cell(left, &witness)?, self.cell(right, &witness)?);
            let same_cell = self.equal(&left_cell, &right_cell)?;
            self.require(vec![*holds, !same_length, !same_cell]);
        }
        let indexes = self.array_indexes.clone();
        for (ArrayEquality { left, right, holds }, settled) in equalities.iter().zip(&settled) {
            if *settled == Some(false) {
                continue;
            }
            let (left_length, right_length) = (self.length(left)?, self.length(right)?);
            self.require_equal_when(&[*holds], &left_length, &right_length)?;
            for index in &indexes {
                let (left_cell, right_cell) = (self.cell(left, index)?, self.cell(right, index)?);
                self.require_equal_when(&[*holds], &left_cell, &right_cell)?;
            }
        }
        Ok(())
    }

    /// `x <= 3` implies `x <= 5`. Stating this up front spares the simplex from finding it.
    fn require_bound_order(&mut self) {
        let atoms: Vec<((usize, i128), Lit)> = self
            .atom_lits
            .iter()
            .map(|(&atom, &lit)| (atom, lit))
            .collect();
        for pair in atoms.windows(2) {
            let ((first_var, _), tighter) = pair[0];
            let ((second_var, _), looser) = pair[1];
            if first_var == second_var {
                self.require(vec![!tighter, looser]);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Engine: the combined search
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy)]
struct Limits {
    conflicts: usize,
    nodes_per_check: usize,
    abandoned_checks: usize,
    work: u64,
}

const FULL_LIMITS: Limits = Limits {
    conflicts: 20_000,
    nodes_per_check: 4_096,
    abandoned_checks: 16,
    work: 20_000_000,
};

const MINIMIZER_LIMITS: Limits = Limits {
    conflicts: 1_000,
    nodes_per_check: 512,
    abandoned_checks: 4,
    work: 1_000_000,
};

const MAX_BRANCH_DEPTH: usize = 200;

enum Outcome {
    Sat(Assignment),
    Unsat,
    Unknown(&'static str),
}

enum Branch {
    Infeasible(Core),
    Model(Assignment),
    GaveUp(&'static str),
}

struct Engine<'a> {
    formula: &'a Formula,
    encoder: Encoder<'a>,
    limits: Limits,
    /// Trail position up to which bounds have been asserted in the theory.
    synced: usize,
    replaced_bounds: Vec<(usize, Side, Option<Bound>)>,
    bound_level_starts: Vec<usize>,
    nodes: usize,
    next_branch_marker: u32,
}

impl<'a> Engine<'a> {
    fn solve(formula: &'a Formula, symbols: &'a Symbols, limits: Limits) -> Outcome {
        let mut encoder = Encoder::new(symbols, limits.work);
        match encoder.assert_formula(formula) {
            Ok(()) => {}
            Err(Stop::GaveUp(reason)) => return Outcome::Unknown(reason),
            Err(Stop::Conflict(_)) => return Outcome::Unsat,
        }
        let engine = Self {
            formula,
            encoder,
            limits,
            synced: 0,
            replaced_bounds: Vec::new(),
            bound_level_starts: Vec::new(),
            nodes: 0,
            next_branch_marker: Lit::FIRST_BRANCH,
        };
        engine.run()
    }

    fn run(mut self) -> Outcome {
        if self.encoder.search.is_contradictory {
            return Outcome::Unsat;
        }
        let mut conflicts = 0;
        let mut abandoned = 0;
        let mut incomplete: Option<&'static str> = None;
        loop {
            let conflict = match self.encoder.search.propagate() {
                Some(clause) => Some(clause),
                None => match self.sync_theory() {
                    Ok(()) => None,
                    Err(Stop::Conflict(core)) => Some(negate(&core)),
                    Err(Stop::GaveUp(reason)) => return Outcome::Unknown(reason),
                },
            };
            let conflict = match conflict {
                Some(clause) => clause,
                None => {
                    if let Some(decision) = self.encoder.search.next_decision() {
                        self.bound_level_starts.push(self.replaced_bounds.len());
                        self.encoder.search.decide(decision);
                        continue;
                    }
                    self.nodes = 0;
                    match self.branch(self.encoder.theory.clone(), 0) {
                        Branch::Model(model) => return Outcome::Sat(model),
                        Branch::Infeasible(core) => negate(&core),
                        Branch::GaveUp(reason) => {
                            incomplete.get_or_insert(reason);
                            abandoned += 1;
                            if abandoned >= self.limits.abandoned_checks {
                                return Outcome::Unknown(reason);
                            }
                            negate(&self.encoder.search.decisions())
                        }
                    }
                }
            };
            conflicts += 1;
            if conflicts > self.limits.conflicts {
                return Outcome::Unknown(BRANCH_LIMIT);
            }
            if !self.resolve(conflict) {
                return incomplete.map_or(Outcome::Unsat, Outcome::Unknown);
            }
        }
    }

    /// Asserts the bounds of newly assigned literals and restores rational feasibility.
    fn sync_theory(&mut self) -> Result<(), Stop> {
        while let Some(&lit) = self.encoder.search.trail.get(self.synced) {
            self.synced += 1;
            let Some((var, limit)) = self.encoder.atoms[lit.var()] else {
                continue;
            };
            let (side, value) = if lit.is_positive() {
                (Side::Upper, limit)
            } else {
                (Side::Lower, no_overflow(limit.checked_add(1))?)
            };
            let why = Rc::new(Core::from([lit]));
            if let Some(replaced) = self.encoder.theory.tighten(var, side, value, &why)? {
                self.replaced_bounds.push((var, side, replaced));
            }
        }
        self.encoder.theory.check()
    }

    /// Learns from a clause whose literals are all false. Returns false at a root contradiction.
    fn resolve(&mut self, conflict: Vec<Lit>) -> bool {
        let search = &self.encoder.search;
        let level = conflict
            .iter()
            .map(|lit| search.levels[lit.var()])
            .max()
            .unwrap_or(0);
        if level == 0 {
            return false;
        }
        self.backtrack(level);
        let (learned, level) = self.encoder.search.learn(conflict);
        self.backtrack(level);
        let asserting = learned[0];
        let reason = (learned.len() > 1).then(|| self.encoder.search.attach(learned));
        self.encoder.search.assign(asserting, reason);
        true
    }

    fn backtrack(&mut self, level: usize) {
        if level >= self.encoder.search.level() {
            return;
        }
        self.encoder.search.backtrack(level);
        self.synced = self.synced.min(self.encoder.search.trail.len());
        let start = self.bound_level_starts[level];
        self.bound_level_starts.truncate(level);
        while self.replaced_bounds.len() > start {
            if let Some((var, side, bound)) = self.replaced_bounds.pop() {
                self.encoder.theory.set_bound(var, side, bound);
            }
        }
    }

    /// Searches for an integer point that satisfies every asserted bound and product.
    fn branch(&mut self, mut theory: Theory, depth: usize) -> Branch {
        self.nodes += 1;
        if self.nodes > self.limits.nodes_per_check || depth > MAX_BRANCH_DEPTH {
            return Branch::GaveUp(BRANCH_LIMIT);
        }
        let split = match self.relax(&mut theory) {
            Ok(Relaxed::Model(model)) => return Branch::Model(model),
            Ok(Relaxed::Split(split)) => split,
            Err(Stop::Conflict(core)) => return Branch::Infeasible(core),
            Err(Stop::GaveUp(reason)) => return Branch::GaveUp(reason),
        };

        let marker = Lit(self.next_branch_marker);
        self.next_branch_marker = self
            .next_branch_marker
            .wrapping_add(1)
            .max(Lit::FIRST_BRANCH);
        let why = Rc::new(Core::from([marker]));
        let mut combined = Core::new();
        let mut gave_up = None;
        for (lower, upper) in split.ranges {
            let mut child = theory.clone();
            let bounds = [(Side::Lower, lower), (Side::Upper, upper)];
            let narrowed = bounds
                .into_iter()
                .try_for_each(|(side, value)| match value {
                    Some(value) => child.tighten(split.var, side, value, &why).map(|_| ()),
                    None => Ok(()),
                });
            let result = match narrowed {
                Ok(()) => self.branch(child, depth + 1),
                Err(Stop::Conflict(core)) => Branch::Infeasible(core),
                Err(Stop::GaveUp(reason)) => Branch::GaveUp(reason),
            };
            match result {
                Branch::Model(model) => return Branch::Model(model),
                Branch::GaveUp(reason) => gave_up = Some(reason),
                Branch::Infeasible(core) if !core.contains(&marker) => {
                    return Branch::Infeasible(core);
                }
                Branch::Infeasible(core) => {
                    combined.extend(core.into_iter().filter(|&lit| lit != marker));
                }
            }
        }
        gave_up.map_or(Branch::Infeasible(combined), Branch::GaveUp)
    }

    fn relax(&self, theory: &mut Theory) -> Result<Relaxed, Stop> {
        const MAX_CUT_ROUNDS: usize = 12;
        theory.spend(theory.rows.values().map(BTreeMap::len).sum::<usize>() + 1)?;
        theory.propagate()?;
        for _ in 0..MAX_CUT_ROUNDS {
            theory.check()?;
            if let Some(model) = self.confirmed_model(theory) {
                return Ok(Relaxed::Model(model));
            }
            if !theory.add_product_cuts()? {
                break;
            }
        }
        theory.check()?;
        if let Some(model) = self.confirmed_model(theory) {
            return Ok(Relaxed::Model(model));
        }
        if theory.value.iter().any(|value| !value.is_integer()) {
            theory.check_divisibility()?;
            return Ok(Relaxed::Split(split_fraction(theory)?));
        }
        match split_product(theory)? {
            Some(split) => Ok(Relaxed::Split(split)),
            None => Err(Stop::GaveUp(UNDEFINED_MODEL)),
        }
    }

    /// Rounds the current point and keeps it only when the original formula holds there.
    fn confirmed_model(&self, theory: &Theory) -> Option<Assignment> {
        let encoder = &self.encoder;
        let mut model = encoder.symbols.default_assignment();
        for (name, value) in &mut model.ints {
            if let Some(&var) = encoder.int_vars.get(name) {
                *value = theory.value[var].floor();
            }
        }
        for (name, value) in &mut model.bools {
            if let Some(&lit) = encoder.bool_lits.get(name) {
                *value = encoder.search.value(lit) == Some(true);
            }
        }
        for (app, value) in &mut model.apps {
            if let Some(result) = encoder.term_values.get(app) {
                *value = theory.evaluate(result)?.floor();
            }
        }
        for EncodedApp {
            function,
            args,
            result,
        } in &encoder.apps
        {
            let value = theory.evaluate(result)?.floor();
            match (function, args.as_slice()) {
                (Function::Cell(name), [Argument::Int(index)]) => {
                    let index = theory.evaluate(index)?.floor();
                    model = with_array(&model, name, |array| array.with_cell(index, value));
                }
                (Function::Length(name), _) => {
                    model = with_array(&model, name, |array| array.with_length(value));
                }
                _ => {}
            }
        }
        let defined = encoder
            .array_definitions
            .iter()
            .map(|(name, definition)| {
                let value = self.array_value(definition, theory, &model)?;
                Some((name.clone(), value))
            })
            .collect::<Option<Vec<_>>>()?;
        model.arrays.extend(defined);
        model.satisfies(self.formula).then_some(model)
    }

    /// The value of an array term at the current point, with every defined variable expanded.
    fn array_value(&self, array: &Term, theory: &Theory, model: &Assignment) -> Option<ArrayValue> {
        let encoder = &self.encoder;
        let number = |term: &Term| Some(theory.evaluate(encoder.term_values.get(term)?)?.floor());
        match array {
            Term::Var(name) => match encoder.array_definitions.get(name) {
                Some(definition) => self.array_value(definition, theory, model),
                None => model.arrays.get(name).cloned(),
            },
            Term::Store(base, index, value) => Some(
                self.array_value(base, theory, model)?
                    .with_cell(number(index)?, number(value)?),
            ),
            Term::Ite(cond, a, b) => {
                let cond = encoder.search.value(*encoder.formula_lits.get(&**cond)?)?;
                self.array_value(if cond { a } else { b }, theory, model)
            }
            _ => None,
        }
    }
}

fn negate(core: &Core) -> Vec<Lit> {
    core.iter().map(|&lit| !lit).collect()
}

enum Relaxed {
    Model(Assignment),
    Split(Split),
}

/// Ranges that together cover every remaining value of `var`.
struct Split {
    var: usize,
    ranges: Vec<(Option<i128>, Option<i128>)>,
}

/// Splits around a fractional value. When every fractional variable is unbounded, splits a small
/// combination linked to one instead, such as the remainder in `x - 3q = r`. Fixing `r` lets the
/// divisibility check decide cases on which plain branching would never end.
fn split_fraction(theory: &Theory) -> Result<Split, Stop> {
    const SMALL_WIDTH: i128 = 128;
    let is_fractional = |var: usize| !theory.value[var].is_integer();
    let fractional = (0..theory.value.len()).filter(|&var| is_fractional(var));
    let bounded = fractional
        .clone()
        .filter_map(|var| Some((theory.width(var)?, var)))
        .min();
    if bounded.is_none() {
        let linked = linked_vars(theory, fractional.clone().collect());
        let related = theory
            .forms
            .iter()
            .filter(|form| linked.contains(&form.var))
            .filter_map(|form| Some((theory.width(form.var)?, form.var)))
            .filter(|&(width, _)| width > 0 && width <= SMALL_WIDTH)
            .min();
        if let Some((width, var)) = related
            && let Some(lower) = theory.bound(var, Side::Lower)
        {
            let middle = no_overflow(lower.value.checked_add((width - 1) / 2))?;
            return Ok(split_after(var, middle));
        }
    }
    let var = bounded
        .map(|(_, var)| var)
        .or_else(|| fractional.clone().next())
        .ok_or(Stop::GaveUp(UNDEFINED_MODEL))?;
    let mut split = split_after(var, theory.value[var].floor());
    if theory.value[var].is_negative() {
        split.ranges.reverse();
    }
    Ok(split)
}

/// Every variable reachable from `vars` through shared forms.
fn linked_vars(theory: &Theory, mut vars: BTreeSet<usize>) -> BTreeSet<usize> {
    loop {
        let size = vars.len();
        for form in &theory.forms {
            if vars.contains(&form.var) || form.coefs.keys().any(|var| vars.contains(var)) {
                vars.insert(form.var);
                vars.extend(form.coefs.keys());
            }
        }
        if vars.len() == size {
            return vars;
        }
    }
}

fn split_after(var: usize, last: i128) -> Split {
    Split {
        var,
        ranges: vec![(None, Some(last)), (Some(last.saturating_add(1)), None)],
    }
}

/// Splits a factor of a product that the current integer point breaks. The first range fixes the
/// factor, which makes the product linear.
fn split_product(theory: &Theory) -> Result<Option<Split>, Stop> {
    let Some(product) = theory
        .products
        .iter()
        .find(|&&product| !theory.product_holds(product))
    else {
        return Ok(None);
    };
    let var = [product.left, product.right]
        .into_iter()
        .filter(|&var| theory.fixed_value(var).is_none())
        .min_by_key(|&var| theory.width(var).unwrap_or(i128::MAX))
        .ok_or(Stop::GaveUp(BRANCH_LIMIT))?;
    let value = theory.value[var].floor();
    let lower = theory.bound(var, Side::Lower).map(|bound| bound.value);
    let upper = theory.bound(var, Side::Upper).map(|bound| bound.value);
    let mut rest = Vec::new();
    if lower.is_none_or(|lower| lower < value) {
        rest.push((lower, Some(no_overflow(value.checked_sub(1))?)));
    }
    if upper.is_none_or(|upper| value < upper) {
        rest.push((Some(no_overflow(value.checked_add(1))?), upper));
    }
    if let [(Some(low), Some(high))] = rest[..]
        && low < high
    {
        let middle = low + no_overflow(high.checked_sub(low))? / 2;
        rest = vec![(Some(low), Some(middle)), (Some(middle + 1), Some(high))];
    }
    let ranges = std::iter::once((Some(value), Some(value)))
        .chain(rest)
        .collect();
    Ok(Some(Split { var, ranges }))
}

// ---------------------------------------------------------------------------
// Built-in entry point and counterexample minimization
// ---------------------------------------------------------------------------

fn check_sat_builtin(formula: &Formula, symbols: &Symbols) -> SatResult {
    match Engine::solve(formula, symbols, FULL_LIMITS) {
        Outcome::Unsat => SatResult::Unsat,
        Outcome::Sat(model) => {
            let model = find_small_model(formula, symbols, &model).unwrap_or(model);
            SatResult::Sat(shrink(formula, model).to_counterexample(symbols))
        }
        Outcome::Unknown(reason) => match sample_models(formula, symbols) {
            Some(model) => SatResult::Sat(shrink(formula, model).to_counterexample(symbols)),
            None => SatResult::Unknown(reason.to_string()),
        },
    }
}

/// Solves again inside growing boxes around zero, so linked variables shrink together.
fn find_small_model(
    formula: &Formula,
    symbols: &Symbols,
    model: &Assignment,
) -> Option<Assignment> {
    let unknowns: Vec<Term> = symbols
        .used_of_sort(VarSort::Int)
        .cloned()
        .map(Term::Var)
        .chain(symbols.apps.iter().cloned())
        .chain(symbols.array_reads.iter().cloned())
        .collect();
    let largest = model.largest_magnitude();
    [1i128, 10, 100, 1_000]
        .into_iter()
        .take_while(|limit| limit.unsigned_abs() < largest)
        .find_map(|limit| {
            let mut parts = vec![formula.clone()];
            for unknown in &unknowns {
                parts.push(Formula::Lte(Term::IntConst(-limit), unknown.clone()));
                parts.push(Formula::Lte(unknown.clone(), Term::IntConst(limit)));
            }
            match Engine::solve(&Formula::And(parts), symbols, MINIMIZER_LIMITS) {
                Outcome::Sat(model) => Some(model),
                Outcome::Unsat | Outcome::Unknown(_) => None,
            }
        })
}

/// Moves each value toward zero while the formula still holds.
fn shrink(formula: &Formula, mut model: Assignment) -> Assignment {
    const MAX_PASSES: usize = 8;
    let names: Vec<String> = model.ints.keys().cloned().collect();
    let flags: Vec<String> = model.bools.keys().cloned().collect();
    let arrays: Vec<String> = model.arrays.keys().cloned().collect();
    for _ in 0..MAX_PASSES {
        let before = model.clone();
        for name in &names {
            let start = model.ints[name];
            let best = smallest_working(start, |value| {
                with_int(&model, name, value).satisfies(formula)
            });
            model = with_int(&model, name, best);
        }
        for index in 0..model.apps.len() {
            let start = model.apps[index].1;
            let best = smallest_working(start, |value| {
                with_app(&model, index, value).satisfies(formula)
            });
            model = with_app(&model, index, best);
        }
        for name in &arrays {
            let array = &model.arrays[name];
            let (length, indexes) = (array.length, Vec::from_iter(array.cells.keys().copied()));
            let best = smallest_working(length, |value| {
                with_array(&model, name, |array| array.with_length(value)).satisfies(formula)
            });
            model = with_array(&model, name, |array| array.with_length(best));
            for index in indexes {
                let start = model.arrays[name].cell(index);
                let best = smallest_working(start, |value| {
                    with_array(&model, name, |array| array.with_cell(index, value))
                        .satisfies(formula)
                });
                model = with_array(&model, name, |array| array.with_cell(index, best));
            }
        }
        for name in &flags {
            let mut candidate = model.clone();
            candidate.bools.insert(name.clone(), false);
            if candidate.satisfies(formula) {
                model = candidate;
            }
        }
        if model == before {
            break;
        }
    }
    model
}

fn with_int(model: &Assignment, name: &str, value: i128) -> Assignment {
    let mut changed = model.clone();
    changed.ints.insert(name.to_string(), value);
    changed
}

fn with_app(model: &Assignment, index: usize, value: i128) -> Assignment {
    let mut changed = model.clone();
    changed.apps[index].1 = value;
    changed
}

fn with_array(
    model: &Assignment,
    name: &str,
    change: impl FnOnce(ArrayValue) -> ArrayValue,
) -> Assignment {
    let mut changed = model.clone();
    let array = changed.arrays.remove(name).unwrap_or_default();
    changed.arrays.insert(name.to_string(), change(array));
    changed
}

/// Binary search for a value near zero that still works, starting from one that does.
fn smallest_working(start: i128, works: impl Fn(i128) -> bool) -> i128 {
    if let Some(value) = [0i128, 1, -1]
        .into_iter()
        .filter(|value| value.unsigned_abs() < start.unsigned_abs())
        .find(|&value| works(value))
    {
        return value;
    }
    let mut best = match start.checked_neg() {
        Some(positive) if start < 0 && works(positive) => positive,
        _ => start,
    };
    let mut failing = 0i128;
    while best.abs_diff(failing) > 1 {
        let middle = failing + (best - failing) / 2;
        if works(middle) {
            best = middle;
        } else {
            failing = middle;
        }
    }
    best
}

/// Last resort after the search gave up: evaluates the formula on boundary values.
fn sample_models(formula: &Formula, symbols: &Symbols) -> Option<Assignment> {
    const MAX_SAMPLES: usize = 20_000;
    let mut pool: Vec<i128> = symbols
        .constants
        .iter()
        .flat_map(|&constant| {
            [
                constant.saturating_sub(1),
                constant,
                constant.saturating_add(1),
            ]
        })
        .chain([0, 1, -1, 2, 100, 101])
        .collect();
    pool.sort_by_key(|value| (value.unsigned_abs(), *value < 0));
    pool.dedup();

    let base = symbols.default_assignment();
    let sizes: Vec<usize> = base
        .ints
        .keys()
        .map(|_| pool.len())
        .chain(base.apps.iter().map(|_| pool.len()))
        .chain(base.bools.keys().map(|_| 2))
        .collect();
    let mut choice = vec![0usize; sizes.len()];
    for _ in 0..MAX_SAMPLES {
        let mut model = base.clone();
        let mut picks = choice.iter();
        for (value, &pick) in model.ints.values_mut().zip(&mut picks) {
            *value = pool[pick];
        }
        for ((_, value), &pick) in model.apps.iter_mut().zip(&mut picks) {
            *value = pool[pick];
        }
        for (value, &pick) in model.bools.values_mut().zip(&mut picks) {
            *value = pick == 1;
        }
        if model.satisfies(formula) {
            return Some(model);
        }
        let position = (0..sizes.len()).find(|&index| choice[index] + 1 < sizes[index])?;
        choice[..position].fill(0);
        choice[position] += 1;
    }
    None
}

// ---------------------------------------------------------------------------
// SMT-LIB2 export
// ---------------------------------------------------------------------------

/// Renders the query as standard SMT-LIB2, ending in `(check-sat)` and `(get-model)`.
pub fn to_smtlib2(formula: &Formula, vars: &BTreeMap<String, VarSort>) -> String {
    match Symbols::collect(formula, vars) {
        Ok(symbols) => SmtLib::new(&symbols).script(formula),
        Err(reason) => format!("; {reason}\n"),
    }
}

const TRUNCATED_DIV: &str = "clarity.div";
const TRUNCATED_MOD: &str = "clarity.mod";
const ARRAY_LENGTH: &str = "clarity_len";
const INT_SORT: &str = "Int";
const ARRAY_SORT: &str = "(Array Int Int)";

/// Maps source names to SMT-LIB symbols that are unique and never shadow a theory symbol.
struct SmtLib<'a> {
    symbols: &'a Symbols,
    vars: BTreeMap<String, String>,
    /// Keyed by name and argument sorts.
    functions: BTreeMap<(String, Vec<&'static str>), String>,
}

impl<'a> SmtLib<'a> {
    fn new(symbols: &'a Symbols) -> Self {
        let mut taken =
            BTreeSet::from([TRUNCATED_DIV, TRUNCATED_MOD, ARRAY_LENGTH].map(str::to_string));
        let vars = symbols
            .declared
            .keys()
            .map(|name| (name.clone(), claim_symbol(name, &mut taken)))
            .collect();
        let mut functions = BTreeMap::new();
        for app in &symbols.apps {
            if let Term::App(name, args) = app {
                functions
                    .entry((name.clone(), Self::argument_sorts(symbols, args)))
                    .or_insert_with(|| claim_symbol(name, &mut taken));
            }
        }
        Self {
            symbols,
            vars,
            functions,
        }
    }

    fn argument_sorts(symbols: &Symbols, args: &[Term]) -> Vec<&'static str> {
        args.iter()
            .map(|arg| {
                if symbols.is_array(arg) {
                    ARRAY_SORT
                } else {
                    INT_SORT
                }
            })
            .collect()
    }

    /// Lengths are at least zero, and a store keeps the length of its base.
    fn length_axioms(&self) -> Vec<String> {
        if !self.symbols.reads_a_length() {
            return Vec::new();
        }
        let arrays = self
            .vars
            .iter()
            .filter(|(name, _)| self.symbols.sort_of(name) == VarSort::Array)
            .map(|(_, symbol)| format!("(>= ({ARRAY_LENGTH} {}) 0)", quote_symbol(symbol)));
        let stores = self.symbols.stores.iter().map(|store| {
            format!(
                "(= ({ARRAY_LENGTH} {}) {})",
                self.term(store),
                self.length(store)
            )
        });
        arrays.chain(stores).collect()
    }

    fn length(&self, array: &Term) -> String {
        match array {
            Term::Store(base, _, _) => self.length(base),
            _ => format!("({ARRAY_LENGTH} {})", self.term(array)),
        }
    }

    /// The terms whose values complete a model. The variables themselves come from `(get-model)`.
    fn queries(&self) -> Vec<Term> {
        let symbols = self.symbols;
        let indexes: Vec<&Term> = self.array_indexes();
        let mut queries = symbols.apps.clone();
        for name in symbols.used_of_sort(VarSort::Array) {
            let array = Box::new(Term::Var(name.clone()));
            if symbols.reads_a_length() {
                queries.push(Term::Len(array.clone()));
            }
            queries.extend(
                indexes
                    .iter()
                    .map(|&index| Term::Select(array.clone(), Box::new(index.clone()))),
            );
        }
        queries.extend(indexes.into_iter().cloned());
        queries
    }

    fn array_indexes(&self) -> Vec<&Term> {
        self.symbols
            .array_reads
            .iter()
            .chain(&self.symbols.stores)
            .filter_map(|term| match term {
                Term::Select(_, index) | Term::Store(_, index, _) => Some(&**index),
                _ => None,
            })
            .collect()
    }

    fn script(&self, formula: &Formula) -> String {
        let mut assertions = self.length_axioms();
        match formula {
            Formula::And(parts) if !parts.is_empty() => {
                assertions.extend(parts.iter().map(|part| self.formula(part)));
            }
            _ => assertions.push(self.formula(formula)),
        }
        let mut lines = vec!["(set-logic ALL)".to_string()];
        for (name, symbol) in &self.vars {
            let sort = match self.symbols.sort_of(name) {
                VarSort::Int => INT_SORT,
                VarSort::Bool => "Bool",
                VarSort::Array => ARRAY_SORT,
            };
            lines.push(format!("(declare-const {} {sort})", quote_symbol(symbol)));
        }
        if self.symbols.reads_a_length() {
            lines.push(format!("(declare-fun {ARRAY_LENGTH} ({ARRAY_SORT}) Int)"));
        }
        for ((_, args), symbol) in &self.functions {
            lines.push(format!(
                "(declare-fun {} ({}) Int)",
                quote_symbol(symbol),
                args.join(" ")
            ));
        }
        // SMT-LIB division is Euclidean. It agrees with truncation once the dividend is nonnegative.
        for (helper, operator) in [(TRUNCATED_DIV, "div"), (TRUNCATED_MOD, "mod")] {
            let call = format!("({helper} ");
            if assertions.iter().any(|assertion| assertion.contains(&call)) {
                lines.push(format!(
                    "(define-fun {helper} ((a Int) (b Int)) Int \
                     (ite (>= a 0) ({operator} a b) (- ({operator} (- a) b))))"
                ));
            }
        }
        lines.extend(
            assertions
                .iter()
                .map(|assertion| format!("(assert {assertion})")),
        );
        lines.push("(check-sat)".to_string());
        lines.push("(get-model)".to_string());
        lines.join("\n") + "\n"
    }

    fn term(&self, term: &Term) -> String {
        let binary =
            |op: &str, a: &Term, b: &Term| format!("({op} {} {})", self.term(a), self.term(b));
        match term {
            Term::IntConst(value) if *value < 0 => format!("(- {})", value.unsigned_abs()),
            Term::IntConst(value) => value.to_string(),
            Term::Var(name) => {
                let symbol = self.var(name);
                match self.symbols.sort_of(name) {
                    VarSort::Int | VarSort::Array => symbol,
                    VarSort::Bool => format!("(ite {symbol} 1 0)"),
                }
            }
            Term::Neg(inner) => format!("(- {})", self.term(inner)),
            Term::Add(a, b) => binary("+", a, b),
            Term::Sub(a, b) => binary("-", a, b),
            Term::Mul(a, b) => binary("*", a, b),
            Term::Div(a, b) => binary(TRUNCATED_DIV, a, b),
            Term::Mod(a, b) => binary(TRUNCATED_MOD, a, b),
            Term::Ite(cond, a, b) => format!(
                "(ite {} {} {})",
                self.formula(cond),
                self.term(a),
                self.term(b)
            ),
            Term::Clamp { value, low, high } => {
                let (value, low, high) = (self.term(value), self.term(low), self.term(high));
                format!("(ite (< {value} {low}) {low} (ite (> {value} {high}) {high} {value}))")
            }
            Term::PercentRound {
                value,
                rate,
                subtract,
            } => {
                let sign = if *subtract { "-" } else { "+" };
                let (value, rate) = (self.term(value), self.term(rate));
                format!("(div (+ (* {value} ({sign} 100 {rate})) 50) 100)")
            }
            Term::App(name, args) => {
                let symbol = self
                    .functions
                    .get(&(name.clone(), Self::argument_sorts(self.symbols, args)))
                    .map_or_else(|| quote_symbol(name), |symbol| quote_symbol(symbol));
                if args.is_empty() {
                    return symbol;
                }
                let args: Vec<String> = args.iter().map(|arg| self.term(arg)).collect();
                format!("({symbol} {})", args.join(" "))
            }
            Term::Select(array, index) => binary("select", array, index),
            Term::Store(array, index, value) => format!(
                "(store {} {} {})",
                self.term(array),
                self.term(index),
                self.term(value)
            ),
            Term::Len(array) => self.length(array),
        }
    }

    fn formula(&self, formula: &Formula) -> String {
        let compare =
            |op: &str, a: &Term, b: &Term| format!("({op} {} {})", self.term(a), self.term(b));
        let connect = |op: &str, parts: &[Formula], empty: &str| match parts {
            [] => empty.to_string(),
            [only] => self.formula(only),
            _ => {
                let parts: Vec<String> = parts.iter().map(|part| self.formula(part)).collect();
                format!("({op} {})", parts.join(" "))
            }
        };
        match formula {
            Formula::True => "true".to_string(),
            Formula::False => "false".to_string(),
            Formula::BoolVar(name) => self.var(name),
            Formula::Eq(a, b) => compare("=", a, b),
            Formula::Neq(a, b) => format!("(not {})", compare("=", a, b)),
            Formula::Lt(a, b) => compare("<", a, b),
            Formula::Lte(a, b) => compare("<=", a, b),
            Formula::Gt(a, b) => compare(">", a, b),
            Formula::Gte(a, b) => compare(">=", a, b),
            Formula::Not(inner) => format!("(not {})", self.formula(inner)),
            Formula::And(parts) => connect("and", parts, "true"),
            Formula::Or(parts) => connect("or", parts, "false"),
            Formula::Implies(a, b) => format!("(=> {} {})", self.formula(a), self.formula(b)),
            Formula::Iff(a, b) => format!("(= {} {})", self.formula(a), self.formula(b)),
        }
    }

    fn var(&self, name: &str) -> String {
        self.vars
            .get(name)
            .map_or_else(|| quote_symbol(name), |symbol| quote_symbol(symbol))
    }
}

fn claim_symbol(name: &str, taken: &mut BTreeSet<String>) -> String {
    const RESERVED: [&str; 38] = [
        "abs",
        "and",
        "as",
        "assert",
        "bv2nat",
        "const",
        "declare-const",
        "declare-fun",
        "define-fun",
        "distinct",
        "div",
        "divisible",
        "exists",
        "exp",
        "false",
        "forall",
        "if",
        "implies",
        "int2bv",
        "is_int",
        "iff",
        "ite",
        "let",
        "match",
        "mod",
        "not",
        "or",
        "par",
        "pi",
        "rem",
        "select",
        "sin",
        "store",
        "sqrt",
        "to_int",
        "to_real",
        "true",
        "xor",
    ];
    let cleaned: String = name
        .chars()
        .map(|c| {
            if c == '|' || c == '\\' || c.is_control() {
                '_'
            } else {
                c
            }
        })
        .collect();
    let has_name = cleaned.chars().any(char::is_alphanumeric);
    let is_solver_private = cleaned.starts_with(['.', '@']);
    let base = if has_name && !is_solver_private && !RESERVED.contains(&cleaned.as_str()) {
        cleaned
    } else {
        format!("clarity.{cleaned}")
    };
    let symbol = std::iter::once(base.clone())
        .chain((2..).map(|suffix| format!("{base}.{suffix}")))
        .find(|candidate| !taken.contains(candidate))
        .unwrap_or(base);
    taken.insert(symbol.clone());
    symbol
}

fn quote_symbol(symbol: &str) -> String {
    let is_simple = !symbol.starts_with(|c: char| c.is_ascii_digit())
        && symbol
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || "_.$".contains(c));
    if is_simple {
        symbol.to_string()
    } else {
        format!("|{symbol}|")
    }
}

// ---------------------------------------------------------------------------
// External solver bridge
// ---------------------------------------------------------------------------

const EXTERNAL_TIMEOUT_SECONDS: u64 = 10;

/// Returns the external solver (`z3` or `cvc5`) that `mode` would use, if it is on PATH.
pub fn external_solver_available(mode: SolverMode) -> Option<&'static str> {
    let candidates: &[&'static str] = match mode {
        SolverMode::Builtin => &[],
        SolverMode::Auto => &["z3", "cvc5"],
        SolverMode::Z3 => &["z3"],
        SolverMode::Cvc5 => &["cvc5"],
    };
    candidates.iter().copied().find(|name| is_on_path(name))
}

fn is_on_path(program: &str) -> bool {
    let Some(path) = std::env::var_os("PATH") else {
        return false;
    };
    let file_name = format!("{program}{}", std::env::consts::EXE_SUFFIX);
    std::env::split_paths(&path).any(|directory| is_executable(&directory.join(&file_name)))
}

#[cfg(unix)]
fn is_executable(path: &Path) -> bool {
    use std::os::unix::fs::PermissionsExt;
    path.metadata()
        .is_ok_and(|metadata| metadata.is_file() && metadata.permissions().mode() & 0o111 != 0)
}

#[cfg(not(unix))]
fn is_executable(path: &Path) -> bool {
    path.is_file()
}

fn check_sat_externally(formula: &Formula, symbols: &Symbols, solver: &str) -> SatResult {
    let smtlib = SmtLib::new(symbols);
    let mut script = smtlib.script(formula);
    let queries = smtlib.queries();
    if !queries.is_empty() {
        let queries: Vec<String> = queries.iter().map(|query| smtlib.term(query)).collect();
        script.push_str(&format!("(get-value ({}))\n", queries.join(" ")));
    }
    let output = match run_solver(solver, script) {
        Ok(output) => output,
        Err(reason) => return SatResult::Unknown(format!("{solver}: {reason}")),
    };
    match parse_solver_output(&output, &smtlib) {
        ExternalAnswer::Unsat => SatResult::Unsat,
        ExternalAnswer::Unknown(reason) => SatResult::Unknown(format!("{solver}: {reason}")),
        ExternalAnswer::Sat(model) if model.satisfies(formula) => {
            SatResult::Sat(shrink(formula, model).to_counterexample(symbols))
        }
        ExternalAnswer::Sat(_) => SatResult::Unknown(format!(
            "{solver} reported a model that the formula does not confirm"
        )),
    }
}

fn run_solver(solver: &str, script: String) -> Result<String, String> {
    let args = match solver {
        "z3" => vec!["-in".to_string(), format!("-T:{EXTERNAL_TIMEOUT_SECONDS}")],
        _ => vec![
            "--lang".to_string(),
            "smt2".to_string(),
            "--produce-models".to_string(),
            format!("--tlimit={}", EXTERNAL_TIMEOUT_SECONDS * 1_000),
        ],
    };
    let mut child = Command::new(solver)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .map_err(|error| format!("could not start: {error}"))?;
    let (Some(mut stdin), Some(mut stdout)) = (child.stdin.take(), child.stdout.take()) else {
        return Err("could not open the solver pipes".to_string());
    };
    // A solver that exits early closes the pipe. Its output still explains why.
    let writer = std::thread::spawn(move || stdin.write_all(script.as_bytes()));
    let reader = std::thread::spawn(move || {
        let mut output = String::new();
        stdout.read_to_string(&mut output).map(|_| output)
    });

    let deadline = Instant::now() + Duration::from_secs(EXTERNAL_TIMEOUT_SECONDS + 2);
    let timed_out = loop {
        match child.try_wait() {
            Ok(Some(_)) => break false,
            Ok(None) if Instant::now() < deadline => std::thread::sleep(Duration::from_millis(5)),
            Ok(None) => break true,
            Err(error) => return Err(format!("could not wait for the solver: {error}")),
        }
    };
    if timed_out {
        child
            .kill()
            .and_then(|()| child.wait())
            .map_err(|error| format!("could not stop the solver: {error}"))?;
        return Err("timed out".to_string());
    }
    // The write result adds nothing: a failed write shows up as a missing answer in the output.
    drop(writer.join());
    match reader.join() {
        Ok(Ok(output)) => Ok(output),
        Ok(Err(error)) => Err(format!("could not read the solver output: {error}")),
        Err(_) => Err("the solver output reader stopped unexpectedly".to_string()),
    }
}

#[derive(Debug, PartialEq, Eq)]
enum ExternalAnswer {
    Sat(Assignment),
    Unsat,
    Unknown(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Sexp {
    Atom(String),
    List(Vec<Sexp>),
}

impl Sexp {
    fn atom(&self) -> Option<&str> {
        match self {
            Self::Atom(text) => Some(text),
            Self::List(_) => None,
        }
    }

    fn list(&self) -> Option<&[Sexp]> {
        match self {
            Self::Atom(_) => None,
            Self::List(items) => Some(items),
        }
    }

    fn integer(&self) -> Option<i128> {
        match self {
            Self::Atom(text) => text.parse().ok(),
            Self::List(items) => match items.as_slice() {
                [Self::Atom(minus), Self::Atom(digits)] if minus == "-" => {
                    format!("-{digits}").parse().ok()
                }
                _ => None,
            },
        }
    }
}

fn parse_solver_output(output: &str, smtlib: &SmtLib<'_>) -> ExternalAnswer {
    if output.trim().is_empty() {
        return ExternalAnswer::Unknown("stopped without an answer (time limit)".to_string());
    }
    let Some(answers) = parse_sexps(output) else {
        return ExternalAnswer::Unknown("returned malformed output".to_string());
    };
    let verdict = answers
        .iter()
        .position(|answer| matches!(answer.atom(), Some("sat" | "unsat" | "unknown" | "timeout")));
    let Some(verdict) = verdict else {
        return ExternalAnswer::Unknown(format!("returned no verdict: {}", output.trim()));
    };
    // An error before the verdict means the solver may have skipped an assertion.
    if verdict != 0 {
        return ExternalAnswer::Unknown(format!("reported an error: {}", output.trim()));
    }
    match answers[verdict].atom() {
        Some("unsat") => ExternalAnswer::Unsat,
        Some("sat") => match parse_model(&answers[verdict + 1..], smtlib) {
            Some(model) => ExternalAnswer::Sat(model),
            None => ExternalAnswer::Unknown("returned an unreadable model".to_string()),
        },
        Some(other) => ExternalAnswer::Unknown(format!("answered {other}")),
        None => ExternalAnswer::Unknown("returned no verdict".to_string()),
    }
}

fn parse_model(answers: &[Sexp], smtlib: &SmtLib<'_>) -> Option<Assignment> {
    let mut model = smtlib.symbols.default_assignment();
    let definitions: BTreeMap<&str, &Sexp> = answers
        .first()?
        .list()?
        .iter()
        .filter_map(|entry| match entry.list()? {
            [keyword, name, Sexp::List(params), _sort, value]
                if keyword.atom() == Some("define-fun") && params.is_empty() =>
            {
                Some((name.atom()?, value))
            }
            _ => None,
        })
        .collect();
    for (name, value) in &mut model.ints {
        if let Some(definition) = definitions.get(smtlib.vars.get(name)?.as_str()) {
            *value = definition.integer()?;
        }
    }
    for (name, value) in &mut model.bools {
        if let Some(definition) = definitions.get(smtlib.vars.get(name)?.as_str()) {
            *value = definition.atom()?.parse().ok()?;
        }
    }
    let queries = smtlib.queries();
    if queries.is_empty() {
        return Some(model);
    }
    let answers = answers.get(1)?.list()?;
    if answers.len() != queries.len() {
        return None;
    }
    let values: HashMap<Term, i128> = queries
        .into_iter()
        .zip(answers)
        .map(|(query, answer)| Some((query, answer.list()?.last()?.integer()?)))
        .collect::<Option<_>>()?;
    for (app, value) in &mut model.apps {
        *value = *values.get(app)?;
    }
    for (query, &value) in &values {
        match query {
            Term::Len(array) => {
                if let Term::Var(name) = &**array {
                    model = with_array(&model, name, |array| array.with_length(value));
                }
            }
            Term::Select(array, index) => {
                if let Term::Var(name) = &**array {
                    let index = *values.get(&**index)?;
                    model = with_array(&model, name, |array| array.with_cell(index, value));
                }
            }
            _ => {}
        }
    }
    Some(model)
}

/// Parses a sequence of S-expressions. Quoted symbols and strings lose their delimiters.
fn parse_sexps(text: &str) -> Option<Vec<Sexp>> {
    let mut stack: Vec<Vec<Sexp>> = vec![Vec::new()];
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '(' => stack.push(Vec::new()),
            ')' => {
                let list = stack.pop()?;
                stack.last_mut()?.push(Sexp::List(list));
            }
            '|' | '"' => {
                let mut quoted = String::new();
                loop {
                    match chars.next()? {
                        end if end == c => break,
                        inner => quoted.push(inner),
                    }
                }
                stack.last_mut()?.push(Sexp::Atom(quoted));
            }
            ';' => while chars.next_if(|&c| c != '\n').is_some() {},
            c if c.is_whitespace() => {}
            c => {
                let mut atom = String::from(c);
                while let Some(next) =
                    chars.next_if(|&c| !c.is_whitespace() && !"()|\";".contains(c))
                {
                    atom.push(next);
                }
                stack.last_mut()?.push(Sexp::Atom(atom));
            }
        }
    }
    match stack.as_mut_slice() {
        [top] => Some(std::mem::take(top)),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn int(value: i128) -> Term {
        Term::IntConst(value)
    }

    fn var(name: &str) -> Term {
        Term::Var(name.to_string())
    }

    fn add(a: Term, b: Term) -> Term {
        Term::Add(Box::new(a), Box::new(b))
    }

    fn sub(a: Term, b: Term) -> Term {
        Term::Sub(Box::new(a), Box::new(b))
    }

    fn mul(a: Term, b: Term) -> Term {
        Term::Mul(Box::new(a), Box::new(b))
    }

    fn div(a: Term, b: Term) -> Term {
        Term::Div(Box::new(a), Box::new(b))
    }

    fn rem(a: Term, b: Term) -> Term {
        Term::Mod(Box::new(a), Box::new(b))
    }

    fn app(name: &str, args: Vec<Term>) -> Term {
        Term::App(name.to_string(), args)
    }

    fn select(array: Term, index: Term) -> Term {
        Term::Select(Box::new(array), Box::new(index))
    }

    fn store(array: Term, index: Term, value: Term) -> Term {
        Term::Store(Box::new(array), Box::new(index), Box::new(value))
    }

    fn len(array: Term) -> Term {
        Term::Len(Box::new(array))
    }

    fn ite(cond: Formula, a: Term, b: Term) -> Term {
        Term::Ite(Box::new(cond), Box::new(a), Box::new(b))
    }

    fn clamp(value: Term, low: Term, high: Term) -> Term {
        Term::Clamp {
            value: Box::new(value),
            low: Box::new(low),
            high: Box::new(high),
        }
    }

    fn percent(value: Term, rate: Term, subtract: bool) -> Term {
        Term::PercentRound {
            value: Box::new(value),
            rate: Box::new(rate),
            subtract,
        }
    }

    fn not(formula: Formula) -> Formula {
        Formula::Not(Box::new(formula))
    }

    fn implies(a: Formula, b: Formula) -> Formula {
        Formula::Implies(Box::new(a), Box::new(b))
    }

    fn flag(name: &str) -> Formula {
        Formula::BoolVar(name.to_string())
    }

    fn between(value: Term, low: i128, high: i128) -> Formula {
        Formula::And(vec![
            Formula::Lte(int(low), value.clone()),
            Formula::Lte(value, int(high)),
        ])
    }

    fn sat(formula: &Formula) -> SatResult {
        check_sat(formula, &BTreeMap::new(), SolverMode::Builtin)
    }

    fn prove(assumptions: &[Formula], goal: Formula) -> ProofResult {
        prove_valid(assumptions, &goal, &BTreeMap::new(), SolverMode::Builtin)
    }

    fn disproof(assumptions: &[Formula], goal: Formula) -> String {
        match prove(assumptions, goal) {
            ProofResult::Disproved(counterexample) => counterexample.format_inline(),
            other => panic!("expected a counterexample, got {other:?}"),
        }
    }

    #[test]
    fn proves_linear_theorems() {
        let (x, y) = (var("x"), var("y"));
        assert_eq!(
            prove(
                &[
                    Formula::Gte(x.clone(), int(0)),
                    Formula::Gte(y.clone(), int(0))
                ],
                Formula::Gte(add(x.clone(), y.clone()), int(0)),
            ),
            ProofResult::Proved
        );
        assert_eq!(
            prove(
                &[
                    Formula::Lte(add(x.clone(), y.clone()), int(10)),
                    Formula::Gte(x, int(6)),
                ],
                Formula::Lte(y, int(4)),
            ),
            ProofResult::Proved
        );
    }

    #[test]
    fn disproves_with_a_minimal_counterexample() {
        let x = var("x");
        assert_eq!(
            disproof(&[Formula::Gte(x.clone(), int(0))], Formula::Gt(x, int(0))),
            "x = 0"
        );
        let (a, b) = (var("a"), var("b"));
        assert_eq!(
            disproof(
                &[Formula::Eq(a.clone(), b.clone()), Formula::Gte(a, int(7))],
                Formula::Lt(b, int(0)),
            ),
            "a = 7, b = 7"
        );
    }

    #[test]
    fn rejects_formulas_that_only_fractions_satisfy() {
        let (x, y) = (var("x"), var("y"));
        assert_eq!(
            sat(&Formula::Eq(mul(int(2), x.clone()), int(1))),
            SatResult::Unsat
        );
        // 3x + 3y - 1 lies strictly between two multiples of 3.
        assert_eq!(
            sat(&Formula::And(vec![
                Formula::Lt(int(0), sub(mul(int(3), x.clone()), mul(int(3), y.clone()))),
                Formula::Lt(sub(mul(int(3), x.clone()), mul(int(3), y.clone())), int(3)),
            ])),
            SatResult::Unsat
        );
        // The rational region is a thin sliver around (0.5, 0.5).
        let sliver = Formula::And(vec![
            Formula::Lte(add(mul(int(2), x.clone()), mul(int(2), y.clone())), int(3)),
            Formula::Gte(add(mul(int(2), x.clone()), mul(int(2), y.clone())), int(1)),
            Formula::Eq(sub(mul(int(3), x.clone()), mul(int(5), y.clone())), int(4)),
            between(x, 0, 2),
            between(y, 0, 2),
        ]);
        assert_eq!(sat(&sliver), SatResult::Unsat);
    }

    #[test]
    fn decides_parity_over_unbounded_integers() {
        let is_even = |term: Term| Formula::Eq(rem(term, int(2)), int(0));
        let (x, y) = (var("x"), var("y"));
        assert_eq!(
            prove(
                &[is_even(x.clone()), is_even(y.clone())],
                is_even(add(x.clone(), y.clone())),
            ),
            ProofResult::Proved
        );
        assert_eq!(
            prove(
                &[Formula::Eq(rem(x.clone(), int(6)), int(0))],
                Formula::Eq(rem(x.clone(), int(3)), int(0)),
            ),
            ProofResult::Proved
        );
        assert_eq!(
            prove(
                &[Formula::Eq(rem(x.clone(), int(12)), int(7))],
                Formula::And(vec![
                    Formula::Eq(rem(x.clone(), int(4)), int(3)),
                    Formula::Eq(rem(x, int(3)), int(1)),
                ]),
            ),
            ProofResult::Proved
        );
        assert_eq!(disproof(&[], is_even(y)), "y = 1");
    }

    #[test]
    fn clamp_stays_in_its_interval() {
        let clamped = clamp(var("x"), int(0), int(100));
        assert_eq!(
            prove(&[], between(clamped.clone(), 0, 100)),
            ProofResult::Proved
        );
        assert_eq!(disproof(&[], Formula::Lt(clamped, int(100))), "x = 100");
    }

    #[test]
    fn percent_with_a_constant_rate_is_exact() {
        let with_tax = percent(var("cents"), int(21), false);
        assert_eq!(
            prove(
                &[Formula::Gte(var("cents"), int(0))],
                Formula::Gte(with_tax.clone(), var("cents")),
            ),
            ProofResult::Proved
        );
        assert_eq!(
            sat(&Formula::And(vec![
                Formula::Eq(var("cents"), int(1_999)),
                Formula::Neq(with_tax, int(2_419)),
            ])),
            SatResult::Unsat
        );
    }

    #[test]
    fn percent_rounds_ties_toward_positive_infinity() {
        for (cents, expected) in [(5, 6), (-5, -5)] {
            let rounded = percent(int(cents), int(10), false);
            assert_eq!(
                prove(&[], Formula::Eq(rounded, int(expected))),
                ProofResult::Proved
            );
            let symbolic = percent(var("cents"), var("rate"), false);
            let inputs = [
                Formula::Eq(var("cents"), int(cents)),
                Formula::Eq(var("rate"), int(10)),
            ];
            assert_eq!(
                prove(&inputs, Formula::Eq(symbolic, int(expected))),
                ProofResult::Proved
            );
        }
    }

    #[test]
    fn discount_with_a_symbolic_rate_stays_between_zero_and_the_price() {
        let discounted = percent(var("cents"), var("rate"), true);
        let in_range = Formula::And(vec![
            Formula::Lte(int(0), discounted.clone()),
            Formula::Lte(discounted.clone(), var("cents")),
        ]);
        let positive = Formula::Gt(var("cents"), int(0));
        assert_eq!(
            prove(
                &[positive.clone(), between(var("rate"), 0, 100)],
                in_range.clone(),
            ),
            ProofResult::Proved
        );
        // 51 * -1 + 50 is the first negative amount to round below zero.
        assert_eq!(
            disproof(
                &[positive.clone(), Formula::Eq(var("rate"), int(101))],
                in_range.clone(),
            ),
            "cents = 51, rate = 101"
        );
        let found = disproof(&[positive, between(var("rate"), 0, 200)], in_range);
        assert!(found.starts_with("cents = "), "{found}");
    }

    #[test]
    fn a_larger_discount_never_costs_more() {
        let price = |rate: &str| percent(var("cents"), var(rate), true);
        assert_eq!(
            prove(
                &[
                    Formula::Gte(var("cents"), int(0)),
                    Formula::Lte(var("small"), var("large")),
                ],
                Formula::Lte(price("large"), price("small")),
            ),
            ProofResult::Proved
        );
    }

    #[test]
    fn reasons_about_products() {
        let (x, y, z) = (var("x"), var("y"), var("z"));
        assert_eq!(
            prove(&[], Formula::Gte(mul(x.clone(), x.clone()), int(0))),
            ProofResult::Proved
        );
        assert_eq!(
            prove(
                &[
                    Formula::Lte(x.clone(), y.clone()),
                    Formula::Gte(z.clone(), int(0))
                ],
                Formula::Lte(mul(x.clone(), z.clone()), mul(y.clone(), z)),
            ),
            ProofResult::Proved
        );
        // 91 = 7 * 13 has one factorization in this box, and 97 is prime.
        let factors = |product: i128| {
            Formula::And(vec![
                between(x.clone(), 2, 12),
                between(y.clone(), 2, 60),
                Formula::Eq(mul(x.clone(), y.clone()), int(product)),
            ])
        };
        assert_eq!(sat(&factors(97)), SatResult::Unsat);
        match sat(&factors(91)) {
            SatResult::Sat(model) => assert_eq!(model.format_inline(), "x = 7, y = 13"),
            other => panic!("expected factors, got {other:?}"),
        }
    }

    #[test]
    fn division_and_remainder_truncate_toward_zero() {
        for (a, b, quotient, remainder) in [
            (7, 2, 3, 1),
            (-7, 2, -3, -1),
            (7, -2, -3, 1),
            (-7, -2, 3, -1),
        ] {
            let inputs = [Formula::Eq(var("a"), int(a)), Formula::Eq(var("b"), int(b))];
            for divisor in [int(b), var("b")] {
                let goal = Formula::And(vec![
                    Formula::Eq(div(var("a"), divisor.clone()), int(quotient)),
                    Formula::Eq(rem(var("a"), divisor), int(remainder)),
                ]);
                assert_eq!(prove(&inputs, goal), ProofResult::Proved, "{a} / {b}");
            }
        }
        let rebuilt = add(mul(div(var("x"), int(7)), int(7)), rem(var("x"), int(7)));
        assert_eq!(
            prove(&[], Formula::Eq(rebuilt, var("x"))),
            ProofResult::Proved
        );
    }

    #[test]
    fn division_by_zero_proves_nothing_and_refutes_nothing() {
        let undefined = div(var("x"), int(0));
        assert!(matches!(
            prove(&[], Formula::Eq(undefined.clone(), int(0))),
            ProofResult::Unknown(_)
        ));
        assert_eq!(
            prove(&[], Formula::Eq(undefined.clone(), undefined)),
            ProofResult::Proved
        );
        let guarded = implies(
            Formula::Gt(var("y"), int(0)),
            Formula::Lte(div(var("x"), var("y")), var("x")),
        );
        assert_eq!(
            prove(&[Formula::Gte(var("x"), int(0))], guarded),
            ProofResult::Proved
        );
    }

    #[test]
    fn conditional_terms_follow_their_condition() {
        let absolute = Term::Ite(
            Box::new(Formula::Lt(var("x"), int(0))),
            Box::new(Term::Neg(Box::new(var("x")))),
            Box::new(var("x")),
        );
        assert_eq!(
            prove(&[], Formula::Gte(absolute.clone(), int(0))),
            ProofResult::Proved
        );
        assert_eq!(disproof(&[], Formula::Eq(absolute, var("x"))), "x = -1");
    }

    #[test]
    fn combines_boolean_and_integer_reasoning() {
        let either = Formula::Or(vec![flag("admin"), flag("owner")]);
        assert_eq!(
            prove(&[either.clone(), not(flag("admin"))], flag("owner")),
            ProofResult::Proved
        );
        assert_eq!(
            disproof(&[either], flag("owner")),
            "admin = true, owner = false"
        );
        let linked = Formula::Iff(
            Box::new(flag("free")),
            Box::new(Formula::Eq(var("cents"), int(0))),
        );
        assert_eq!(
            prove(&[linked, flag("free")], Formula::Lte(var("cents"), int(0))),
            ProofResult::Proved
        );
    }

    #[test]
    fn boolean_variables_read_as_zero_or_one_in_terms() {
        let sorts = BTreeMap::from([("ready".to_string(), VarSort::Bool)]);
        let goal = Formula::Iff(
            Box::new(flag("ready")),
            Box::new(Formula::Eq(var("ready"), int(1))),
        );
        assert_eq!(
            prove_valid(&[], &goal, &sorts, SolverMode::Builtin),
            ProofResult::Proved
        );
        let conflicting = BTreeMap::from([("ready".to_string(), VarSort::Int)]);
        assert!(matches!(
            check_sat(&flag("ready"), &conflicting, SolverMode::Builtin),
            SatResult::Unknown(reason) if reason.contains("'ready'")
        ));
    }

    #[test]
    fn applications_respect_congruence() {
        let same = Formula::Eq(var("a"), var("b"));
        let results = Formula::Eq(app("f", vec![var("a")]), app("f", vec![var("b")]));
        assert_eq!(
            prove(std::slice::from_ref(&same), results.clone()),
            ProofResult::Proved
        );
        assert!(matches!(prove(&[results], same), ProofResult::Disproved(_)));
        // f(f(f(a))) = a and f(f(f(f(f(a))))) = a force f(a) = a.
        let nest = |depth: usize| (0..depth).fold(var("a"), |inner, _| app("f", vec![inner]));
        assert_eq!(
            prove(
                &[
                    Formula::Eq(nest(3), var("a")),
                    Formula::Eq(nest(5), var("a"))
                ],
                Formula::Eq(nest(1), var("a")),
            ),
            ProofResult::Proved
        );
        assert_eq!(
            disproof(&[], Formula::Gte(app("length", vec![var("name")]), int(0))),
            "length(name) = -1, name = 0"
        );
    }

    #[test]
    fn a_read_sees_the_latest_write_to_its_index() {
        let written = store(var("a"), var("i"), int(42));
        let twice = store(store(var("a"), int(0), int(10)), int(1), int(20));
        let overwritten = store(store(var("a"), var("i"), int(1)), var("i"), int(2));
        let theorems = [
            Formula::Eq(select(written.clone(), var("i")), int(42)),
            implies(
                Formula::Neq(var("i"), var("j")),
                Formula::Eq(
                    select(written.clone(), var("j")),
                    select(var("a"), var("j")),
                ),
            ),
            Formula::Eq(select(twice.clone(), int(0)), int(10)),
            Formula::Eq(select(twice.clone(), int(1)), int(20)),
            Formula::Eq(select(twice, int(2)), select(var("a"), int(2))),
            Formula::Eq(select(overwritten, var("i")), int(2)),
            implies(
                Formula::Eq(var("i"), var("j")),
                Formula::Eq(select(var("a"), var("i")), select(var("a"), var("j"))),
            ),
        ];
        for theorem in theorems {
            assert_eq!(
                prove(&[], theorem.clone()),
                ProofResult::Proved,
                "{theorem:?}"
            );
        }
        assert_eq!(
            disproof(&[], Formula::Eq(select(written, var("j")), int(42))),
            "i = 1, j = 0, select(a, 0) = 0"
        );
        // Without `i == j`, two reads are independent.
        assert!(matches!(
            prove(
                &[],
                Formula::Eq(select(var("a"), var("i")), select(var("a"), var("j"))),
            ),
            ProofResult::Disproved(_)
        ));
    }

    #[test]
    fn a_length_is_never_negative_and_survives_a_write() {
        let written = store(var("a"), var("i"), var("v"));
        let theorems = [
            Formula::Gte(len(var("a")), int(0)),
            Formula::Eq(len(written.clone()), len(var("a"))),
            implies(
                Formula::Gt(len(var("a")), int(0)),
                Formula::Gte(len(store(var("a"), int(0), int(5))), int(1)),
            ),
            Formula::Gte(len(ite(flag("p"), var("a"), written)), int(0)),
        ];
        for theorem in theorems {
            assert_eq!(
                prove(&[], theorem.clone()),
                ProofResult::Proved,
                "{theorem:?}"
            );
        }
        assert_eq!(
            disproof(&[], Formula::Gt(len(var("a")), int(0))),
            "len(a) = 0"
        );
        assert_eq!(
            disproof(&[], Formula::Neq(len(var("a")), int(3))),
            "len(a) = 3"
        );
    }

    #[test]
    fn equal_arrays_share_their_length_and_cells() {
        let copy = Formula::Eq(var("b"), store(var("a"), var("i"), int(99)));
        assert_eq!(
            prove(
                &[copy.clone(), Formula::Eq(var("k"), var("i"))],
                Formula::Eq(select(var("b"), var("k")), int(99)),
            ),
            ProofResult::Proved
        );
        assert_eq!(
            prove(
                std::slice::from_ref(&copy),
                Formula::Eq(len(var("b")), len(var("a")))
            ),
            ProofResult::Proved
        );
        assert_eq!(
            prove(
                &[copy, Formula::Eq(var("c"), var("b"))],
                Formula::Eq(select(var("c"), var("i")), int(99)),
            ),
            ProofResult::Proved
        );
        let equal = |a: &str, b: &str| Formula::Eq(var(a), var(b));
        let sorts = ["a", "b", "c"].map(|name| (name.to_string(), VarSort::Array));
        assert_eq!(
            prove_valid(
                &[equal("a", "b"), equal("b", "c")],
                &equal("a", "c"),
                &BTreeMap::from(sorts),
                SolverMode::Builtin,
            ),
            ProofResult::Proved
        );
    }

    #[test]
    fn decides_array_inequality_with_a_witness() {
        let rewrite = |index: &str| store(var("a"), var(index), select(var("a"), var(index)));
        assert_eq!(
            prove(&[], Formula::Eq(rewrite("i"), var("a"))),
            ProofResult::Proved
        );
        let in_order = |first: &str, second: &str| {
            store(store(var("a"), var(first), int(1)), var(second), int(2))
        };
        assert_eq!(
            prove(
                &[Formula::Neq(var("i"), var("j"))],
                Formula::Eq(
                    store(store(var("a"), var("i"), int(1)), var("j"), int(2)),
                    store(store(var("a"), var("j"), int(2)), var("i"), int(1)),
                ),
            ),
            ProofResult::Proved
        );
        assert_eq!(
            disproof(&[], Formula::Eq(in_order("i", "j"), in_order("j", "i"))),
            "i = 0, j = 1"
        );
        // Equal cells everywhere the formula looks do not make two arrays equal.
        assert!(matches!(
            prove(
                &[
                    Formula::Eq(select(var("a"), int(0)), select(var("b"), int(0))),
                    Formula::Eq(len(var("a")), len(var("b"))),
                ],
                Formula::Eq(var("a"), var("b")),
            ),
            ProofResult::Disproved(_)
        ));
    }

    #[test]
    fn follows_a_long_chain_of_updates() {
        const STEPS: usize = 16;
        let array = |step: usize| var(&format!("a{step}"));
        let index = |step: usize| var(&format!("i{step}"));
        let updates: Vec<Formula> = (0..STEPS)
            .map(|step| {
                let updated = store(array(step), index(step), int(7));
                // The branch keeps two paths per step, so only shared reads stay affordable.
                let next = ite(Formula::Gt(var("n"), int(3)), updated, array(step));
                Formula::Eq(array(step + 1), next)
            })
            .collect();
        let untouched = (0..STEPS).map(|step| Formula::Neq(index(step), var("k")));
        let goal = Formula::Eq(select(array(STEPS), var("k")), select(array(0), var("k")));
        let assumptions: Vec<Formula> = updates.into_iter().chain(untouched).collect();
        assert_eq!(prove(&assumptions, goal.clone()), ProofResult::Proved);
        assert!(matches!(
            prove(&assumptions[..assumptions.len() - 1], goal),
            ProofResult::Disproved(_)
        ));
    }

    #[test]
    fn an_array_defined_by_itself_is_a_constraint() {
        let itself = |value: i128| Formula::Eq(var("a"), store(var("a"), int(0), int(value)));
        assert_eq!(
            prove(&[itself(5)], Formula::Eq(select(var("a"), int(0)), int(5))),
            ProofResult::Proved
        );
        assert_eq!(
            sat(&Formula::And(vec![itself(5), itself(6)])),
            SatResult::Unsat
        );
        // Each array is a store of the other, so only one of the two can be a definition.
        assert_eq!(
            prove(
                &[
                    Formula::Eq(var("b"), store(var("a"), int(0), int(1))),
                    Formula::Eq(var("a"), store(var("b"), int(1), int(2))),
                ],
                Formula::And(vec![
                    Formula::Eq(select(var("a"), int(0)), int(1)),
                    Formula::Eq(select(var("b"), int(1)), int(2)),
                ]),
            ),
            ProofResult::Proved
        );
    }

    #[test]
    fn an_optional_equality_defines_nothing() {
        let copy = Formula::Eq(var("b"), store(var("a"), int(0), int(5)));
        let other_value = Formula::Eq(select(var("b"), int(0)), int(3));
        let either = Formula::Or(vec![copy.clone(), flag("p")]);
        for optional in [
            either,
            implies(flag("p"), copy.clone()),
            Formula::Iff(Box::new(flag("p")), Box::new(copy.clone())),
            not(copy.clone()),
        ] {
            let query = Formula::And(vec![optional, other_value.clone()]);
            assert!(matches!(sat(&query), SatResult::Sat(_)), "{query:?}");
        }
        assert_eq!(
            sat(&Formula::And(vec![copy, other_value])),
            SatResult::Unsat
        );
    }

    #[test]
    fn conditional_arrays_follow_their_condition() {
        let picked = ite(flag("p"), var("a"), store(var("a"), int(0), int(7)));
        assert_eq!(
            prove(
                &[not(flag("p"))],
                Formula::Eq(select(picked.clone(), int(0)), int(7))
            ),
            ProofResult::Proved
        );
        assert_eq!(
            prove(
                &[],
                Formula::Eq(select(picked.clone(), int(1)), select(var("a"), int(1)))
            ),
            ProofResult::Proved
        );
        assert_eq!(
            disproof(&[], Formula::Eq(select(picked, int(0)), int(7))),
            "p = true, select(a, 0) = 0"
        );
    }

    #[test]
    fn a_loop_step_preserves_a_bound_on_the_cells() {
        // One step of `items[i] = min(items[i], 100)`, observed at an arbitrary index k.
        let (at_i, at_k) = (select(var("a"), var("i")), select(var("a"), var("k")));
        let next = Formula::Eq(
            var("b"),
            store(var("a"), var("i"), clamp(at_i, int(0), int(100))),
        );
        let in_range = Formula::And(vec![
            Formula::Lte(int(0), var("k")),
            Formula::Lte(var("k"), var("i")),
            Formula::Lt(var("i"), len(var("a"))),
        ]);
        let already_done = implies(Formula::Lt(var("k"), var("i")), between(at_k, 0, 100));
        let goal = Formula::And(vec![
            between(select(var("b"), var("k")), 0, 100),
            Formula::Lt(var("k"), len(var("b"))),
        ]);
        assert_eq!(
            prove(
                &[next.clone(), in_range.clone(), already_done],
                goal.clone()
            ),
            ProofResult::Proved
        );
        assert!(matches!(
            prove(&[next, in_range], goal),
            ProofResult::Disproved(_)
        ));
    }

    #[test]
    fn functions_of_equal_arrays_are_equal() {
        let sum = |array: Term| app("sum", vec![array]);
        let sorts = BTreeMap::from([("a".to_string(), VarSort::Array)]);
        let check = |goal: Formula| prove_valid(&[], &goal, &sorts, SolverMode::Builtin);
        let rewritten = store(var("a"), int(0), select(var("a"), int(0)));
        assert_eq!(
            check(Formula::Eq(sum(rewritten), sum(var("a")))),
            ProofResult::Proved
        );
        assert!(matches!(
            check(Formula::Eq(
                sum(store(var("a"), int(0), int(1))),
                sum(var("a"))
            )),
            ProofResult::Disproved(_)
        ));
    }

    #[test]
    fn confusing_an_array_with_an_integer_is_unknown() {
        for confused in [
            Formula::Gt(add(var("a"), select(var("a"), int(0))), int(0)),
            Formula::Eq(store(var("a"), int(0), int(1)), int(3)),
            Formula::Eq(select(app("items", vec![var("x")]), int(0)), int(3)),
            Formula::And(vec![flag("a"), Formula::Eq(len(var("a")), int(1))]),
        ] {
            assert!(
                matches!(sat(&confused), SatResult::Unknown(_)),
                "{confused:?}"
            );
        }
        let declared = BTreeMap::from([("a".to_string(), VarSort::Int)]);
        assert_eq!(
            check_sat(
                &Formula::Eq(len(var("a")), int(1)),
                &declared,
                SolverMode::Builtin
            ),
            SatResult::Unknown(
                "variable 'a' is declared as an integer but used as an array".to_string()
            )
        );
    }

    #[test]
    fn evaluates_concrete_arrays() {
        let items = ArrayValue::default().with_length(2).with_cell(1, 5);
        let point = Assignment {
            ints: BTreeMap::from([("i".to_string(), 1)]),
            bools: BTreeMap::new(),
            arrays: BTreeMap::from([("a".to_string(), items)]),
            apps: Vec::new(),
        };
        let undefined = div(int(1), int(0));
        let holds = [
            Formula::Eq(select(var("a"), var("i")), int(5)),
            Formula::Eq(select(var("a"), int(9)), int(0)),
            Formula::Eq(select(store(var("a"), int(1), int(8)), var("i")), int(8)),
            Formula::Eq(select(store(var("a"), int(0), int(8)), var("i")), int(5)),
            // A read that skips a store does not depend on the stored value.
            Formula::Eq(
                select(store(var("a"), int(0), undefined.clone()), var("i")),
                int(5),
            ),
            Formula::Eq(len(store(var("a"), int(7), int(8))), int(2)),
            Formula::Eq(store(var("a"), int(1), int(5)), var("a")),
            Formula::Eq(store(var("a"), int(3), int(0)), var("a")),
            Formula::Neq(store(var("a"), int(1), int(6)), var("a")),
        ];
        for formula in holds {
            assert!(point.satisfies(&formula), "{formula:?}");
            assert!(!point.satisfies(&not(formula.clone())), "{formula:?}");
        }
        let depends_on_undefined =
            Formula::Eq(select(store(var("a"), int(1), undefined), var("i")), int(5));
        assert!(!point.satisfies(&depends_on_undefined));
        assert!(!point.satisfies(&not(depends_on_undefined)));
        let negative_length = with_array(&point, "a", |array| array.with_length(-1));
        assert!(!negative_length.satisfies(&Formula::True));
    }

    #[test]
    fn a_search_that_runs_out_of_budget_is_unknown() {
        // Fermat's cubic case has no solution, and no bound limits the search.
        let cube = |name: &str| mul(mul(var(name), var(name)), var(name));
        let positive = |name: &str| Formula::Gt(var(name), int(0));
        let cubes = Formula::And(vec![
            positive("x"),
            positive("y"),
            positive("z"),
            Formula::Eq(add(cube("x"), cube("y")), cube("z")),
        ]);
        assert!(matches!(sat(&cubes), SatResult::Unknown(_)));
    }

    #[test]
    fn extreme_constants_never_panic() {
        let huge = mul(int(i128::MAX), var("x"));
        let formula = Formula::Eq(add(huge.clone(), huge), int(i128::MIN));
        assert!(!matches!(sat(&formula), SatResult::Sat(_)));
        let machine_max = i128::from(i64::MAX);
        assert_eq!(
            prove(
                &[between(var("x"), 0, machine_max - 1)],
                Formula::Lte(add(var("x"), int(1)), int(machine_max)),
            ),
            ProofResult::Proved
        );
    }

    #[test]
    fn solver_modes_round_trip_by_name() {
        for mode in [
            SolverMode::Builtin,
            SolverMode::Auto,
            SolverMode::Z3,
            SolverMode::Cvc5,
        ] {
            assert_eq!(SolverMode::parse_name(mode.as_str()), Some(mode));
        }
        assert_eq!(SolverMode::Builtin.as_str(), "dvc4");
        assert_eq!(SolverMode::parse_name("builtin"), Some(SolverMode::Builtin));
        assert_eq!(SolverMode::parse_name("yices"), None);
        assert_eq!(external_solver_available(SolverMode::Builtin), None);
    }

    #[test]
    fn renders_smtlib2() {
        let sorts = BTreeMap::from([("ready".to_string(), VarSort::Bool)]);
        let formula = Formula::And(vec![
            Formula::Gt(var("cents"), int(-5)),
            Formula::Lte(percent(var("cents"), var("rate"), true), var("cents")),
            implies(
                flag("ready"),
                Formula::Neq(app("size", vec![var("the box")]), int(0)),
            ),
            Formula::Eq(div(var("cents"), int(3)), clamp(var("let"), int(0), int(9))),
        ]);
        assert_eq!(
            to_smtlib2(&formula, &sorts),
            "\
(set-logic ALL)
(declare-const cents Int)
(declare-const clarity.let Int)
(declare-const rate Int)
(declare-const ready Bool)
(declare-const |the box| Int)
(declare-fun size (Int) Int)
(define-fun clarity.div ((a Int) (b Int)) Int (ite (>= a 0) (div a b) (- (div (- a) b))))
(assert (> cents (- 5)))
(assert (<= (div (+ (* cents (- 100 rate)) 50) 100) cents))
(assert (=> ready (not (= (size |the box|) 0))))
(assert (= (clarity.div cents 3) (ite (< clarity.let 0) 0 (ite (> clarity.let 9) 9 clarity.let))))
(check-sat)
(get-model)
"
        );
    }

    #[test]
    fn renders_arrays_as_smtlib2() {
        let formula = Formula::And(vec![
            Formula::Eq(var("b"), store(var("a"), var("i"), int(99))),
            Formula::Eq(select(var("b"), var("clarity_len")), int(99)),
            Formula::Lt(var("i"), len(store(var("a"), int(0), int(5)))),
        ]);
        assert_eq!(
            to_smtlib2(&formula, &BTreeMap::new()),
            "\
(set-logic ALL)
(declare-const a (Array Int Int))
(declare-const b (Array Int Int))
(declare-const clarity_len.2 Int)
(declare-const i Int)
(declare-fun clarity_len ((Array Int Int)) Int)
(assert (>= (clarity_len a) 0))
(assert (>= (clarity_len b) 0))
(assert (= (clarity_len (store a i 99)) (clarity_len a)))
(assert (= (clarity_len (store a 0 5)) (clarity_len a)))
(assert (= b (store a i 99)))
(assert (= (select b clarity_len.2) 99))
(assert (< i (clarity_len a)))
(check-sat)
(get-model)
"
        );
    }

    #[test]
    fn reads_external_array_models() {
        let formula = Formula::And(vec![
            Formula::Eq(select(var("a"), var("i")), int(-7)),
            Formula::Eq(len(var("a")), int(2)),
        ]);
        let symbols = Symbols::collect(&formula, &BTreeMap::new()).expect("consistent sorts");
        let smtlib = SmtLib::new(&symbols);
        let queries: Vec<String> = smtlib
            .queries()
            .iter()
            .map(|query| smtlib.term(query))
            .collect();
        assert_eq!(queries, ["(clarity_len a)", "(select a i)", "i"]);
        let output = "sat
(
  (define-fun i () Int 1)
  (define-fun a () (Array Int Int) ((as const (Array Int Int)) (- 7)))
  (define-fun clarity_len ((x!0 (Array Int Int))) Int 2)
)
(((clarity_len a) 2) ((select a i) (- 7)) (i 1))
";
        let ExternalAnswer::Sat(model) = parse_solver_output(output, &smtlib) else {
            panic!("expected a model");
        };
        assert!(model.satisfies(&formula));
        assert_eq!(
            model.to_counterexample(&symbols).format_inline(),
            "i = 1, len(a) = 2, select(a, 1) = -7"
        );
    }

    #[test]
    fn reads_external_solver_answers() {
        let formula = Formula::And(vec![
            Formula::Eq(app("f", vec![var("the x")]), int(3)),
            Formula::Lt(var("the x"), int(0)),
            flag("ready"),
        ]);
        let symbols = Symbols::collect(&formula, &BTreeMap::new()).expect("consistent sorts");
        let smtlib = SmtLib::new(&symbols);
        let output = "sat
(
  ; a comment
  (define-fun |the x| () Int (- 5))
  (define-fun ready () Bool true)
  (define-fun f ((x!0 Int)) Int 3)
)
(((f |the x|) 3))
";
        let ExternalAnswer::Sat(model) = parse_solver_output(output, &smtlib) else {
            panic!("expected a model");
        };
        assert!(model.satisfies(&formula));
        assert_eq!(
            model.to_counterexample(&symbols).format_inline(),
            "f(the x) = 3, ready = true, the x = -5"
        );
        assert_eq!(
            parse_solver_output("unsat\n(error \"model is not available\")\n", &smtlib),
            ExternalAnswer::Unsat
        );
        for unusable in [
            "",
            "unknown\n",
            "(error \"line 2\")\nunsat\n",
            "sat\n(",
            "sat\n",
        ] {
            assert!(
                matches!(
                    parse_solver_output(unusable, &smtlib),
                    ExternalAnswer::Unknown(_)
                ),
                "{unusable:?}"
            );
        }
    }

    /// A small deterministic generator, so a failure always reproduces.
    struct Random(u64);

    impl Random {
        fn below(&mut self, limit: u64) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0 % limit
        }

        fn constant(&mut self) -> Term {
            int(i128::from(self.below(9)) - 4)
        }

        fn term(&mut self, depth: usize) -> Term {
            if depth == 0 || self.below(4) == 0 {
                return match self.below(3) {
                    0 => self.constant(),
                    1 => var("x"),
                    _ => var("y"),
                };
            }
            let next = depth - 1;
            match self.below(11) {
                0 | 1 => add(self.term(next), self.term(next)),
                2 | 3 => sub(self.term(next), self.term(next)),
                4 => Term::Neg(Box::new(self.term(next))),
                5 => mul(self.term(next), self.term(next)),
                6 => div(self.term(next), self.term(next)),
                7 => rem(self.term(next), self.term(next)),
                8 => Term::Ite(
                    Box::new(self.formula(next)),
                    Box::new(self.term(next)),
                    Box::new(self.term(next)),
                ),
                9 => clamp(self.term(next), self.term(next), self.term(next)),
                _ => {
                    let rate = add(mul(int(25), self.constant()), self.constant());
                    percent(self.term(next), rate, self.below(2) == 0)
                }
            }
        }

        fn formula(&mut self, depth: usize) -> Formula {
            if depth == 0 || self.below(4) == 0 {
                let (a, b) = (self.term(depth.min(2)), self.term(depth.min(1)));
                return match self.below(7) {
                    0 => Formula::Eq(a, b),
                    1 => Formula::Neq(a, b),
                    2 => Formula::Lt(a, b),
                    3 => Formula::Lte(a, b),
                    4 => Formula::Gt(a, b),
                    5 => Formula::Gte(a, b),
                    _ => flag("p"),
                };
            }
            let next = depth - 1;
            match self.below(5) {
                0 => not(self.formula(next)),
                1 => Formula::And(vec![
                    self.formula(next),
                    self.formula(next),
                    self.formula(next),
                ]),
                2 => Formula::Or(vec![self.formula(next), self.formula(next)]),
                3 => implies(self.formula(next), self.formula(next)),
                _ => Formula::Iff(Box::new(self.formula(next)), Box::new(self.formula(next))),
            }
        }
    }

    #[test]
    fn agrees_with_exhaustive_enumeration() {
        const REACH: i128 = 3;
        let mut random = Random(0x9E37_79B9_7F4A_7C15);
        let (mut satisfiable, mut unsatisfiable, mut undecided) = (0, 0, 0);
        for round in 0..1_500 {
            let formula = Formula::And(vec![
                between(var("x"), -REACH, REACH),
                between(var("y"), -REACH, REACH),
                random.formula(3),
                random.formula(2),
            ]);
            let evaluate = |x: i128, y: i128, p: bool| {
                let point = Assignment {
                    ints: BTreeMap::from([("x".to_string(), x), ("y".to_string(), y)]),
                    bools: BTreeMap::from([("p".to_string(), p)]),
                    arrays: BTreeMap::new(),
                    apps: Vec::new(),
                };
                point
                    .interpret()
                    .and_then(|interpretation| interpretation.evaluate_formula(&formula))
            };
            let points: Vec<Option<bool>> = (-REACH..=REACH)
                .flat_map(|x| (-REACH..=REACH).map(move |y| (x, y)))
                .flat_map(|(x, y)| [evaluate(x, y, false), evaluate(x, y, true)])
                .collect();
            let has_model = points.contains(&Some(true));
            let has_undefined_point = points.contains(&None);
            match sat(&formula) {
                SatResult::Sat(_) => {
                    satisfiable += 1;
                    assert!(has_model, "round {round}: spurious model for {formula:?}");
                }
                SatResult::Unsat => {
                    unsatisfiable += 1;
                    assert!(!has_model, "round {round}: missed a model of {formula:?}");
                }
                SatResult::Unknown(reason) => {
                    undecided += 1;
                    assert!(
                        has_undefined_point && !has_model,
                        "round {round}: gave up with {reason} on {formula:?}"
                    );
                }
            }
        }
        println!("{satisfiable} satisfiable, {unsatisfiable} unsatisfiable, {undecided} undecided");
        assert!(satisfiable > 300 && unsatisfiable > 100);
    }

    /// Random array formulas over indexes 0 and 1.
    impl Random {
        fn array_index(&mut self) -> Term {
            match self.below(5) {
                0 => int(0),
                1 => int(1),
                2 => var("x"),
                3 => var("y"),
                _ => select(var("a"), var("y")),
            }
        }

        fn array(&mut self, depth: usize) -> Term {
            if depth == 0 || self.below(3) == 0 {
                return var(if self.below(2) == 0 { "a" } else { "b" });
            }
            let next = depth - 1;
            if self.below(4) == 0 {
                let cond = self.array_formula(next);
                return ite(cond, self.array(next), self.array(next));
            }
            let (index, value) = (self.array_index(), self.array_term(next));
            store(self.array(next), index, value)
        }

        fn array_term(&mut self, depth: usize) -> Term {
            if depth == 0 {
                return self.array_index();
            }
            let next = depth - 1;
            match self.below(6) {
                0 => self.array_index(),
                1 => add(self.array_term(next), self.array_term(next)),
                2 => len(self.array(next)),
                _ => {
                    let index = self.array_index();
                    select(self.array(next), index)
                }
            }
        }

        fn array_formula(&mut self, depth: usize) -> Formula {
            if depth == 0 || self.below(3) == 0 {
                return match self.below(5) {
                    0 => Formula::Eq(self.array(depth), self.array(depth)),
                    1 => Formula::Neq(self.array(depth), self.array(depth)),
                    2 => Formula::Lt(self.array_term(depth), self.array_term(depth)),
                    3 => Formula::Eq(self.array_term(depth), self.array_term(depth)),
                    _ => Formula::Neq(self.array_term(depth), self.array_term(depth)),
                };
            }
            let next = depth - 1;
            let (a, b) = (self.array_formula(next), self.array_formula(next));
            match self.below(5) {
                0 => not(a),
                1 => Formula::And(vec![a, b]),
                2 => Formula::Or(vec![a, b]),
                3 => implies(a, b),
                _ => Formula::Iff(Box::new(a), Box::new(b)),
            }
        }
    }

    /// Cells 0 and 1 and the length take the values 0 and 1. Formulas never read cell 2, so its two
    /// values cover the arrays that differ only where the formula does not look.
    #[test]
    fn agrees_with_exhaustive_enumeration_of_small_arrays() {
        const ROUNDS: usize = 800;
        let bit = |bits: i128, position: u32| (bits >> position) & 1;
        let array = |bits: i128| {
            (0..3).fold(
                ArrayValue::default().with_length(bit(bits, 3)),
                |array, index| array.with_cell(index, bit(bits, index as u32)),
            )
        };
        let mut points = Vec::new();
        for (a, b, indexes) in (0..16)
            .flat_map(|a| (0..16).map(move |b| (a, b)))
            .flat_map(|(a, b)| (0..4).map(move |indexes| (a, b, indexes)))
        {
            points.push(Assignment {
                ints: BTreeMap::from([
                    ("x".to_string(), bit(indexes, 0)),
                    ("y".to_string(), bit(indexes, 1)),
                ]),
                bools: BTreeMap::new(),
                arrays: BTreeMap::from([("a".to_string(), array(a)), ("b".to_string(), array(b))]),
                apps: Vec::new(),
            });
        }
        let mut domain = vec![between(var("x"), 0, 1), between(var("y"), 0, 1)];
        for name in ["a", "b"] {
            domain.push(Formula::Lte(len(var(name)), int(1)));
            domain.extend([0, 1].map(|index| between(select(var(name), int(index)), 0, 1)));
        }
        let mut random = Random(0x2545_F491_4F6C_DD1D);
        let (mut satisfiable, mut unsatisfiable) = (0, 0);
        for round in 0..ROUNDS {
            let mut parts = domain.clone();
            parts.extend([random.array_formula(3), random.array_formula(2)]);
            let formula = Formula::And(parts);
            let has_model = points.iter().any(|point| point.satisfies(&formula));
            match sat(&formula) {
                SatResult::Sat(_) => {
                    satisfiable += 1;
                    assert!(has_model, "round {round}: spurious model for {formula:?}");
                }
                SatResult::Unsat => {
                    unsatisfiable += 1;
                    assert!(!has_model, "round {round}: missed a model of {formula:?}");
                }
                SatResult::Unknown(reason) => {
                    panic!("round {round}: gave up with {reason} on {formula:?}");
                }
            }
        }
        println!("{satisfiable} satisfiable, {unsatisfiable} unsatisfiable");
        assert!(satisfiable > 100 && unsatisfiable > 100);
    }
}
