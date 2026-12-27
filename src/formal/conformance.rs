//! Conformance tests for the finite state machines explored by the model verifier.
//! Include Rust suites in the generated model's module. Private TypeScript models
//! also require the suite to be appended to the module that defines them.

use std::collections::{BTreeMap, HashMap};
use std::fmt::Write;

use crate::ast::{BinaryOp, Target, UnaryOp};
use crate::codegen::{escape_string_literal, to_camel_case, to_pascal_case, to_snake_case};
use crate::formal::model::{ModelState, ModelValue};
use crate::types::{CheckedExpr, CheckedExprKind, CheckedModel, CheckedStmt, CheckedStmtKind};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConformanceStep {
    pub action: String,
    pub expected_state: BTreeMap<String, ModelValue>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConformancePlan {
    pub model_name: String,
    pub initial_state: BTreeMap<String, ModelValue>,
    pub states_covered: usize,
    pub transitions_covered: usize,
    pub negative_guards_checked: usize,
    /// Tours start at the initial state and include back edges and self loops.
    pub positive_tours: Vec<Vec<ConformanceStep>>,
    /// Shortest prefix, expected state, and actions that must return a guard error.
    pub negative_checks: Vec<(Vec<String>, BTreeMap<String, ModelValue>, Vec<String>)>,
}

#[derive(Debug, Clone)]
pub struct ConformanceSuite {
    pub model_name: String,
    pub target: Target,
    pub filename: String,
    pub states_covered: usize,
    pub transitions_covered: usize,
    pub negative_guards_checked: usize,
    pub code: String,
}

struct Node {
    state: ModelState,
    parent: Option<(usize, usize)>,
    enabled: Vec<(usize, usize)>,
    disabled: Vec<usize>,
}

impl Node {
    fn new(state: ModelState, parent: Option<(usize, usize)>) -> Self {
        Self {
            state,
            parent,
            enabled: vec![],
            disabled: vec![],
        }
    }
}

struct Graph {
    nodes: Vec<Node>,
    transitions: usize,
    negatives: usize,
    truncated: bool,
}

fn explore(model: &CheckedModel, max_states: usize) -> Graph {
    let limit = if max_states == 0 { 2000 } else { max_states };
    let mut fields = BTreeMap::new();
    for field in &model.state_fields {
        if let Some(value) = eval_model_expr(&field.initial, &fields) {
            fields.insert(field.name.clone(), value);
        }
    }
    let initial = ModelState { fields };
    let mut ids = HashMap::from([(initial.clone(), 0)]);
    let mut graph = Graph {
        nodes: vec![Node::new(initial, None)],
        transitions: 0,
        negatives: 0,
        truncated: false,
    };
    let mut source = 0;
    while source < graph.nodes.len() {
        for (action, transition) in model.transitions.iter().enumerate() {
            let fields = &graph.nodes[source].state.fields;
            if transition
                .guard
                .as_ref()
                .is_some_and(|guard| eval_model_expr(guard, fields) != Some(ModelValue::Bool(true)))
            {
                graph.nodes[source].disabled.push(action);
                graph.negatives += 1;
                continue;
            }
            let mut next = fields.clone();
            exec_model_stmts(&transition.body, &mut next);
            next.retain(|name, _| model.state_fields.iter().any(|f| f.name == *name));
            let state = ModelState { fields: next };
            let dest = if let Some(&known) = ids.get(&state) {
                known
            } else {
                if graph.nodes.len() == limit {
                    graph.truncated = true;
                    continue;
                }
                let id = graph.nodes.len();
                ids.insert(state.clone(), id);
                graph.nodes.push(Node::new(state, Some((source, action))));
                id
            };
            graph.nodes[source].enabled.push((action, dest));
            graph.transitions += 1;
        }
        source += 1;
    }
    graph
}

fn prefix(nodes: &[Node], mut index: usize) -> Vec<(usize, usize)> {
    let mut path = vec![];
    while let Some((parent, action)) = nodes[index].parent {
        path.push((action, index));
        index = parent;
    }
    path.reverse();
    path
}

// Balance the graph using the fewest extra traversals of BFS tree edges.
// Each surplus departure needs an extra arrival via its parent. A surplus
// arrival ends a tour, represented by a reset to the initial state.
fn tours(nodes: &[Node]) -> Vec<Vec<(usize, usize)>> {
    let mut balance = vec![0isize; nodes.len()];
    let mut outgoing = vec![Vec::new(); nodes.len()];
    for (source, node) in nodes.iter().enumerate() {
        for &(action, dest) in &node.enabled {
            outgoing[source].push((Some(action), dest));
            balance[source] += 1;
            balance[dest] -= 1;
        }
    }
    for id in (1..nodes.len()).rev() {
        let (parent, action) = nodes[id].parent.unwrap();
        if balance[id] > 0 {
            outgoing[parent].extend(std::iter::repeat_n(
                (Some(action), id),
                balance[id] as usize,
            ));
            balance[parent] += balance[id];
        } else {
            outgoing[id].extend(std::iter::repeat_n((None, 0), balance[id].unsigned_abs()));
        }
    }

    // Hierholzer's algorithm splices cycles without replaying their prefixes.
    let mut stack = vec![(None, 0)];
    let mut circuit = Vec::new();
    while let Some(&(_, source)) = stack.last() {
        if let Some(edge) = outgoing[source].pop() {
            stack.push(edge);
        } else {
            circuit.push(stack.pop().unwrap());
        }
    }
    circuit.pop(); // Remove the initial stack entry.
    if let Some(reset) = circuit.iter().position(|(action, _)| action.is_none()) {
        circuit.rotate_left(reset);
    }
    let mut paths = Vec::new();
    let mut path = Vec::new();
    for (action, dest) in circuit.into_iter().rev() {
        if let Some(action) = action {
            path.push((action, dest));
        } else if !path.is_empty() {
            paths.push(std::mem::take(&mut path));
        }
    }
    if !path.is_empty() {
        paths.push(path);
    }
    paths
}

/// Use zero for the default limit of 2000. Counts exclude edges to unvisited states.
pub fn build_conformance_plan(model: &CheckedModel, max_states: usize) -> ConformancePlan {
    let graph = explore(model, max_states);
    let nodes = &graph.nodes;
    let action_name = |index: usize| model.transitions[index].name.clone();
    let positive_tours = tours(nodes)
        .into_iter()
        .map(|tour| {
            tour.into_iter()
                .map(|(action, dest)| ConformanceStep {
                    action: action_name(action),
                    expected_state: nodes[dest].state.fields.clone(),
                })
                .collect()
        })
        .collect();
    let mut negative_checks = vec![];
    for (i, node) in nodes.iter().enumerate() {
        if !node.disabled.is_empty() {
            let actions = prefix(nodes, i)
                .into_iter()
                .map(|(a, _)| action_name(a))
                .collect();
            negative_checks.push((
                actions,
                node.state.fields.clone(),
                node.disabled.iter().copied().map(action_name).collect(),
            ));
        }
    }
    ConformancePlan {
        model_name: model.name.clone(),
        initial_state: nodes[0].state.fields.clone(),
        states_covered: nodes.len(),
        transitions_covered: graph.transitions,
        negative_guards_checked: graph.negatives,
        positive_tours,
        negative_checks,
    }
}

/// Emit the same coverage as the plan, retaining each actual state reached by its
/// shortest prefix so that the generated test executes each state/action pair once.
pub fn generate_model_conformance(
    model: &CheckedModel,
    target: Target,
    ts_import_spec: &str,
    max_states: usize,
) -> ConformanceSuite {
    let graph = explore(model, max_states);
    let snake = to_snake_case(&model.name);
    let (filename, mut code) = match target {
        Target::TypeScript => (
            format!("{snake}_conformance.test.ts"),
            emit_ts(model, &graph, ts_import_spec),
        ),
        Target::Go => (
            format!("{snake}_conformance_test.go"),
            emit_go(model, &graph),
        ),
        Target::Rust => (
            format!("{snake}_conformance_tests.rs"),
            emit_rust(model, &graph),
        ),
    };
    if graph.truncated {
        code.insert_str(
            0,
            "// State limit reached. Edges to unexplored states are omitted.\n",
        );
    }
    ConformanceSuite {
        model_name: model.name.clone(),
        target,
        filename,
        states_covered: graph.nodes.len(),
        transitions_covered: graph.transitions,
        negative_guards_checked: graph.negatives,
        code,
    }
}

fn edges(graph: &Graph) -> impl Iterator<Item = (usize, usize, Option<usize>)> + '_ {
    graph.nodes.iter().enumerate().flat_map(|(i, node)| {
        node.enabled
            .iter()
            .map(move |&(a, j)| (i, a, Some(j)))
            .chain(node.disabled.iter().map(move |&a| (i, a, None)))
    })
}

fn ts_value(value: &ModelValue) -> String {
    match value {
        ModelValue::Text(s) => escape_string_literal(s),
        ModelValue::Variant(name) => format!("{{ kind: {} }}", escape_string_literal(name)),
        ModelValue::Record(fields) => ts_fields(fields),
        _ => value.to_string(),
    }
}

fn ts_fields(fields: &BTreeMap<String, ModelValue>) -> String {
    let entries = fields
        .iter()
        .map(|(name, value)| format!("{}: {}", ts_ident(name), ts_value(value)))
        .collect::<Vec<_>>()
        .join(", ");
    format!("{{ {entries} }}")
}

fn emit_ts(model: &CheckedModel, graph: &Graph, spec: &str) -> String {
    let name = to_pascal_case(&model.name);
    let mut out = String::from("import * as assert from \"node:assert/strict\";\n");
    if model.public {
        writeln!(
            out,
            "import {{ create{name}, step{name}, type {name}State, type {name}Action }} from {};",
            escape_string_literal(spec)
        )
        .unwrap();
    } else {
        out.push_str("// Append this test to the module containing the private model.\n");
    }
    writeln!(
        out,
        "\nexport function run{name}Conformance(): void {{\n  const expected: {name}State[] = ["
    )
    .unwrap();
    for node in &graph.nodes {
        writeln!(out, "    {},", ts_fields(&node.state.fields)).unwrap();
    }
    writeln!(
        out,
        "  ];\n  const cases: [number, {name}Action, number | null][] = ["
    )
    .unwrap();
    for (source, action, dest) in edges(graph) {
        writeln!(
            out,
            "    [{source}, {}, {}],",
            escape_string_literal(&model.transitions[action].name),
            dest.map_or("null".into(), |id| id.to_string())
        )
        .unwrap();
    }
    writeln!(
        out,
        r#"  ];
  const states: {name}State[] = [create{name}()];
  assert.deepStrictEqual(states[0], expected[0], "initial state");
  for (const [source, action, dest] of cases) {{
    const label = `state ${{source}}, action ${{action}}`;
    const result = step{name}(states[source], action);
    if (dest === null) {{
      assert.equal(result.isErr(), true, `expected guard rejection at ${{label}}`);
    }} else {{
      if (result.isErr()) throw new Error(`${{label}}: ${{result.error}}`);
      assert.deepStrictEqual(result.value, expected[dest], label);
      if (dest === states.length) states.push(result.value);
    }}
  }}
  console.log("OK: {} TS conformance ({} states, {} transitions, {} negative guards)");
}}

run{name}Conformance();"#,
        model.name,
        graph.nodes.len(),
        graph.transitions,
        graph.negatives
    )
    .unwrap();
    out
}

fn scalar(value: &ModelValue) -> String {
    match value {
        ModelValue::Text(text) => escape_string_literal(text),
        ModelValue::Variant(name) => escape_string_literal(&to_pascal_case(name)),
        _ => value.to_string(),
    }
}

// Compare record leaves directly. CheckedModel has no program-wide record definitions.
fn check_fields(
    out: &mut String,
    target: Target,
    path: &str,
    fields: &BTreeMap<String, ModelValue>,
) -> bool {
    let mut has_variant = false;
    for (name, value) in fields {
        let field = if target == Target::Go {
            to_pascal_case(name)
        } else {
            rs_ident(name)
        };
        let path = format!("{path}.{field}");
        if let ModelValue::Record(inner) = value {
            has_variant |= check_fields(out, target, &path, inner);
            continue;
        }
        let expected = scalar(value);
        let variant = matches!(value, ModelValue::Variant(_));
        has_variant |= variant;
        if target == Target::Go {
            if variant {
                writeln!(out, "\t\t\tif !matchesVariant({path}, {expected}) {{ t.Fatalf(\"state %d {path}: unexpected variant %T\", id, {path}) }}").unwrap();
            } else {
                writeln!(out, "\t\t\tif {path} != {expected} {{ t.Fatalf(\"state %d {path}: got %v, want %v\", id, {path}, {expected}) }}").unwrap();
            }
        } else {
            let actual = if variant {
                format!("format!(\"{{:?}}\", {path})")
            } else {
                path
            };
            writeln!(
                out,
                "                assert_eq!({actual}, {expected}, \"state {{id}}\");"
            )
            .unwrap();
        }
    }
    has_variant
}

fn emit_go(model: &CheckedModel, graph: &Graph) -> String {
    let name = to_pascal_case(&model.name);
    let func = if model.public { "" } else { "fn_" };
    let ty = if model.public {
        name.clone()
    } else {
        let mut chars = name.chars();
        format!(
            "c_{}{}",
            chars.next().unwrap().to_ascii_lowercase(),
            chars.as_str()
        )
    };
    let mut checks = String::new();
    let mut variants = false;
    for (index, node) in graph.nodes.iter().enumerate() {
        writeln!(checks, "\t\tcase {index}:").unwrap();
        variants |= check_fields(&mut checks, Target::Go, "state", &node.state.fields);
    }
    let mut out = String::from("package main\n\nimport \"testing\"\n");
    if variants {
        out.push_str("import \"reflect\"\nimport \"strings\"\n");
    }
    writeln!(out, "\nfunc Test{name}Conformance(t *testing.T) {{").unwrap();
    if variants {
        out.push_str(
            r#"    matchesVariant := func(value any, variant string) bool {
        if value == nil { return false }
        name, _, _ := strings.Cut(reflect.TypeOf(value).Name(), "[")
        return strings.HasSuffix(name, "_"+variant)
    }
"#,
        );
    }
    writeln!(
        out,
        r#"    check := func(id int, state {ty}State) {{
        t.Helper()
        switch id {{
{checks}        }}
    }}
    states := []{ty}State{{{func}Create{name}()}}
    check(0, states[0])
    cases := []struct {{
        source int
        action {ty}Action
        dest int
    }}{{"#
    )
    .unwrap();
    for (source, action, dest) in edges(graph) {
        writeln!(
            out,
            "        {{{source}, {ty}Action{}, {}}},",
            to_pascal_case(&model.transitions[action].name),
            dest.map_or("-1".into(), |id| id.to_string())
        )
        .unwrap();
    }
    writeln!(out, r#"    }}
    for _, c := range cases {{
        next, err := {func}Step{name}(states[c.source], c.action)
        if c.dest < 0 {{
            if err == nil {{ t.Fatalf("state %d action %s: expected guard rejection", c.source, c.action) }}
            continue
        }}
        if err != nil {{ t.Fatalf("state %d action %s: %v", c.source, c.action, err) }}
        check(c.dest, next)
        if c.dest == len(states) {{ states = append(states, next) }}
    }}
}}"#).unwrap();
    out
}

fn emit_rust(model: &CheckedModel, graph: &Graph) -> String {
    let name = to_pascal_case(&model.name);
    let snake = to_snake_case(&model.name);
    let mut out = format!(
        r#"#[cfg(test)]
mod {snake}_conformance_tests {{
    use super::*;

    fn check(id: usize, state: &{name}State) {{
        match id {{
"#
    );
    for (id, node) in graph.nodes.iter().enumerate() {
        writeln!(out, "            {id} => {{").unwrap();
        check_fields(&mut out, Target::Rust, "state", &node.state.fields);
        out.push_str("            }\n");
    }
    writeln!(
        out,
        r#"            _ => panic!("unknown state {{id}}"),
        }}
    }}

    #[test]
    fn {snake}_conformance() {{
        let mut states = vec![create_{snake}()];
        check(0, &states[0]);
        let cases: &[(usize, {name}Action, Option<usize>)] = &["#
    )
    .unwrap();
    for (source, action, dest) in edges(graph) {
        writeln!(
            out,
            "            ({source}, {name}Action::{}, {dest:?}),",
            to_pascal_case(&model.transitions[action].name)
        )
        .unwrap();
    }
    writeln!(out, r#"        ];
        for &(source, action, dest) in cases {{
            let result = step_{snake}(states[source].clone(), action);
            if let Some(id) = dest {{
                let next = result.unwrap_or_else(|e| panic!("state {{source}} action {{action:?}}: {{e}}"));
                check(id, &next);
                if id == states.len() {{ states.push(next); }}
            }} else {{
                assert!(result.is_err(), "state {{source}} action {{action:?}}: expected guard rejection");
            }}
        }}
    }}
}}"#).unwrap();
    out
}

// The emitters keep these keyword mappings private.
fn ts_ident(name: &str) -> String {
    if name == crate::ast::QUERY_ROW {
        return "__query_row".into();
    }
    let camel = to_camel_case(name);
    match camel.as_str() {
        "break" | "case" | "catch" | "class" | "const" | "continue" | "debugger" | "default"
        | "delete" | "do" | "else" | "enum" | "export" | "extends" | "false" | "finally"
        | "for" | "function" | "if" | "import" | "in" | "instanceof" | "new" | "null"
        | "return" | "super" | "switch" | "this" | "throw" | "true" | "try" | "typeof" | "var"
        | "void" | "while" | "with" | "yield" | "let" | "static" | "implements" | "interface"
        | "package" | "private" | "protected" | "public" | "await" => format!("c_{}", camel),
        _ => camel,
    }
}

fn rs_ident(name: &str) -> String {
    if name == crate::ast::QUERY_ROW {
        return "__query_row".into();
    }
    let snake = to_snake_case(name);
    match snake.as_str() {
        "self" | "Self" | "super" | "crate" => format!("c_{}", snake),
        "as" | "async" | "await" | "break" | "const" | "continue" | "dyn" | "else" | "enum"
        | "extern" | "false" | "fn" | "for" | "if" | "impl" | "in" | "let" | "loop" | "match"
        | "mod" | "move" | "mut" | "pub" | "ref" | "return" | "static" | "struct" | "trait"
        | "true" | "type" | "unsafe" | "use" | "where" | "while" | "abstract" | "become"
        | "box" | "do" | "final" | "macro" | "override" | "priv" | "try" | "typeof" | "unsized"
        | "virtual" | "yield" | "gen" => format!("r#{}", snake),
        _ => snake,
    }
}

// Keep the oracle in sync with the private evaluator in formal/model.rs.
fn exec_model_stmts(stmts: &[CheckedStmt], env: &mut BTreeMap<String, ModelValue>) {
    for stmt in stmts {
        match &stmt.kind {
            CheckedStmtKind::Let { name, value, .. } | CheckedStmtKind::Set { name, value } => {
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
                (BinaryOp::Div, ModelValue::Int(a), ModelValue::Int(b)) => {
                    a.checked_div(b).map(ModelValue::Int)
                }
                (BinaryOp::Mod, ModelValue::Int(a), ModelValue::Int(b)) => {
                    a.checked_rem(b).map(ModelValue::Int)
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
            (lo <= hi).then(|| ModelValue::Int(v.clamp(lo, hi)))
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::formal::model::verify_program_models;
    use crate::formal::model_engine::ModelVerdict;

    const COUNTER: &str = r#"
public model GateCounter {
    state { gate_count: Integer = 0 }
    always "bounded": gate_count is between 0 and 2
    transition addOne when gate_count < 2 { set gate_count to gate_count + 1 }
    transition clear when gate_count > 0 { set gate_count to 0 }
    transition stay { set gate_count to gate_count }
}
"#;

    #[test]
    fn tours_cover_verifier_edges_and_guard_complement() {
        let (_, program) = crate::compile_source("main.clarity", COUNTER, &Target::all()).unwrap();
        let model = &program.modules[0].models[0];
        let plan = build_conformance_plan(model, 0);
        let report = verify_program_models(&program).remove(0);
        let ModelVerdict::Proved { stats } = report.report.verdict else {
            panic!("expected proof");
        };
        assert_eq!(plan.states_covered, stats.states_explored);
        assert_eq!(plan.transitions_covered, stats.transitions_explored);
        assert_eq!(
            (
                plan.states_covered,
                plan.transitions_covered,
                plan.negative_guards_checked
            ),
            (3, 7, 2)
        );
        let mut pairs = std::collections::BTreeSet::new();
        assert_eq!(plan.positive_tours.len(), 1);
        assert_eq!(plan.positive_tours[0].len(), 8);
        for tour in plan.positive_tours {
            let mut n = 0;
            for step in tour {
                pairs.insert((n, step.action.clone()));
                n = match step.action.as_str() {
                    "addOne" if n < 2 => n + 1,
                    "clear" if n > 0 => 0,
                    "stay" => n,
                    _ => panic!("unexpected transition"),
                };
                assert_eq!(step.expected_state["gate_count"], ModelValue::Int(n));
            }
        }
        assert_eq!(pairs.len(), 7);
        assert_eq!(plan.negative_checks.len(), 2);
        for (prefix, state, actions) in plan.negative_checks {
            let n = prefix.len() as i64;
            assert_eq!(state["gate_count"], ModelValue::Int(n));
            assert!(prefix.iter().all(|a| a == "addOne"));
            assert_eq!(actions, [if n == 0 { "clear" } else { "addOne" }]);
            assert!(pairs.insert((n, actions[0].clone())));
        }
        assert_eq!(pairs.len(), 9);
    }

    #[test]
    fn terminal_branches_repeat_only_the_shared_prefix() {
        let source = r#"
model Branch {
    state { position: Integer = 0 }
    transition start when position == 0 { set position to 1 }
    transition left when position == 1 { set position to 2 }
    transition right when position == 1 { set position to 3 }
}
"#;
        let (_, program) = crate::compile_source("main.clarity", source, &Target::all()).unwrap();
        let plan = build_conformance_plan(&program.modules[0].models[0], 4);
        assert_eq!(plan.positive_tours.len(), 2);
        let mut endings = vec![];
        for tour in plan.positive_tours {
            assert_eq!(tour.len(), 2);
            assert_eq!(tour[0].action, "start");
            endings.push(tour[1].action.clone());
        }
        endings.sort();
        assert_eq!(endings, ["left", "right"]);
    }

    #[test]
    fn limit_does_not_turn_enabled_actions_into_guard_failures() {
        let (_, program) = crate::compile_source("main.clarity", COUNTER, &Target::all()).unwrap();
        let model = &program.modules[0].models[0];
        let plan = build_conformance_plan(model, 1);
        assert_eq!(plan.states_covered, 1);
        assert_eq!(plan.transitions_covered, 1);
        assert_eq!(plan.negative_guards_checked, 1);
        assert_eq!(plan.negative_checks[0].2, ["clear"]);
    }

    #[test]
    fn suites_use_target_result_apis() {
        let (_, program) = crate::compile_source("main.clarity", COUNTER, &Target::all()).unwrap();
        let model = &program.modules[0].models[0];
        for (target, call, guard) in [
            (Target::TypeScript, "stepGateCounter(", "result.isErr()"),
            (Target::Go, "StepGateCounter(", "err == nil"),
            (Target::Rust, "step_gate_counter(", "result.is_err()"),
        ] {
            let suite = generate_model_conformance(model, target, "./main.js", 2000);
            assert!(suite.code.contains(call) && suite.code.contains(guard));
            assert_eq!(
                (
                    suite.states_covered,
                    suite.transitions_covered,
                    suite.negative_guards_checked
                ),
                (3, 7, 2)
            );
            assert!(suite.filename.starts_with("gate_counter_conformance"));
        }
    }
}
