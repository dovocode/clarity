//! Explicit-state model checker for finite systems.
//!
//! `verify_model` explores every reachable state breadth first, so safety and deadlock
//! counterexamples are as short as possible. When exploration completes, it checks liveness by
//! searching for a fair execution that avoids the promised state forever. Such an execution either
//! stops in a deadlock or circles inside one strongly connected component.

use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::hash::Hash;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Fairness {
    None,
    /// Weak fairness: no transition that remains continuously enabled across an entire cycle may be ignored forever.
    Weak,
    /// Strong fairness: no transition that is enabled at least once in a cycle may be ignored forever.
    Strong,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModelLimits {
    pub max_states: usize,
    pub max_depth: usize,
}

impl Default for ModelLimits {
    fn default() -> Self {
        Self {
            max_states: 50_000,
            max_depth: 1_000,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TemporalProperty {
    /// `[]P` (safety: holds in every reachable state)
    Always { name: String },
    /// `<>P` (liveness: every maximal fair execution reaches a state satisfying P)
    Eventually { name: String },
    /// `[]<>P` (recurrence: every maximal fair execution satisfies P infinitely often)
    AlwaysEventually { name: String },
    /// `P ~> Q` (response: from every reachable state satisfying P, every fair execution reaches Q)
    LeadsTo { name: String },
    /// Every reachable state has at least one outgoing transition
    NoDeadlock,
}

/// A state and the action that led to it. The first step of a trace has no action.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceStep<S, A> {
    pub action: Option<A>,
    pub state: S,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CounterexampleTrace<S, A> {
    /// Finite trace from an initial state to a violating state. It is a shortest one for safety and
    /// deadlock. For liveness it ends in a deadlock before the promised state.
    Finite { steps: Vec<TraceStep<S, A>> },
    /// Infinite lasso trace violating a liveness property. `stem` ends in the state where the loop
    /// starts. `cycle` lists the steps after it and ends in that same state.
    Lasso {
        stem: Vec<TraceStep<S, A>>,
        cycle: Vec<TraceStep<S, A>>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExplorationStats {
    pub states_explored: usize,
    pub transitions_explored: usize,
    pub max_depth: usize,
    /// Strongly connected components of the full graph. Zero when exploration stopped early.
    pub scc_count: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ModelVerdict<S, A> {
    Proved {
        stats: ExplorationStats,
    },
    Bounded {
        stats: ExplorationStats,
        reason: String,
    },
    Violated {
        property: String,
        detail: String,
        trace: CounterexampleTrace<S, A>,
        stats: ExplorationStats,
    },
}

/// Trait implemented by any finite-state system to be exhaustively verified.
pub trait FiniteModel {
    type State: Clone + Eq + Hash;
    type Action: Clone + Eq + Hash;

    fn initial_states(&self) -> Vec<Self::State>;
    fn transitions(&self, state: &Self::State) -> Vec<(Self::Action, Self::State)>;
    /// Returns `(property_name, detail)` for each safety property that `state` violates.
    fn check_safety(&self, state: &Self::State) -> Vec<(String, String)>;
    fn check_no_deadlock(&self) -> bool {
        false
    }
    /// Named liveness properties to verify on the explored state graph.
    fn liveness_properties(&self) -> Vec<TemporalProperty> {
        Vec::new()
    }
    /// Evaluates whether predicate `name` holds in `state`.
    /// For `LeadsTo { name }`, the engine queries `{name}::trigger` and `{name}::target`.
    fn holds_predicate(&self, _state: &Self::State, _predicate: &str) -> bool {
        false
    }
    fn fairness(&self) -> Fairness {
        Fairness::Weak
    }
    /// Maps symmetric states to one representative, so safety checks explore only one of them.
    /// Symmetric states must agree on safety and have symmetric transitions. The engine ignores
    /// this when `liveness_properties` is not empty, because folding renames actions and would make
    /// fairness inexact.
    fn canonical(&self, state: &Self::State) -> Self::State {
        state.clone()
    }
    fn format_state(&self, state: &Self::State) -> String;
    fn format_action(&self, action: &Self::Action) -> String;
}

pub struct ModelReport<S, A> {
    pub verdict: ModelVerdict<S, A>,
    pub mermaid: String,
}

/// Runs exhaustive BFS safety and deadlock checking, then liveness checking when exploration
/// completed within `limits`, and renders a Mermaid `stateDiagram-v2`.
pub fn verify_model<M: FiniteModel>(
    model: &M,
    limits: &ModelLimits,
) -> ModelReport<M::State, M::Action> {
    let properties = model.liveness_properties();
    let mut exploration = Exploration::new(model, &properties, limits);
    let early_violation = exploration.run();
    let Exploration {
        graph, stopped_by, ..
    } = exploration;

    let mut stats = graph.stats();
    let violation = match (early_violation, stopped_by) {
        (Some(violation), _) => violation,
        (None, Some(mut reason)) => {
            if properties.iter().any(is_liveness) {
                reason.push_str("; liveness properties were not checked");
            }
            return ModelReport {
                verdict: ModelVerdict::Bounded { stats, reason },
                mermaid: render_mermaid(model, &graph, None),
            };
        }
        (None, None) => {
            let everything = vec![true; graph.states.len()];
            let nodes: Vec<usize> = (0..graph.states.len()).collect();
            stats.scc_count = components(&graph.edges, &nodes, &everything).len();
            match find_liveness_violation(model, &graph, &properties) {
                Some(violation) => violation,
                None => {
                    return ModelReport {
                        verdict: ModelVerdict::Proved { stats },
                        mermaid: render_mermaid(model, &graph, None),
                    };
                }
            }
        }
    };
    ModelReport {
        mermaid: render_mermaid(model, &graph, Some(&violation)),
        verdict: ModelVerdict::Violated {
            trace: graph.resolve(&violation.path),
            property: violation.property,
            detail: violation.detail,
            stats,
        },
    }
}

fn is_liveness(property: &TemporalProperty) -> bool {
    match property {
        TemporalProperty::Eventually { .. }
        | TemporalProperty::AlwaysEventually { .. }
        | TemporalProperty::LeadsTo { .. } => true,
        TemporalProperty::Always { .. } | TemporalProperty::NoDeadlock => false,
    }
}

// ---------------------------------------------------------------------------
// Explored graph
// ---------------------------------------------------------------------------

type Edges<A> = Vec<Vec<(A, usize)>>;

/// Steps by state index. The first step has no action.
type Walk<A> = Vec<(Option<A>, usize)>;

struct Graph<S, A> {
    states: Vec<S>,
    edges: Edges<A>,
    depths: Vec<usize>,
    parents: Vec<Option<(usize, A)>>,
    initial: Vec<usize>,
}

enum Path<A> {
    Finite(Walk<A>),
    Lasso { stem: Walk<A>, cycle: Walk<A> },
}

struct Violation<A> {
    property: String,
    detail: String,
    path: Path<A>,
}

impl<S: Clone, A: Clone> Graph<S, A> {
    fn new() -> Self {
        Self {
            states: Vec::new(),
            edges: Vec::new(),
            depths: Vec::new(),
            parents: Vec::new(),
            initial: Vec::new(),
        }
    }

    fn stats(&self) -> ExplorationStats {
        ExplorationStats {
            states_explored: self.states.len(),
            transitions_explored: self.edges.iter().map(Vec::len).sum(),
            max_depth: self.depths.iter().copied().max().unwrap_or(0),
            scc_count: 0,
        }
    }

    fn shortest_walk_to(&self, target: usize) -> Walk<A> {
        walk_from_parents(&self.parents, target)
    }

    fn resolve(&self, path: &Path<A>) -> CounterexampleTrace<S, A> {
        let steps = |walk: &Walk<A>| {
            walk.iter()
                .map(|(action, index)| TraceStep {
                    action: action.clone(),
                    state: self.states[*index].clone(),
                })
                .collect()
        };
        match path {
            Path::Finite(walk) => CounterexampleTrace::Finite { steps: steps(walk) },
            Path::Lasso { stem, cycle } => CounterexampleTrace::Lasso {
                stem: steps(stem),
                cycle: steps(cycle),
            },
        }
    }
}

fn walk_from_parents<A: Clone>(parents: &[Option<(usize, A)>], target: usize) -> Walk<A> {
    let mut walk = Vec::new();
    let mut current = target;
    while let Some((previous, action)) = &parents[current] {
        walk.push((Some(action.clone()), current));
        current = *previous;
    }
    walk.push((None, current));
    walk.reverse();
    walk
}

// ---------------------------------------------------------------------------
// Breadth-first safety and deadlock search
// ---------------------------------------------------------------------------

struct Exploration<'a, M: FiniteModel> {
    model: &'a M,
    limits: &'a ModelLimits,
    always: Vec<&'a str>,
    forbids_deadlock: bool,
    folds_symmetry: bool,
    graph: Graph<M::State, M::Action>,
    index: HashMap<M::State, usize>,
    stopped_by: Option<String>,
}

impl<'a, M: FiniteModel> Exploration<'a, M> {
    fn new(model: &'a M, properties: &'a [TemporalProperty], limits: &'a ModelLimits) -> Self {
        let always = properties
            .iter()
            .filter_map(|property| match property {
                TemporalProperty::Always { name } => Some(name.as_str()),
                _ => None,
            })
            .collect();
        Self {
            model,
            limits,
            always,
            forbids_deadlock: model.check_no_deadlock()
                || properties.contains(&TemporalProperty::NoDeadlock),
            folds_symmetry: !properties.iter().any(is_liveness),
            graph: Graph::new(),
            index: HashMap::new(),
            stopped_by: None,
        }
    }

    /// Explores until the queue drains or a violation appears. A reached limit stops growth, but the
    /// states already found are still checked.
    fn run(&mut self) -> Option<Violation<M::Action>> {
        for state in self.model.initial_states() {
            let known = self.graph.states.len();
            let Some(index) = self.visit(state, None) else {
                continue;
            };
            if index == known {
                self.graph.initial.push(index);
                if let Some(violation) = self.safety_violation(index) {
                    return Some(violation);
                }
            }
        }
        if self.graph.states.is_empty() && self.stopped_by.is_none() {
            self.stopped_by = Some("the model has no initial states".to_string());
        }

        let mut current = 0;
        while current < self.graph.states.len() {
            let transitions = self.model.transitions(&self.graph.states[current]);
            if transitions.is_empty() && self.forbids_deadlock {
                return Some(Violation {
                    property: "no deadlock".to_string(),
                    detail: format!(
                        "no transition is enabled in {}",
                        self.model.format_state(&self.graph.states[current])
                    ),
                    path: Path::Finite(self.graph.shortest_walk_to(current)),
                });
            }
            for (action, state) in transitions {
                let known = self.graph.states.len();
                let Some(target) = self.visit(state, Some((current, &action))) else {
                    continue;
                };
                self.graph.edges[current].push((action, target));
                if target == known
                    && let Some(violation) = self.safety_violation(target)
                {
                    return Some(violation);
                }
            }
            current += 1;
        }
        None
    }

    /// Returns the index of `state`, storing it when it is new. `None` means a limit excluded it.
    fn visit(&mut self, state: M::State, parent: Option<(usize, &M::Action)>) -> Option<usize> {
        let key = if self.folds_symmetry {
            self.model.canonical(&state)
        } else {
            state.clone()
        };
        if let Some(&known) = self.index.get(&key) {
            return Some(known);
        }
        let depth = parent.map_or(0, |(previous, _)| self.graph.depths[previous] + 1);
        let exceeded = if self.graph.states.len() >= self.limits.max_states {
            Some(format!("state limit of {} reached", self.limits.max_states))
        } else if depth > self.limits.max_depth {
            Some(format!("depth limit of {} reached", self.limits.max_depth))
        } else {
            None
        };
        if exceeded.is_some() {
            self.stopped_by = self.stopped_by.take().or(exceeded);
            return None;
        }
        let index = self.graph.states.len();
        self.index.insert(key, index);
        self.graph.states.push(state);
        self.graph.edges.push(Vec::new());
        self.graph.depths.push(depth);
        self.graph
            .parents
            .push(parent.map(|(previous, action)| (previous, action.clone())));
        Some(index)
    }

    fn safety_violation(&self, index: usize) -> Option<Violation<M::Action>> {
        let state = &self.graph.states[index];
        let (property, detail) =
            self.model
                .check_safety(state)
                .into_iter()
                .next()
                .or_else(|| {
                    let broken = self
                        .always
                        .iter()
                        .find(|name| !self.model.holds_predicate(state, name))?;
                    Some((
                        (*broken).to_string(),
                        format!("does not hold in {}", self.model.format_state(state)),
                    ))
                })?;
        Some(Violation {
            property,
            detail,
            path: Path::Finite(self.graph.shortest_walk_to(index)),
        })
    }
}

// ---------------------------------------------------------------------------
// Liveness
// ---------------------------------------------------------------------------

fn find_liveness_violation<M: FiniteModel>(
    model: &M,
    graph: &Graph<M::State, M::Action>,
    properties: &[TemporalProperty],
) -> Option<Violation<M::Action>> {
    let where_holds = |predicate: &str| -> Vec<bool> {
        graph
            .states
            .iter()
            .map(|state| model.holds_predicate(state, predicate))
            .collect()
    };
    let everywhere: Vec<usize> = (0..graph.states.len()).collect();
    properties.iter().find_map(|property| {
        let (name, promise, target, sources) = match property {
            TemporalProperty::Always { .. } | TemporalProperty::NoDeadlock => return None,
            TemporalProperty::Eventually { name } => {
                let promise = format!("'{name}' is never reached");
                (name, promise, where_holds(name), graph.initial.clone())
            }
            TemporalProperty::AlwaysEventually { name } => {
                let promise = format!("'{name}' stops recurring");
                (name, promise, where_holds(name), everywhere.clone())
            }
            TemporalProperty::LeadsTo { name } => {
                let trigger = where_holds(&format!("{name}::trigger"));
                let sources = everywhere.iter().copied().filter(|&s| trigger[s]).collect();
                let target = where_holds(&format!("{name}::target"));
                let promise = format!("the trigger of '{name}' is never followed by its target");
                (name, promise, target, sources)
            }
        };
        let avoids: Vec<bool> = target.iter().map(|holds| !holds).collect();
        let path = find_avoiding_execution(graph, &avoids, &sources, model.fairness())?;
        let ending = match path {
            Path::Finite(_) => "the execution stops in a deadlock",
            Path::Lasso { .. } => "the execution repeats a cycle forever",
        };
        Some(Violation {
            property: name.clone(),
            detail: format!("{promise}: {ending}"),
            path,
        })
    })
}

/// Finds a maximal fair execution that, from some state in `sources` on, stays where `allowed` holds.
fn find_avoiding_execution<S: Clone, A: Clone + Eq + Hash>(
    graph: &Graph<S, A>,
    allowed: &[bool],
    sources: &[usize],
    fairness: Fairness,
) -> Option<Path<A>> {
    let (order, parents) = search_within(&graph.edges, allowed, sources);
    let walk_to = |target: usize| {
        let local = walk_from_parents(&parents, target);
        let mut walk = graph.shortest_walk_to(local[0].1);
        walk.extend(local.into_iter().skip(1));
        walk
    };
    if let Some(&stuck) = order.iter().find(|&&node| graph.edges[node].is_empty()) {
        return Some(Path::Finite(walk_to(stuck)));
    }
    let component = find_fair_component(&graph.edges, &order, fairness)?;
    let entry = order
        .iter()
        .copied()
        .find(|node| component.contains(node))?;
    Some(Path::Lasso {
        stem: walk_to(entry),
        cycle: fair_cycle(&graph.edges, &component, entry, fairness)?,
    })
}

/// Breadth-first search restricted to `allowed`. Returns the visit order and the search tree.
#[allow(clippy::type_complexity)]
fn search_within<A: Clone>(
    edges: &Edges<A>,
    allowed: &[bool],
    sources: &[usize],
) -> (Vec<usize>, Vec<Option<(usize, A)>>) {
    let mut parents = vec![None; edges.len()];
    let mut is_seen = vec![false; edges.len()];
    let mut order = Vec::new();
    for &source in sources {
        if allowed[source] && !is_seen[source] {
            is_seen[source] = true;
            order.push(source);
        }
    }
    let mut position = 0;
    while let Some(&node) = order.get(position) {
        position += 1;
        for (action, target) in &edges[node] {
            if allowed[*target] && !is_seen[*target] {
                is_seen[*target] = true;
                parents[*target] = Some((node, action.clone()));
                order.push(*target);
            }
        }
    }
    (order, parents)
}

/// Finds a component whose full tour is a fair cycle.
///
/// Weak fairness: an action enabled in all of a component but never taken inside it is also ignored
/// by every smaller cycle there, so the component is discarded. Strong fairness: a fair cycle must
/// avoid the states that enable an untaken action, so the search repeats without those states.
fn find_fair_component<A: Eq + Hash>(
    edges: &Edges<A>,
    nodes: &[usize],
    fairness: Fairness,
) -> Option<HashSet<usize>> {
    let mut pending = vec![nodes.to_vec()];
    let mut is_member = vec![false; edges.len()];
    while let Some(nodes) = pending.pop() {
        for &node in &nodes {
            is_member[node] = true;
        }
        let found = components(edges, &nodes, &is_member);
        for &node in &nodes {
            is_member[node] = false;
        }
        for component in found {
            let component: HashSet<usize> = component.into_iter().collect();
            let taken: HashSet<&A> = component
                .iter()
                .flat_map(|&node| &edges[node])
                .filter(|(_, target)| component.contains(target))
                .map(|(action, _)| action)
                .collect();
            if taken.is_empty() {
                continue;
            }
            match fairness {
                Fairness::None => return Some(component),
                Fairness::Weak => {
                    if !ignores_constant_action(edges, &component, &taken) {
                        return Some(component);
                    }
                }
                Fairness::Strong => {
                    let mut remaining: Vec<usize> = component
                        .iter()
                        .copied()
                        .filter(|&node| {
                            edges[node].iter().all(|(action, _)| taken.contains(action))
                        })
                        .collect();
                    if remaining.len() == component.len() {
                        return Some(component);
                    }
                    remaining.sort_unstable();
                    pending.push(remaining);
                }
            }
        }
    }
    None
}

fn ignores_constant_action<A: Eq + Hash>(
    edges: &Edges<A>,
    component: &HashSet<usize>,
    taken: &HashSet<&A>,
) -> bool {
    let Some(&any_node) = component.iter().next() else {
        return false;
    };
    edges[any_node].iter().any(|(action, _)| {
        !taken.contains(action)
            && component
                .iter()
                .all(|&node| is_enabled(edges, node, action))
    })
}

fn is_enabled<A: Eq>(edges: &Edges<A>, node: usize, action: &A) -> bool {
    edges[node].iter().any(|(enabled, _)| enabled == action)
}

/// Builds a cycle through `entry` that visits only what fairness demands. Each detour settles one
/// action for good, because it takes the action or visits a state that disables it.
fn fair_cycle<A: Clone + Eq + Hash>(
    edges: &Edges<A>,
    component: &HashSet<usize>,
    entry: usize,
    fairness: Fairness,
) -> Option<Walk<A>> {
    let mut cycle = walk_to_edge(edges, component, entry, |_, _, target| target == entry)?;
    loop {
        let visited: HashSet<usize> = cycle.iter().map(|&(_, node)| node).collect();
        let taken: HashSet<&A> = cycle
            .iter()
            .filter_map(|(action, _)| action.as_ref())
            .collect();
        let is_ignored = |action: &A| {
            !taken.contains(action)
                && match fairness {
                    Fairness::None => false,
                    Fairness::Weak => visited.iter().all(|&node| is_enabled(edges, node, action)),
                    Fairness::Strong => true,
                }
        };
        let ignored = cycle
            .iter()
            .flat_map(|&(_, node)| &edges[node])
            .map(|(action, _)| action)
            .find(|action| is_ignored(action))
            .cloned();
        let Some(ignored) = ignored else {
            return Some(cycle);
        };
        let detour = walk_to_edge(edges, component, entry, |_, action, target| {
            *action == ignored
                || (fairness == Fairness::Weak && !is_enabled(edges, target, &ignored))
        })?;
        let detour_end = detour.last()?.1;
        cycle.extend(detour);
        if detour_end != entry {
            cycle.extend(walk_to_edge(
                edges,
                component,
                detour_end,
                |_, _, target| target == entry,
            )?);
        }
    }
}

/// Shortest nonempty walk inside `component` from `start` whose last edge satisfies `is_goal`.
fn walk_to_edge<A: Clone>(
    edges: &Edges<A>,
    component: &HashSet<usize>,
    start: usize,
    is_goal: impl Fn(usize, &A, usize) -> bool,
) -> Option<Walk<A>> {
    let mut parents: HashMap<usize, (usize, &A)> = HashMap::new();
    let mut queue = VecDeque::from([start]);
    while let Some(node) = queue.pop_front() {
        for (action, target) in &edges[node] {
            if !component.contains(target) {
                continue;
            }
            if is_goal(node, action, *target) {
                let mut walk = vec![(Some(action.clone()), *target)];
                let mut current = node;
                while current != start {
                    let (previous, action) = parents.get(&current)?;
                    walk.push((Some((*action).clone()), current));
                    current = *previous;
                }
                walk.reverse();
                return Some(walk);
            }
            if *target != start && !parents.contains_key(target) {
                parents.insert(*target, (node, action));
                queue.push_back(*target);
            }
        }
    }
    None
}

/// Tarjan's strongly connected components of the subgraph induced by `nodes`. The explicit call
/// stack keeps deep graphs from overflowing the thread stack.
fn components<A>(edges: &Edges<A>, nodes: &[usize], is_member: &[bool]) -> Vec<Vec<usize>> {
    const UNVISITED: usize = usize::MAX;
    let mut order = vec![UNVISITED; edges.len()];
    let mut low = vec![0; edges.len()];
    let mut is_open = vec![false; edges.len()];
    let mut open = Vec::new();
    let mut next_order = 0;
    let mut found = Vec::new();
    for &root in nodes {
        if order[root] != UNVISITED {
            continue;
        }
        let mut calls = vec![(root, 0)];
        while let Some((node, next_edge)) = calls.last_mut() {
            let node = *node;
            if *next_edge == 0 {
                order[node] = next_order;
                low[node] = next_order;
                next_order += 1;
                open.push(node);
                is_open[node] = true;
            }
            if let Some(&(_, target)) = edges[node].get(*next_edge) {
                *next_edge += 1;
                if !is_member[target] {
                    continue;
                }
                if order[target] == UNVISITED {
                    calls.push((target, 0));
                } else if is_open[target] {
                    low[node] = low[node].min(order[target]);
                }
                continue;
            }
            calls.pop();
            if let Some(&(caller, _)) = calls.last() {
                low[caller] = low[caller].min(low[node]);
            }
            if low[node] == order[node] {
                let mut component = Vec::new();
                while let Some(member) = open.pop() {
                    is_open[member] = false;
                    component.push(member);
                    if member == node {
                        break;
                    }
                }
                found.push(component);
            }
        }
    }
    found
}

// ---------------------------------------------------------------------------
// Mermaid
// ---------------------------------------------------------------------------

const MAX_RENDERED_STATES: usize = 64;
const MAX_RENDERED_EDGES: usize = 256;

fn render_mermaid<M: FiniteModel>(
    model: &M,
    graph: &Graph<M::State, M::Action>,
    violation: Option<&Violation<M::Action>>,
) -> String {
    let (trace, violating): (Vec<usize>, Vec<usize>) = match violation.map(|found| &found.path) {
        None => (Vec::new(), Vec::new()),
        Some(Path::Finite(steps)) => {
            let nodes: Vec<usize> = steps.iter().map(|&(_, node)| node).collect();
            let last = nodes.last().copied().into_iter().collect();
            (nodes, last)
        }
        Some(Path::Lasso { stem, cycle }) => {
            let nodes = stem.iter().chain(cycle).map(|&(_, node)| node).collect();
            (nodes, cycle.iter().map(|&(_, node)| node).collect())
        }
    };
    let mut rendered = HashSet::new();
    // Violating states come first so that a long trace never pushes them out of the diagram.
    let mut shown: Vec<usize> = violating
        .iter()
        .rev()
        .chain(&trace)
        .copied()
        .chain(0..graph.states.len())
        .filter(|&node| rendered.insert(node))
        .take(MAX_RENDERED_STATES)
        .collect();
    shown.sort_unstable();
    let shown_set: HashSet<usize> = shown.iter().copied().collect();

    let mut lines = vec!["stateDiagram-v2".to_string()];
    for &node in &shown {
        let label = escape_label(&model.format_state(&graph.states[node]));
        lines.push(format!("    state \"{label}\" as s{node}"));
    }
    for node in graph.initial.iter().filter(|node| shown_set.contains(node)) {
        lines.push(format!("    [*] --> s{node}"));
    }

    let mut hidden_edges = 0;
    let mut edge_count = 0;
    for &node in &shown {
        let mut actions_by_target: BTreeMap<usize, Vec<String>> = BTreeMap::new();
        for (action, target) in &graph.edges[node] {
            if !shown_set.contains(target) {
                continue;
            }
            let actions = actions_by_target.entry(*target).or_default();
            let action = escape_text(&model.format_action(action));
            if !actions.contains(&action) {
                actions.push(action);
            }
        }
        for (target, actions) in actions_by_target {
            if edge_count == MAX_RENDERED_EDGES {
                hidden_edges += 1;
                continue;
            }
            edge_count += 1;
            lines.push(format!("    s{node} --> s{target}: {}", actions.join(", ")));
        }
    }

    if let Some(violation) = violation {
        lines.push("    classDef violated fill:#ffdddd,stroke:#cc0000".to_string());
        let mut marked = HashSet::new();
        for &node in violating.iter().filter(|node| shown_set.contains(node)) {
            if marked.insert(node) {
                lines.push(format!("    class s{node} violated"));
            }
        }
        if let Some(last) = violating.last() {
            lines.push(format!(
                "    note right of s{last} : VIOLATED {}",
                escape_text(&violation.property)
            ));
        }
    }
    if let Some(first) = shown.first()
        && (shown.len() < graph.states.len() || hidden_edges > 0)
    {
        lines.push(format!(
            "    note left of s{first} : Showing {} of {} states",
            shown.len(),
            graph.states.len()
        ));
    }
    lines.join("\n") + "\n"
}

/// Escapes text inside a quoted state label.
fn escape_label(text: &str) -> String {
    text.chars()
        .map(|c| match c {
            '#' => "#35;".to_string(),
            '"' => "#quot;".to_string(),
            '<' => "#lt;".to_string(),
            '>' => "#gt;".to_string(),
            c if c.is_control() => " ".to_string(),
            c => c.to_string(),
        })
        .collect()
}

/// Escapes unquoted text, where a colon or semicolon would end the label.
fn escape_text(text: &str) -> String {
    let separators_escaped: Vec<String> = text
        .split(':')
        .map(|part| {
            part.split(';')
                .map(escape_label)
                .collect::<Vec<_>>()
                .join("#59;")
        })
        .collect();
    separators_escaped.join("#58;")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
    struct Airlock {
        inner_open: bool,
        outer_open: bool,
        inner_requested: bool,
        outer_requested: bool,
    }

    /// Someone requests a door, then the door opens, then it closes again.
    struct AirlockModel {
        interlock: bool,
    }

    impl FiniteModel for AirlockModel {
        type State = Airlock;
        type Action = &'static str;

        fn initial_states(&self) -> Vec<Airlock> {
            vec![Airlock {
                inner_open: false,
                outer_open: false,
                inner_requested: false,
                outer_requested: false,
            }]
        }

        fn transitions(&self, state: &Airlock) -> Vec<(&'static str, Airlock)> {
            let state = *state;
            let mut next = Vec::new();
            if !state.inner_open && !state.inner_requested {
                next.push((
                    "request inner",
                    Airlock {
                        inner_requested: true,
                        ..state
                    },
                ));
            }
            if !state.outer_open && !state.outer_requested {
                next.push((
                    "request outer",
                    Airlock {
                        outer_requested: true,
                        ..state
                    },
                ));
            }
            if state.inner_requested && !(self.interlock && state.outer_open) {
                next.push((
                    "open inner",
                    Airlock {
                        inner_open: true,
                        inner_requested: false,
                        ..state
                    },
                ));
            }
            if state.outer_requested && !(self.interlock && state.inner_open) {
                next.push((
                    "open outer",
                    Airlock {
                        outer_open: true,
                        outer_requested: false,
                        ..state
                    },
                ));
            }
            if state.inner_open {
                next.push((
                    "close inner",
                    Airlock {
                        inner_open: false,
                        ..state
                    },
                ));
            }
            if state.outer_open {
                next.push((
                    "close outer",
                    Airlock {
                        outer_open: false,
                        ..state
                    },
                ));
            }
            next
        }

        fn check_safety(&self, state: &Airlock) -> Vec<(String, String)> {
            if state.inner_open && state.outer_open {
                vec![("one door".to_string(), "both doors are open".to_string())]
            } else {
                Vec::new()
            }
        }

        fn check_no_deadlock(&self) -> bool {
            true
        }

        fn liveness_properties(&self) -> Vec<TemporalProperty> {
            vec![
                TemporalProperty::Eventually {
                    name: "a door opened".to_string(),
                },
                TemporalProperty::AlwaysEventually {
                    name: "sealed".to_string(),
                },
            ]
        }

        fn holds_predicate(&self, state: &Airlock, predicate: &str) -> bool {
            match predicate {
                "a door opened" => state.inner_open || state.outer_open,
                "sealed" => !state.inner_open && !state.outer_open,
                other => panic!("unexpected predicate {other}"),
            }
        }

        fn format_state(&self, state: &Airlock) -> String {
            let door = |open: bool| if open { "open" } else { "closed" };
            format!(
                "inner: {}, outer: {}",
                door(state.inner_open),
                door(state.outer_open)
            )
        }

        fn format_action(&self, action: &&'static str) -> String {
            (*action).to_string()
        }
    }

    /// An explicit graph. States named in `target` satisfy the target predicate.
    #[derive(Clone)]
    struct Table {
        initial: Vec<u8>,
        edges: Vec<(u8, char, u8)>,
        trigger: Vec<u8>,
        target: Vec<u8>,
        forbidden: Vec<u8>,
        properties: Vec<TemporalProperty>,
        fairness: Fairness,
        forbids_deadlock: bool,
    }

    impl Table {
        fn new(edges: &[(u8, char, u8)]) -> Self {
            Self {
                initial: vec![0],
                edges: edges.to_vec(),
                trigger: Vec::new(),
                target: Vec::new(),
                forbidden: Vec::new(),
                properties: Vec::new(),
                fairness: Fairness::None,
                forbids_deadlock: false,
            }
        }

        fn verify(&self) -> ModelVerdict<u8, char> {
            verify_model(self, &ModelLimits::default()).verdict
        }
    }

    impl FiniteModel for Table {
        type State = u8;
        type Action = char;

        fn initial_states(&self) -> Vec<u8> {
            self.initial.clone()
        }

        fn transitions(&self, state: &u8) -> Vec<(char, u8)> {
            self.edges
                .iter()
                .filter(|(from, _, _)| from == state)
                .map(|&(_, action, to)| (action, to))
                .collect()
        }

        fn check_safety(&self, state: &u8) -> Vec<(String, String)> {
            let is_forbidden = self.forbidden.contains(state);
            is_forbidden
                .then(|| ("allowed".to_string(), format!("reached {state}")))
                .into_iter()
                .collect()
        }

        fn check_no_deadlock(&self) -> bool {
            self.forbids_deadlock
        }

        fn liveness_properties(&self) -> Vec<TemporalProperty> {
            self.properties.clone()
        }

        fn holds_predicate(&self, state: &u8, predicate: &str) -> bool {
            match predicate {
                "goal" | "goal::target" => self.target.contains(state),
                "goal::trigger" => self.trigger.contains(state),
                other => panic!("unexpected predicate {other}"),
            }
        }

        fn fairness(&self) -> Fairness {
            self.fairness
        }

        fn format_state(&self, state: &u8) -> String {
            format!("state {state}")
        }

        fn format_action(&self, action: &char) -> String {
            action.to_string()
        }
    }

    fn eventually() -> TemporalProperty {
        TemporalProperty::Eventually {
            name: "goal".to_string(),
        }
    }

    fn always_eventually() -> TemporalProperty {
        TemporalProperty::AlwaysEventually {
            name: "goal".to_string(),
        }
    }

    fn leads_to() -> TemporalProperty {
        TemporalProperty::LeadsTo {
            name: "goal".to_string(),
        }
    }

    fn actions<S, A: Clone>(steps: &[TraceStep<S, A>]) -> Vec<Option<A>> {
        steps.iter().map(|step| step.action.clone()).collect()
    }

    #[test]
    fn interlocked_airlock_is_proved() {
        let report = verify_model(&AirlockModel { interlock: true }, &ModelLimits::default());
        let ModelVerdict::Proved { stats } = report.verdict else {
            panic!("expected a proof, got {:?}", report.verdict);
        };
        assert_eq!(stats.states_explored, 8);
        assert_eq!(stats.scc_count, 1);
        assert!(!report.mermaid.contains("VIOLATED"));
    }

    #[test]
    fn airlock_without_interlock_opens_both_doors_in_four_steps() {
        let report = verify_model(&AirlockModel { interlock: false }, &ModelLimits::default());
        let ModelVerdict::Violated {
            property,
            trace: CounterexampleTrace::Finite { steps },
            ..
        } = report.verdict
        else {
            panic!("expected a finite violation, got {:?}", report.verdict);
        };
        assert_eq!(property, "one door");
        assert_eq!(steps.len(), 5, "the initial state and four actions");
        assert!(steps[4].state.inner_open && steps[4].state.outer_open);
        let mut taken = actions(&steps)[1..].to_vec();
        taken.sort_unstable();
        assert_eq!(
            taken,
            [
                Some("open inner"),
                Some("open outer"),
                Some("request inner"),
                Some("request outer")
            ]
        );
        assert!(report.mermaid.contains("VIOLATED one door"));
    }

    #[test]
    fn reports_the_shortest_path_to_a_deadlock() {
        let mut table = Table::new(&[
            (0, 'a', 1),
            (1, 'b', 2),
            (2, 'c', 3),
            (0, 'd', 2),
            (1, 'e', 0),
        ]);
        assert!(matches!(table.verify(), ModelVerdict::Proved { .. }));
        table.forbids_deadlock = true;
        let expected = CounterexampleTrace::Finite {
            steps: vec![
                TraceStep {
                    action: None,
                    state: 0,
                },
                TraceStep {
                    action: Some('d'),
                    state: 2,
                },
                TraceStep {
                    action: Some('c'),
                    state: 3,
                },
            ],
        };
        let ModelVerdict::Violated {
            property, trace, ..
        } = table.verify()
        else {
            panic!("expected a deadlock");
        };
        assert_eq!(
            (property.as_str(), trace),
            ("no deadlock", expected.clone())
        );

        table.forbids_deadlock = false;
        table.properties = vec![TemporalProperty::NoDeadlock];
        assert!(matches!(
            table.verify(),
            ModelVerdict::Violated { trace, .. } if trace == expected
        ));
    }

    #[test]
    fn checks_initial_states_for_safety() {
        let mut table = Table::new(&[(0, 'a', 0)]);
        table.forbidden = vec![0];
        assert!(matches!(
            table.verify(),
            ModelVerdict::Violated { trace: CounterexampleTrace::Finite { steps }, .. }
                if steps.len() == 1
        ));
    }

    #[test]
    fn always_properties_use_the_named_predicate() {
        let mut table = Table::new(&[(0, 'a', 1), (1, 'b', 0)]);
        table.properties = vec![TemporalProperty::Always {
            name: "goal".to_string(),
        }];
        table.target = vec![0, 1];
        assert!(matches!(table.verify(), ModelVerdict::Proved { .. }));
        table.target = vec![0];
        assert!(matches!(
            table.verify(),
            ModelVerdict::Violated { property, .. } if property == "goal"
        ));
    }

    #[test]
    fn weak_fairness_rules_out_an_idle_loop() {
        for property in [eventually(), always_eventually(), leads_to()] {
            let mut table = Table::new(&[(0, 'i', 0), (0, 'w', 1), (1, 'r', 0)]);
            table.trigger = vec![0];
            table.target = vec![1];
            table.properties = vec![property];
            let ModelVerdict::Violated {
                trace: CounterexampleTrace::Lasso { stem, cycle },
                ..
            } = table.verify()
            else {
                panic!("expected a lasso without fairness");
            };
            assert_eq!(
                stem,
                [TraceStep {
                    action: None,
                    state: 0
                }]
            );
            assert_eq!(
                cycle,
                [TraceStep {
                    action: Some('i'),
                    state: 0
                }]
            );
            table.fairness = Fairness::Weak;
            assert!(matches!(table.verify(), ModelVerdict::Proved { .. }));
        }
    }

    /// A lock that another worker keeps taking: `enter` is enabled again and again, but not always.
    #[test]
    fn strong_fairness_is_needed_when_a_lock_is_contended() {
        let mut table = Table::new(&[(0, 'l', 1), (1, 'u', 0), (0, 'e', 2), (2, 'x', 0)]);
        table.trigger = vec![0];
        table.target = vec![2];
        table.properties = vec![leads_to()];
        table.fairness = Fairness::Weak;
        let ModelVerdict::Violated {
            trace: CounterexampleTrace::Lasso { cycle, .. },
            ..
        } = table.verify()
        else {
            panic!("weak fairness allows starvation");
        };
        assert_eq!(actions(&cycle), [Some('l'), Some('u')]);
        table.fairness = Fairness::Strong;
        assert!(matches!(table.verify(), ModelVerdict::Proved { .. }));
    }

    #[test]
    fn a_deadlock_before_the_promise_breaks_liveness_under_any_fairness() {
        for fairness in [Fairness::None, Fairness::Weak, Fairness::Strong] {
            let mut table = Table::new(&[(0, 'a', 1), (0, 'b', 2), (2, 'c', 2)]);
            table.target = vec![2];
            table.properties = vec![eventually()];
            table.fairness = fairness;
            assert!(matches!(
                table.verify(),
                ModelVerdict::Violated { trace: CounterexampleTrace::Finite { steps }, .. }
                    if steps.last().is_some_and(|step| step.state == 1)
            ));
        }
    }

    #[test]
    fn eventually_ignores_loops_after_the_promise() {
        let mut table = Table::new(&[(0, 'a', 1), (1, 'b', 2), (2, 'c', 2)]);
        table.target = vec![1];
        table.properties = vec![eventually()];
        assert!(matches!(table.verify(), ModelVerdict::Proved { .. }));
        table.properties = vec![always_eventually()];
        assert!(matches!(table.verify(), ModelVerdict::Violated { .. }));
    }

    struct Counter {
        last: u32,
    }

    impl FiniteModel for Counter {
        type State = u32;
        type Action = ();

        fn initial_states(&self) -> Vec<u32> {
            vec![0]
        }

        fn transitions(&self, state: &u32) -> Vec<((), u32)> {
            vec![((), if *state == self.last { 0 } else { state + 1 })]
        }

        fn check_safety(&self, _state: &u32) -> Vec<(String, String)> {
            Vec::new()
        }

        fn liveness_properties(&self) -> Vec<TemporalProperty> {
            vec![TemporalProperty::AlwaysEventually {
                name: "zero".to_string(),
            }]
        }

        fn holds_predicate(&self, state: &u32, _predicate: &str) -> bool {
            *state == 0
        }

        fn format_state(&self, state: &u32) -> String {
            format!("count \"{state}\"")
        }

        fn format_action(&self, _action: &()) -> String {
            "tick: next".to_string()
        }
    }

    #[test]
    fn a_reached_limit_is_never_a_proof() {
        let counter = Counter { last: 9 };
        let verify = |max_states, max_depth| {
            verify_model(
                &counter,
                &ModelLimits {
                    max_states,
                    max_depth,
                },
            )
            .verdict
        };
        for (max_states, max_depth, limit) in [
            (5, 100, "state limit of 5"),
            (100, 5, "depth limit of 5"),
            (0, 5, "state limit of 0"),
        ] {
            match verify(max_states, max_depth) {
                ModelVerdict::Bounded { stats, reason } => {
                    assert!(reason.contains(limit), "{reason}");
                    assert!(reason.contains("liveness"), "{reason}");
                    assert!(stats.states_explored <= max_states);
                }
                other => panic!("expected a bounded result, got {other:?}"),
            }
        }
        // The limits exactly cover ten states at depths zero to nine.
        assert!(matches!(verify(10, 9), ModelVerdict::Proved { .. }));
    }

    #[test]
    fn a_model_without_initial_states_is_not_a_proof() {
        let mut table = Table::new(&[]);
        table.initial = Vec::new();
        assert!(matches!(table.verify(), ModelVerdict::Bounded { .. }));
    }

    #[test]
    fn deep_graphs_do_not_overflow_the_stack() {
        let limits = ModelLimits {
            max_states: 200_000,
            max_depth: 200_000,
        };
        let report = verify_model(&Counter { last: 99_999 }, &limits);
        assert!(matches!(
            report.verdict,
            ModelVerdict::Proved { stats } if stats.states_explored == 100_000 && stats.scc_count == 1
        ));
        assert!(report.mermaid.contains("Showing 64 of 100000 states"));
        assert!(report.mermaid.len() < 20_000);
    }

    /// Interchangeable workers that each step from idle to busy to done.
    struct Workers {
        folds: bool,
    }

    impl FiniteModel for Workers {
        type State = [u8; 4];
        type Action = usize;

        fn initial_states(&self) -> Vec<[u8; 4]> {
            vec![[0; 4]]
        }

        fn transitions(&self, state: &[u8; 4]) -> Vec<(usize, [u8; 4])> {
            (0..state.len())
                .filter(|&worker| state[worker] < 2)
                .map(|worker| {
                    let mut next = *state;
                    next[worker] += 1;
                    (worker, next)
                })
                .collect()
        }

        fn check_safety(&self, state: &[u8; 4]) -> Vec<(String, String)> {
            let is_finished = state.iter().all(|&stage| stage == 2);
            is_finished
                .then(|| ("unfinished".to_string(), "all done".to_string()))
                .into_iter()
                .collect()
        }

        fn canonical(&self, state: &[u8; 4]) -> [u8; 4] {
            let mut sorted = *state;
            if self.folds {
                sorted.sort_unstable();
            }
            sorted
        }

        fn format_state(&self, state: &[u8; 4]) -> String {
            format!("{state:?}")
        }

        fn format_action(&self, action: &usize) -> String {
            format!("step {action}")
        }
    }

    #[test]
    fn symmetry_folding_shrinks_the_search_and_keeps_real_traces() {
        let explore =
            |folds| match verify_model(&Workers { folds }, &ModelLimits::default()).verdict {
                ModelVerdict::Violated {
                    trace: CounterexampleTrace::Finite { steps },
                    stats,
                    ..
                } => (steps, stats.states_explored),
                other => panic!("expected a violation, got {other:?}"),
            };
        let (full_steps, full_states) = explore(false);
        let (folded_steps, folded_states) = explore(true);
        assert_eq!((full_states, folded_states), (81, 15));
        assert_eq!(full_steps.len(), folded_steps.len());
        let model = Workers { folds: true };
        for pair in folded_steps.windows(2) {
            let action = pair[1].action.expect("later steps have an action");
            assert!(
                model
                    .transitions(&pair[0].state)
                    .contains(&(action, pair[1].state))
            );
        }
    }

    #[test]
    fn mermaid_shows_the_graph_and_the_violation() {
        let mut table = Table::new(&[(0, 'a', 1), (0, 'b', 1), (1, 'c', 0)]);
        table.forbidden = vec![1];
        let violated = verify_model(&table, &ModelLimits::default()).mermaid;
        assert_eq!(
            violated,
            "\
stateDiagram-v2
    state \"state 0\" as s0
    state \"state 1\" as s1
    [*] --> s0
    s0 --> s1: a
    classDef violated fill:#ffdddd,stroke:#cc0000
    class s1 violated
    note right of s1 : VIOLATED allowed
"
        );
        table.forbidden = Vec::new();
        let proved = verify_model(&table, &ModelLimits::default()).mermaid;
        assert!(
            proved.contains("    s0 --> s1: a, b\n    s1 --> s0: c\n"),
            "{proved}"
        );

        let escaped = verify_model(&Counter { last: 1 }, &ModelLimits::default()).mermaid;
        assert!(
            escaped.contains("state \"count #quot;0#quot;\" as s0"),
            "{escaped}"
        );
        assert!(escaped.contains("s0 --> s1: tick#58; next"), "{escaped}");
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

        fn subset(&mut self, size: u8) -> Vec<u8> {
            (0..size).filter(|_| self.below(3) == 0).collect()
        }
    }

    fn reachable(table: &Table, from: &[u8], allowed: &[u8]) -> Vec<u8> {
        let mut seen: Vec<u8> = from
            .iter()
            .copied()
            .filter(|s| allowed.contains(s))
            .collect();
        let mut position = 0;
        while let Some(state) = seen.get(position).copied() {
            position += 1;
            for (_, next) in table.transitions(&state) {
                if allowed.contains(&next) && !seen.contains(&next) {
                    seen.push(next);
                }
            }
        }
        seen
    }

    fn is_fair_loop(table: &Table, states: &[u8], taken: &[char]) -> bool {
        let is_enabled = |state: &u8, action: char| {
            table
                .transitions(state)
                .iter()
                .any(|&(enabled, _)| enabled == action)
        };
        ['a', 'b', 'c'].into_iter().all(|action| {
            taken.contains(&action)
                || match table.fairness {
                    Fairness::None => true,
                    Fairness::Weak => !states.iter().all(|state| is_enabled(state, action)),
                    Fairness::Strong => !states.iter().any(|state| is_enabled(state, action)),
                }
        })
    }

    /// Reference answer: tries every set of states as the set a run visits forever.
    fn can_avoid_target(table: &Table, size: u8, sources: &[u8]) -> bool {
        let avoiding: Vec<u8> = (0..size).filter(|s| !table.target.contains(s)).collect();
        let region = reachable(table, sources, &avoiding);
        let can_stop = region
            .iter()
            .any(|state| table.transitions(state).is_empty());
        can_stop
            || (1u32..1 << size).any(|mask| {
                let states: Vec<u8> = (0..size).filter(|s| mask & (1 << s) != 0).collect();
                let taken: Vec<char> = states
                    .iter()
                    .flat_map(|state| table.transitions(state))
                    .filter(|(_, next)| states.contains(next))
                    .map(|(action, _)| action)
                    .collect();
                states.iter().all(|state| region.contains(state))
                    && !taken.is_empty()
                    && states
                        .iter()
                        .all(|state| reachable(table, &[*state], &states).len() == states.len())
                    && is_fair_loop(table, &states, &taken)
            })
    }

    fn assert_is_execution(table: &Table, steps: &[TraceStep<u8, char>]) {
        for pair in steps.windows(2) {
            let action = pair[1].action.expect("later steps have an action");
            assert!(
                table
                    .transitions(&pair[0].state)
                    .contains(&(action, pair[1].state))
            );
        }
    }

    #[test]
    fn liveness_agrees_with_exhaustive_loop_enumeration() {
        const SIZE: u8 = 5;
        let mut random = Random(0x2545_F491_4F6C_DD1D);
        let mut tally = [0; 2];
        for round in 0..3_000 {
            let edges: Vec<(u8, char, u8)> = (0..4 + random.below(8))
                .map(|_| {
                    let from = random.below(u64::from(SIZE)) as u8;
                    let action = ['a', 'b', 'c'][random.below(3) as usize];
                    (from, action, random.below(u64::from(SIZE)) as u8)
                })
                .collect();
            let mut table = Table::new(&edges);
            table.trigger = random.subset(SIZE);
            table.target = random.subset(SIZE);
            table.fairness =
                [Fairness::None, Fairness::Weak, Fairness::Strong][random.below(3) as usize];
            let everything: Vec<u8> = (0..SIZE).collect();
            let visited = reachable(&table, &[0], &everything);
            let triggered = visited
                .iter()
                .copied()
                .filter(|s| table.trigger.contains(s))
                .collect();
            for (property, sources) in [
                (eventually(), vec![0]),
                (always_eventually(), visited.clone()),
                (leads_to(), triggered),
            ] {
                table.properties = vec![property];
                let expected = can_avoid_target(&table, SIZE, &sources);
                tally[usize::from(expected)] += 1;
                let trace = match table.verify() {
                    ModelVerdict::Proved { .. } => {
                        assert!(!expected, "round {round}: missed a violation in {edges:?}");
                        continue;
                    }
                    ModelVerdict::Violated { trace, .. } => trace,
                    ModelVerdict::Bounded { reason, .. } => panic!("unexpected limit: {reason}"),
                };
                assert!(expected, "round {round}: spurious violation in {edges:?}");
                match trace {
                    CounterexampleTrace::Finite { steps } => {
                        assert_eq!(steps[0].state, 0);
                        assert_is_execution(&table, &steps);
                        let last = steps[steps.len() - 1].state;
                        assert!(
                            table.transitions(&last).is_empty() && !table.target.contains(&last)
                        );
                    }
                    CounterexampleTrace::Lasso { stem, cycle } => {
                        assert_eq!(stem[0].state, 0);
                        assert_eq!(stem.last().map(|s| s.state), cycle.last().map(|s| s.state));
                        let run: Vec<_> = stem.iter().chain(&cycle).cloned().collect();
                        assert_is_execution(&table, &run);
                        let states: Vec<u8> = cycle.iter().map(|step| step.state).collect();
                        let taken: Vec<char> =
                            cycle.iter().filter_map(|step| step.action).collect();
                        assert!(states.iter().all(|state| !table.target.contains(state)));
                        assert!(
                            is_fair_loop(&table, &states, &taken),
                            "unfair loop in {edges:?}"
                        );
                    }
                }
            }
        }
        assert!(tally.iter().all(|&count| count > 1_000), "{tally:?}");
    }
}
