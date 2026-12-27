//! Zero-dependency BLAKE3 Content-Addressed Persistent Incremental Store.
//!
//! Surpasses Blood's incremental query store and pure-test caching with:
//! - Whitespace- and comment-invariant canonical AST + transitive dependency DAG BLAKE3 hashing.
//! - Cycle-safe SCC transitive hashing so editing one leaf function invalidates ONLY its callers
//!   and calling properties while leaving every unrelated function, model, and property cached.
//! - Atomic BLAKE3-verified disk persistence (`store.v1`) for contract proofs, model verdicts,
//!   property runs, and benchmark baselines (zero external crates, `#![forbid(unsafe_code)]`).

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

use crate::ast::{BudgetClause, RetryPolicy, Target};
use crate::formal::cas::{Blake3Hasher, blake3_hex, hex};
use crate::formal::model_engine::ExplorationStats;
use crate::formal::smt::SolverMode;
use crate::project::LoadedProject;
use crate::types::*;

#[derive(Debug, Clone, Default)]
pub struct ItemHashes {
    pub functions: BTreeMap<String, String>,
    pub models: BTreeMap<String, String>,
    pub properties: BTreeMap<String, String>,
    pub tests: BTreeMap<String, String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CachedContractVerdict {
    pub proved: usize,
    pub disproved: usize,
    pub unknown: usize,
    pub summary_lines: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CachedModelVerdict {
    pub status: String,
    pub states: usize,
    pub transitions: usize,
    pub max_depth: usize,
    pub scc_count: usize,
    pub detail: String,
}

impl CachedModelVerdict {
    pub fn proved(stats: &ExplorationStats) -> Self {
        Self {
            status: "proved".to_string(),
            states: stats.states_explored,
            transitions: stats.transitions_explored,
            max_depth: stats.max_depth,
            scc_count: stats.scc_count,
            detail: String::new(),
        }
    }

    pub fn stats(&self) -> ExplorationStats {
        ExplorationStats {
            states_explored: self.states,
            transitions_explored: self.transitions,
            max_depth: self.max_depth,
            scc_count: self.scc_count,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CachedPropertyVerdict {
    pub passed: bool,
    pub trials: usize,
    pub seed: u64,
    pub detail: String,
    pub replay_token: String,
}

impl CachedPropertyVerdict {
    pub fn passed(trials: usize, seed: u64) -> Self {
        Self {
            passed: true,
            trials,
            seed,
            detail: String::new(),
            replay_token: String::new(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CachedTestVerdict {
    pub passed: bool,
    pub skipped: bool,
    pub detail: String,
}

impl CachedTestVerdict {
    pub fn passed() -> Self {
        Self {
            passed: true,
            skipped: false,
            detail: String::new(),
        }
    }
}

/// Options key of unit test verdicts.
pub const UNIT_TEST_OPTIONS_KEY: &str = "unit-test=v1";

/// Options key of every model verdict. Models have no command-line options.
pub const MODEL_OPTIONS_KEY: &str = "model=v1";

/// Options key of property verdicts, shared by `clarity test` and `clarity verify`.
pub fn property_options_key(seeds: &[u64], trials: usize, replay: Option<&str>) -> String {
    format!("seeds={seeds:?}:trials={trials}:replay={replay:?}")
}

#[derive(Debug, Clone, PartialEq)]
pub struct BenchBaseline {
    pub tag: String,
    pub metrics_ms: BTreeMap<String, f64>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct IncrementalStats {
    pub contracts_cached: usize,
    pub contracts_executed: usize,
    pub models_cached: usize,
    pub models_executed: usize,
    pub properties_cached: usize,
    pub properties_executed: usize,
    pub tests_cached: usize,
    pub tests_executed: usize,
}

impl IncrementalStats {
    pub fn total_cached(&self) -> usize {
        self.contracts_cached + self.models_cached + self.properties_cached + self.tests_cached
    }

    pub fn total_executed(&self) -> usize {
        self.contracts_executed
            + self.models_executed
            + self.properties_executed
            + self.tests_executed
    }
}

/// Computes canonical per-item BLAKE3 hashes and their transitive dependency closure hashes.
///
/// Editing comments/whitespace preserves every hash identically.
/// Editing a leaf function `f` changes the hash of `f`, of every function that reaches `f` through
/// a call, a contract, a refinement, or a `decreases` clause, and of every property that reaches
/// one of those. Records, choices, classes, and capabilities count as dependencies in the same way.
pub fn compute_transitive_hashes(program: &CheckedProgram) -> ItemHashes {
    let mut items: BTreeMap<ItemId, DirectHash> = BTreeMap::new();
    for module in &program.modules {
        let mut add = |kind, name: &str, hash: DirectHash| {
            items.insert((kind, module.id, name.to_string()), hash);
        };
        for func in &module.functions {
            let hash = ItemHasher::run(program, |h| h.function(func));
            add(ItemKind::Function, &func.name, hash);
        }
        for record in &module.records {
            let hash = ItemHasher::run(program, |h| h.record(record));
            add(ItemKind::Record, &record.name, hash);
        }
        for choice in &module.choices {
            let hash = ItemHasher::run(program, |h| h.choice(choice));
            add(ItemKind::Choice, &choice.name, hash);
        }
        for class in &module.classes {
            let hash = ItemHasher::run(program, |h| h.class(class));
            add(ItemKind::Class, &class.name, hash);
        }
        for capability in &module.capabilities {
            let hash = ItemHasher::run(program, |h| h.capability(capability));
            add(ItemKind::Capability, &capability.name, hash);
        }
        for callable in module.external_callables.values() {
            let hash = ItemHasher::run(program, |h| h.external_callable(callable));
            add(ItemKind::ExternalCallable, &callable.name, hash);
        }
        for external in module.external_types.values() {
            let hash = ItemHasher::run(program, |h| h.external_type(external));
            add(ItemKind::ExternalType, &external.name, hash);
        }
    }

    let closure = |key: &str, direct: &DirectHash| transitive_hash(program, &items, key, direct);
    let mut functions = BTreeMap::new();
    let mut models = BTreeMap::new();
    let mut properties = BTreeMap::new();
    let mut tests = BTreeMap::new();
    for module in &program.modules {
        for func in &module.functions {
            let key = qualified_fn_key(&module.name, &func.name);
            let id = (ItemKind::Function, module.id, func.name.clone());
            let hash = closure(&key, &items[&id]);
            functions.insert(key, hash);
        }
        for model in &module.models {
            let key = format!("{}::{}", module.name, model.name);
            let hash = closure(&key, &ItemHasher::run(program, |h| h.model(model)));
            models.insert(key, hash);
        }
        for property in &module.properties {
            let key = format!("{}::{}", module.name, property.name);
            let hash = closure(&key, &ItemHasher::run(program, |h| h.property(property)));
            properties.insert(key, hash);
        }
        for test in &module.tests {
            let key = format!("{}::{}", module.name, test.name);
            let hash = closure(&key, &ItemHasher::run(program, |h| h.unit_test(test)));
            tests.insert(key, hash);
        }
    }

    ItemHashes {
        functions,
        models,
        properties,
        tests,
    }
}

pub fn qualified_fn_key(module_name: &str, fn_name: &str) -> String {
    format!("{module_name}::{fn_name}")
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum ItemKind {
    Function,
    Record,
    Choice,
    Class,
    Capability,
    ExternalCallable,
    ExternalType,
}

/// Kind, module id, and name of a declaration that a proof can depend on.
type ItemId = (ItemKind, usize, String);

struct DirectHash {
    digest: [u8; 32],
    deps: BTreeSet<ItemId>,
}

/// Hashes `direct` with the direct hash of everything it reaches. Handles recursive items.
fn transitive_hash(
    program: &CheckedProgram,
    items: &BTreeMap<ItemId, DirectHash>,
    key: &str,
    direct: &DirectHash,
) -> String {
    let mut reached: BTreeSet<&ItemId> = BTreeSet::new();
    let mut pending: Vec<&ItemId> = direct.deps.iter().collect();
    while let Some(id) = pending.pop() {
        if reached.insert(id)
            && let Some(item) = items.get(id)
        {
            pending.extend(&item.deps);
        }
    }
    let mut hasher = ItemHasher::new(program);
    hasher.text(key);
    hasher.hasher.update(&direct.digest);
    for id in reached {
        let (kind, module_id, name) = id;
        hasher.byte(*kind as u8);
        hasher.module(*module_id);
        hasher.text(name);
        // A dependency without a declaration still counts through its name.
        let digest = items.get(id).map_or([0; 32], |item| item.digest);
        hasher.hasher.update(&digest);
    }
    hex(&hasher.hasher.finalize())
}

/// Hashes checked declarations without their spans and records what they depend on.
///
/// Every `match` lists each variant and every pattern names each field. A new variant or field
/// fails to compile here until someone decides how it affects a proof.
struct ItemHasher<'a> {
    program: &'a CheckedProgram,
    hasher: Blake3Hasher,
    deps: BTreeSet<ItemId>,
}

impl<'a> ItemHasher<'a> {
    fn new(program: &'a CheckedProgram) -> Self {
        Self {
            program,
            hasher: Blake3Hasher::new(),
            deps: BTreeSet::new(),
        }
    }

    fn run(program: &'a CheckedProgram, hash: impl FnOnce(&mut Self)) -> DirectHash {
        let mut hasher = Self::new(program);
        hash(&mut hasher);
        DirectHash {
            digest: hasher.hasher.finalize(),
            deps: hasher.deps,
        }
    }

    fn byte(&mut self, value: u8) {
        self.hasher.update(&[value]);
    }

    fn flag(&mut self, value: bool) {
        self.byte(u8::from(value));
    }

    fn number(&mut self, value: u64) {
        self.hasher.update(&value.to_le_bytes());
    }

    fn text(&mut self, value: &str) {
        self.number(value.len() as u64);
        self.hasher.update(value.as_bytes());
    }

    fn debug(&mut self, value: impl std::fmt::Debug) {
        self.text(&format!("{value:?}"));
    }

    fn list<T>(&mut self, values: &[T], mut hash: impl FnMut(&mut Self, &T)) {
        self.number(values.len() as u64);
        for value in values {
            hash(self, value);
        }
    }

    fn option<T>(&mut self, value: Option<&T>, hash: impl FnOnce(&mut Self, &T)) {
        self.flag(value.is_some());
        if let Some(value) = value {
            hash(self, value);
        }
    }

    fn texts(&mut self, values: &[String]) {
        self.list(values, |h, value| h.text(value));
    }

    /// Module names are unique, and unlike ids they do not shift when a project gains a module.
    fn module(&mut self, module_id: usize) {
        match self.program.modules.get(module_id) {
            Some(module) => self.text(&module.name),
            None => self.number(module_id as u64),
        }
    }

    fn depend(&mut self, kind: ItemKind, module_id: usize, name: &str) {
        self.module(module_id);
        self.text(name);
        self.deps.insert((kind, module_id, name.to_string()));
    }

    fn fields(&mut self, fields: &[(String, Type)]) {
        self.list(fields, |h, (name, ty)| {
            h.text(name);
            h.ty(ty);
        });
    }

    fn by_target<T>(&mut self, map: &HashMap<Target, T>, mut hash: impl FnMut(&mut Self, &T)) {
        let sorted: BTreeMap<&str, &T> = map.iter().map(|(t, value)| (t.as_str(), value)).collect();
        self.number(sorted.len() as u64);
        for (target, value) in sorted {
            self.text(target);
            hash(self, value);
        }
    }

    fn function(&mut self, func: &CheckedFunction) {
        let CheckedFunction {
            public,
            is_pure,
            is_async,
            is_generator,
            name,
            type_params,
            params,
            param_refinements,
            return_type,
            return_refinement,
            inferred_return_type,
            uses,
            runtime_caps,
            requires,
            ensures,
            decreases,
            budget,
            body,
            span: _,
        } = func;
        self.text(name);
        for flag in [public, is_pure, is_async, is_generator, inferred_return_type] {
            self.flag(*flag);
        }
        self.texts(type_params);
        self.fields(params);
        self.list(param_refinements, |h, refinement| {
            h.option(refinement.as_ref(), Self::refinement);
        });
        self.ty(return_type);
        self.option(return_refinement.as_ref(), Self::refinement);
        self.texts(uses);
        self.list(runtime_caps, |h, (name, module_id)| {
            h.depend(ItemKind::Capability, *module_id, name);
        });
        self.contracts(requires);
        self.contracts(ensures);
        self.option(decreases.as_ref(), Self::expr);
        self.option(budget.as_ref(), |h, budget| {
            let BudgetClause {
                max_allocs,
                max_steps,
                max_stack,
                span: _,
            } = budget;
            h.debug((max_allocs, max_steps, max_stack));
        });
        match body {
            CheckedFunctionBody::Portable(stmts) => {
                self.byte(0);
                self.stmts(stmts);
            }
            CheckedFunctionBody::TargetSpecific(blocks) => {
                self.byte(1);
                self.by_target(blocks, |h, stmts| h.stmts(stmts));
            }
        }
    }

    fn contracts(&mut self, contracts: &[CheckedContract]) {
        self.list(contracts, |h, contract| {
            let CheckedContract {
                label,
                expr,
                span: _,
            } = contract;
            h.option(label.as_ref(), |h, label| h.text(label));
            h.expr(expr);
        });
    }

    fn refinement(&mut self, refinement: &CheckedRefinement) {
        let CheckedRefinement {
            type_name,
            binder,
            predicate,
            int_bounds,
            span: _,
        } = refinement;
        self.text(type_name);
        self.text(binder);
        self.expr(predicate);
        self.debug(int_bounds);
    }

    fn record(&mut self, record: &CheckedRecord) {
        let CheckedRecord {
            public,
            is_linear,
            name,
            type_params,
            fields,
            c_field_abi,
            invariants,
        } = record;
        self.text(name);
        self.flag(*public);
        self.flag(*is_linear);
        self.texts(type_params);
        self.fields(fields);
        self.debug(c_field_abi);
        self.contracts(invariants);
    }

    fn choice(&mut self, choice: &CheckedChoice) {
        let CheckedChoice {
            public,
            is_linear,
            name,
            type_params,
            variants,
        } = choice;
        self.text(name);
        self.flag(*public);
        self.flag(*is_linear);
        self.texts(type_params);
        self.list(variants, |h, CheckedVariant { name, fields }| {
            h.text(name);
            h.fields(fields);
        });
    }

    fn decorators(&mut self, decorators: &[CheckedDecoratorCall]) {
        self.list(decorators, |h, decorator| {
            let CheckedDecoratorCall {
                name,
                args,
                span: _,
            } = decorator;
            h.text(name);
            h.exprs(args);
        });
    }

    fn class(&mut self, class: &CheckedClass) {
        let CheckedClass {
            public,
            name,
            type_params,
            decorators,
            injected_fields,
            methods,
            span: _,
        } = class;
        self.text(name);
        self.flag(*public);
        self.texts(type_params);
        self.decorators(decorators);
        self.list(injected_fields, |h, field| {
            let CheckedClassField {
                name,
                ty,
                decorators,
                span: _,
            } = field;
            h.text(name);
            h.ty(ty);
            h.decorators(decorators);
        });
        self.list(methods, |h, method| {
            let CheckedClassMethod {
                public,
                is_async,
                is_generator,
                name,
                params,
                return_type,
                decorators,
                body,
                span: _,
            } = method;
            h.text(name);
            for flag in [public, is_async, is_generator] {
                h.flag(*flag);
            }
            h.list(params, |h, param| {
                let CheckedParam {
                    name,
                    ty,
                    decorators,
                } = param;
                h.text(name);
                h.ty(ty);
                h.decorators(decorators);
            });
            h.ty(return_type);
            h.decorators(decorators);
            h.stmts(body);
        });
    }

    fn capability(&mut self, capability: &CheckedCapability) {
        let CheckedCapability {
            public,
            name,
            methods,
            span: _,
        } = capability;
        self.text(name);
        self.flag(*public);
        self.list(methods, |h, method| {
            let CheckedCapabilityMethod {
                name,
                params,
                return_type,
                span: _,
            } = method;
            h.text(name);
            h.fields(params);
            h.ty(return_type);
        });
    }

    fn external_callable(&mut self, callable: &CheckedExternalCallable) {
        let CheckedExternalCallable {
            name,
            is_async,
            params,
            return_type,
            bindings,
        } = callable;
        self.text(name);
        self.flag(*is_async);
        self.fields(params);
        self.ty(return_type);
        self.by_target(bindings, |h, binding| h.debug(binding));
    }

    fn external_type(&mut self, external: &CheckedExternalType) {
        let CheckedExternalType { name, target_types } = external;
        self.text(name);
        self.by_target(target_types, |h, spec| h.debug(spec));
    }

    fn model(&mut self, model: &CheckedModel) {
        let CheckedModel {
            public,
            name,
            state_fields,
            symmetry_groups,
            properties,
            transitions,
            fairness,
            max_states,
            span: _,
        } = model;
        self.text(name);
        self.flag(*public);
        self.list(state_fields, |h, field| {
            let CheckedModelStateField {
                name,
                ty,
                initial,
                span: _,
            } = field;
            h.text(name);
            h.ty(ty);
            h.expr(initial);
        });
        self.list(symmetry_groups, |h, group| h.texts(group));
        self.list(properties, |h, property| {
            let CheckedModelProperty {
                name,
                kind,
                span: _,
            } = property;
            h.text(name);
            match kind {
                CheckedModelPropertyKind::Always(e) => h.tagged(0, &[e]),
                CheckedModelPropertyKind::Eventually(e) => h.tagged(1, &[e]),
                CheckedModelPropertyKind::AlwaysEventually(e) => h.tagged(2, &[e]),
                CheckedModelPropertyKind::LeadsTo { trigger, target } => {
                    h.tagged(3, &[trigger, target]);
                }
                CheckedModelPropertyKind::NoDeadlock => h.tagged(4, &[]),
            }
        });
        self.list(transitions, |h, transition| {
            let CheckedModelTransition {
                name,
                guard,
                body,
                span: _,
            } = transition;
            h.text(name);
            h.option(guard.as_ref(), Self::expr);
            h.stmts(body);
        });
        self.debug((fairness, max_states));
    }

    fn unit_test(&mut self, test: &CheckedTest) {
        let CheckedTest {
            name,
            skip,
            tags,
            body,
            span: _,
        } = test;
        self.text(name);
        self.flag(*skip);
        self.texts(tags);
        self.stmts(body);
    }

    fn property(&mut self, property: &CheckedProperty) {
        let CheckedProperty {
            name,
            params,
            trials,
            seed,
            body,
            span: _,
        } = property;
        self.text(name);
        self.list(params, |h, param| {
            let CheckedPropertyParam {
                name,
                ty,
                refinement,
                range,
                span: _,
            } = param;
            h.text(name);
            h.ty(ty);
            h.option(refinement.as_ref(), Self::refinement);
            h.debug(range);
        });
        self.debug((trials, seed));
        self.stmts(body);
    }

    fn ty(&mut self, ty: &Type) {
        match ty {
            Type::Text => self.byte(0),
            Type::TemplateLiteral(parts) => {
                self.byte(1);
                self.list(parts, |h, part| match part {
                    CheckedTemplateTypePart::Literal(text) => {
                        h.byte(0);
                        h.text(text);
                    }
                    CheckedTemplateTypePart::Type(ty) => {
                        h.byte(1);
                        h.ty(ty);
                    }
                });
            }
            Type::Whole => self.byte(2),
            Type::Decimal => self.byte(3),
            Type::Flag => self.byte(4),
            Type::Nothing => self.byte(5),
            Type::ClassRef => self.byte(6),
            Type::TypeParam(name) => {
                self.byte(7);
                self.text(name);
            }
            Type::Future(inner) => {
                self.byte(8);
                self.ty(inner);
            }
            Type::Stream(inner) => {
                self.byte(9);
                self.ty(inner);
            }
            Type::List(inner) => {
                self.byte(10);
                self.ty(inner);
            }
            Type::Map(key, value) => {
                self.byte(11);
                self.ty(key);
                self.ty(value);
            }
            Type::Optional(inner) => {
                self.byte(12);
                self.ty(inner);
            }
            Type::Result(ok, err) => {
                self.byte(13);
                self.ty(ok);
                self.ty(err);
            }
            Type::Record {
                module_id,
                name,
                type_args,
            } => self.named_ty(14, ItemKind::Record, *module_id, name, type_args),
            Type::Choice {
                module_id,
                name,
                type_args,
            } => self.named_ty(15, ItemKind::Choice, *module_id, name, type_args),
            Type::Class {
                module_id,
                name,
                type_args,
            } => self.named_ty(16, ItemKind::Class, *module_id, name, type_args),
            Type::External {
                module_id,
                name,
                type_args,
            } => self.named_ty(17, ItemKind::ExternalType, *module_id, name, type_args),
            Type::Host { target, go_type } => {
                self.byte(18);
                self.debug((target, go_type));
            }
            Type::Function { params, ret } => {
                self.byte(19);
                self.list(params, Self::ty);
                self.ty(ret);
            }
            Type::Unknown => self.byte(20),
        }
    }

    fn named_ty(&mut self, tag: u8, kind: ItemKind, module_id: usize, name: &str, args: &[Type]) {
        self.byte(tag);
        self.depend(kind, module_id, name);
        self.list(args, Self::ty);
    }

    fn bindings(&mut self, bindings: &[CheckedProvideBinding]) {
        self.list(bindings, |h, binding| {
            let CheckedProvideBinding {
                capability,
                module_id,
                handlers,
                span: _,
            } = binding;
            h.text(capability);
            h.option(module_id.as_ref(), |h, module_id| {
                h.depend(ItemKind::Capability, *module_id, capability);
            });
            h.list(handlers, |h, handler| {
                let CheckedCapabilityHandlerMethod {
                    name,
                    params,
                    return_type,
                    body,
                    span: _,
                } = handler;
                h.text(name);
                h.fields(params);
                h.ty(return_type);
                h.stmts(body);
            });
        });
    }

    fn stmts(&mut self, stmts: &[CheckedStmt]) {
        self.list(stmts, Self::stmt);
    }

    fn stmt(&mut self, stmt: &CheckedStmt) {
        let CheckedStmt { kind, span: _ } = stmt;
        match kind {
            CheckedStmtKind::Let {
                name,
                mutable,
                ty,
                value,
            } => {
                self.byte(0);
                self.text(name);
                self.flag(*mutable);
                self.ty(ty);
                self.expr(value);
            }
            CheckedStmtKind::LetMatch {
                name,
                mutable,
                ty,
                match_stmt,
            } => {
                self.byte(1);
                self.text(name);
                self.flag(*mutable);
                self.ty(ty);
                self.stmt(match_stmt);
            }
            CheckedStmtKind::LetOrReturn {
                name,
                mutable,
                ty,
                expr,
                fallback,
                is_option,
            } => {
                self.byte(2);
                self.text(name);
                self.flag(*mutable);
                self.ty(ty);
                self.expr(expr);
                self.expr(fallback);
                self.flag(*is_option);
            }
            CheckedStmtKind::TargetBlock(blocks) => {
                self.byte(3);
                self.by_target(blocks, |h, stmts| h.stmts(stmts));
            }
            CheckedStmtKind::Set { name, value } => {
                self.byte(4);
                self.text(name);
                self.expr(value);
            }
            CheckedStmtKind::Append {
                value,
                target,
                elem_ty,
            } => {
                self.byte(5);
                self.expr(value);
                self.text(target);
                self.ty(elem_ty);
            }
            CheckedStmtKind::Put {
                value,
                key,
                target,
                key_ty,
                val_ty,
                is_list,
            } => {
                self.byte(6);
                self.expr(value);
                self.expr(key);
                self.text(target);
                self.ty(key_ty);
                self.ty(val_ty);
                self.flag(*is_list);
            }
            CheckedStmtKind::Remove {
                key,
                target,
                key_ty,
            } => {
                self.byte(7);
                self.expr(key);
                self.text(target);
                self.ty(key_ty);
            }
            CheckedStmtKind::If {
                condition,
                then_stmts,
                else_stmts,
            } => {
                self.byte(8);
                self.expr(condition);
                self.stmts(then_stmts);
                self.option(else_stmts.as_ref(), |h, stmts| h.stmts(stmts));
            }
            CheckedStmtKind::ForEachList {
                var,
                elem_ty,
                list,
                invariants,
                body,
            } => {
                self.byte(9);
                self.text(var);
                self.ty(elem_ty);
                self.expr(list);
                self.contracts(invariants);
                self.stmts(body);
            }
            CheckedStmtKind::ForEachMap {
                key_var,
                val_var,
                key_ty,
                val_ty,
                map,
                body,
            } => {
                self.byte(10);
                self.text(key_var);
                self.text(val_var);
                self.ty(key_ty);
                self.ty(val_ty);
                self.expr(map);
                self.stmts(body);
            }
            CheckedStmtKind::ForRange {
                var,
                start,
                end,
                inclusive,
                invariants,
                body,
            } => {
                self.byte(11);
                self.text(var);
                self.expr(start);
                self.expr(end);
                self.flag(*inclusive);
                self.contracts(invariants);
                self.stmts(body);
            }
            CheckedStmtKind::ForEachAwait {
                var,
                item_ty,
                stream,
                body,
            } => {
                self.byte(12);
                self.text(var);
                self.ty(item_ty);
                self.expr(stream);
                self.stmts(body);
            }
            CheckedStmtKind::While {
                condition,
                invariants,
                decreases,
                body,
            } => {
                self.byte(13);
                self.expr(condition);
                self.contracts(invariants);
                self.option(decreases.as_ref(), Self::expr);
                self.stmts(body);
            }
            CheckedStmtKind::Match { subject, arms } => {
                self.byte(14);
                self.expr(subject);
                self.list(arms, |h, arm| {
                    let CheckedMatchArm {
                        pattern,
                        guard,
                        body,
                    } = arm;
                    h.pattern(pattern);
                    h.option(guard.as_ref(), Self::expr);
                    h.stmts(body);
                });
            }
            CheckedStmtKind::Return(value) => {
                self.byte(15);
                self.option(value.as_ref(), Self::expr);
            }
            CheckedStmtKind::Throw(e) => self.tagged(16, &[e]),
            CheckedStmtKind::Yield(e) => self.tagged(17, &[e]),
            CheckedStmtKind::YieldAll(e) => self.tagged(18, &[e]),
            CheckedStmtKind::Stop => self.byte(19),
            CheckedStmtKind::Skip => self.byte(20),
            CheckedStmtKind::Always(e) => self.tagged(21, &[e]),
            CheckedStmtKind::Prove(e) => self.tagged(22, &[e]),
            CheckedStmtKind::Provide {
                capabilities,
                bindings,
                body,
            } => {
                self.byte(23);
                self.texts(capabilities);
                self.bindings(bindings);
                self.stmts(body);
            }
            CheckedStmtKind::Together(items) => {
                self.byte(24);
                self.named_exprs(items);
            }
            CheckedStmtKind::Race {
                name,
                mutable,
                ty,
                branches,
            } => {
                self.byte(28);
                self.text(name);
                self.flag(*mutable);
                self.ty(ty);
                self.list(branches, |h, (lbl, e)| {
                    h.option(lbl.as_ref(), |h, s| h.text(s));
                    h.expr(e);
                });
            }
            CheckedStmtKind::Discard(e) => self.tagged(25, &[e]),
            CheckedStmtKind::Consume(e) => self.tagged(26, &[e]),
            CheckedStmtKind::Expr(e) => self.tagged(27, &[e]),
        }
    }

    fn pattern(&mut self, pattern: &CheckedPattern) {
        let field = |h: &mut Self, (name, ty, pattern): &(String, Type, CheckedPattern)| {
            h.text(name);
            h.ty(ty);
            h.pattern(pattern);
        };
        match pattern {
            CheckedPattern::Wildcard => self.byte(0),
            CheckedPattern::Bind { name, ty } => {
                self.byte(1);
                self.text(name);
                self.ty(ty);
            }
            CheckedPattern::IntLit(value) => {
                self.byte(2);
                self.number(*value as u64);
            }
            CheckedPattern::DecimalLit(value) => {
                self.byte(3);
                self.number(value.to_bits());
            }
            CheckedPattern::BoolLit(value) => {
                self.byte(4);
                self.flag(*value);
            }
            CheckedPattern::StringLit(value) => {
                self.byte(5);
                self.text(value);
            }
            CheckedPattern::Ok(inner) => {
                self.byte(6);
                self.pattern(inner);
            }
            CheckedPattern::Error(inner) => {
                self.byte(7);
                self.pattern(inner);
            }
            CheckedPattern::Some(inner) => {
                self.byte(8);
                self.pattern(inner);
            }
            CheckedPattern::None => self.byte(9),
            CheckedPattern::Variant {
                module_id,
                choice_name,
                variant_name,
                fields,
            } => {
                self.byte(10);
                self.depend(ItemKind::Choice, *module_id, choice_name);
                self.text(variant_name);
                self.list(fields, field);
            }
            CheckedPattern::Record {
                module_id,
                record_name,
                fields,
            } => {
                self.byte(11);
                self.depend(ItemKind::Record, *module_id, record_name);
                self.list(fields, field);
            }
            CheckedPattern::List {
                elem_ty,
                elements,
                rest,
            } => {
                self.byte(12);
                self.ty(elem_ty);
                self.list(elements, Self::pattern);
                self.option(rest.as_ref(), |h, name| h.text(name));
            }
            CheckedPattern::Or(patterns) => {
                self.byte(13);
                self.list(patterns, Self::pattern);
            }
        }
    }

    fn exprs(&mut self, exprs: &[CheckedExpr]) {
        self.list(exprs, Self::expr);
    }

    fn named_exprs(&mut self, exprs: &[(String, CheckedExpr)]) {
        self.list(exprs, |h, (name, value)| {
            h.text(name);
            h.expr(value);
        });
    }

    /// Hashes a node that consists of `tag` and a fixed number of expressions.
    fn tagged(&mut self, tag: u8, exprs: &[&CheckedExpr]) {
        self.byte(tag);
        for expr in exprs {
            self.expr(expr);
        }
    }

    fn expr(&mut self, expr: &CheckedExpr) {
        let CheckedExpr { kind, ty, span: _ } = expr;
        self.ty(ty);
        match kind {
            CheckedExprKind::IntLit(value) => {
                self.byte(0);
                self.number(*value as u64);
            }
            CheckedExprKind::DecimalLit(value) => {
                self.byte(1);
                self.number(value.to_bits());
            }
            CheckedExprKind::BoolLit(value) => {
                self.byte(2);
                self.flag(*value);
            }
            CheckedExprKind::StringLit(value) => {
                self.byte(3);
                self.text(value);
            }
            CheckedExprKind::InterpolatedString(parts) => {
                self.byte(4);
                self.list(parts, |h, part| match part {
                    CheckedStringPart::Literal(text) => {
                        h.byte(0);
                        h.text(text);
                    }
                    CheckedStringPart::Expr(e) => h.tagged(1, &[e]),
                });
            }
            CheckedExprKind::LocalVar(name) => {
                self.byte(5);
                self.text(name);
            }
            CheckedExprKind::SelfField(name) => {
                self.byte(6);
                self.text(name);
            }
            CheckedExprKind::ClassRef { module_id, name } => {
                self.byte(7);
                self.depend(ItemKind::Class, *module_id, name);
            }
            CheckedExprKind::ClassMethodCall {
                receiver,
                class_module_id,
                class_name,
                method_name,
                args,
            } => {
                self.tagged(8, &[receiver]);
                self.depend(ItemKind::Class, *class_module_id, class_name);
                self.text(method_name);
                self.exprs(args);
            }
            CheckedExprKind::Await(e) => self.tagged(9, &[e]),
            CheckedExprKind::FuncRef { module_id, name } => {
                self.byte(10);
                self.depend(ItemKind::Function, *module_id, name);
            }
            CheckedExprKind::ExternalFuncRef { module_id, name } => {
                self.byte(11);
                self.depend(ItemKind::ExternalCallable, *module_id, name);
            }
            CheckedExprKind::NoneLit => self.byte(12),
            CheckedExprKind::ListLit(items) => {
                self.byte(13);
                self.exprs(items);
            }
            CheckedExprKind::MapLit(entries) => {
                self.byte(14);
                self.list(entries, |h, (key, value)| {
                    h.expr(key);
                    h.expr(value);
                });
            }
            CheckedExprKind::ObjectLit(fields) => {
                self.byte(15);
                self.named_exprs(fields);
            }
            CheckedExprKind::TargetCast { expr, target_type } => {
                self.tagged(16, &[expr]);
                self.text(target_type);
            }
            CheckedExprKind::HostSymbol {
                target,
                package,
                local_name,
                original_name,
                is_namespace,
            } => {
                self.byte(17);
                self.debug((target, package, local_name, original_name, is_namespace));
            }
            CheckedExprKind::HostMember {
                target_expr,
                member,
                host_target,
            } => {
                self.tagged(18, &[target_expr]);
                self.text(member);
                self.text(host_target.as_str());
            }
            CheckedExprKind::HostCall {
                callee,
                args,
                host_target,
                go_int_casts,
                go_returns_error,
                go_wrap_int64,
            } => {
                self.tagged(19, &[callee]);
                self.exprs(args);
                self.text(host_target.as_str());
                self.debug((go_int_casts, go_returns_error, go_wrap_int64));
            }
            CheckedExprKind::HostNew {
                callee,
                args,
                host_target,
            } => {
                self.tagged(20, &[callee]);
                self.exprs(args);
                self.text(host_target.as_str());
            }
            CheckedExprKind::RecordLit {
                module_id,
                name,
                fields,
            } => {
                self.byte(21);
                self.depend(ItemKind::Record, *module_id, name);
                self.named_exprs(fields);
            }
            CheckedExprKind::RecordUpdate {
                module_id,
                name,
                base,
                updates,
            } => {
                self.tagged(22, &[base]);
                self.depend(ItemKind::Record, *module_id, name);
                self.named_exprs(updates);
            }
            CheckedExprKind::ChoiceUnit {
                module_id,
                choice_name,
                variant_name,
            } => {
                self.byte(23);
                self.depend(ItemKind::Choice, *module_id, choice_name);
                self.text(variant_name);
            }
            CheckedExprKind::ChoiceConstruct {
                module_id,
                choice_name,
                variant_name,
                args,
            } => {
                self.byte(24);
                self.depend(ItemKind::Choice, *module_id, choice_name);
                self.text(variant_name);
                self.named_exprs(args);
            }
            CheckedExprKind::FieldAccess { target, field } => {
                self.tagged(25, &[target]);
                self.text(field);
            }
            CheckedExprKind::Call { callee, args } => {
                self.byte(26);
                match callee {
                    CallTarget::ModuleFunc { module_id, name } => {
                        self.byte(0);
                        self.depend(ItemKind::Function, *module_id, name);
                    }
                    CallTarget::External { module_id, name } => {
                        self.byte(1);
                        self.depend(ItemKind::ExternalCallable, *module_id, name);
                    }
                    CallTarget::Builtin(builtin) => {
                        self.byte(2);
                        self.debug(builtin);
                    }
                    CallTarget::Indirect(e) => self.tagged(3, &[e]),
                    CallTarget::CExtern {
                        library,
                        symbol,
                        c_param_types,
                        c_return_type,
                        ..
                    } => {
                        self.byte(4);
                        self.text(library);
                        self.text(symbol);
                        self.debug(c_param_types);
                        self.debug(c_return_type);
                    }
                }
                self.exprs(args);
            }
            CheckedExprKind::CapabilityCall {
                capability,
                module_id,
                method,
                args,
            } => {
                self.byte(27);
                self.depend(ItemKind::Capability, *module_id, capability);
                self.text(method);
                self.exprs(args);
            }
            CheckedExprKind::Combinator {
                receiver,
                kind,
                arg,
            } => {
                self.tagged(28, &[receiver, arg]);
                self.debug(kind);
            }
            CheckedExprKind::Lambda {
                params,
                ret_ty,
                captures,
                body,
            } => {
                self.byte(29);
                self.fields(params);
                self.ty(ret_ty);
                self.fields(captures);
                match body {
                    CheckedLambdaBody::Expr(e) => self.tagged(0, &[e]),
                    CheckedLambdaBody::Block(stmts) => {
                        self.byte(1);
                        self.stmts(stmts);
                    }
                }
            }
            CheckedExprKind::Unary { op, expr } => {
                self.tagged(30, &[expr]);
                self.debug(op);
            }
            CheckedExprKind::Binary { op, left, right } => {
                self.tagged(31, &[left, right]);
                self.debug(op);
            }
            CheckedExprKind::Between {
                value,
                low,
                high,
                negated,
            } => {
                self.tagged(32, &[value, low, high]);
                self.flag(*negated);
            }
            CheckedExprKind::StateCheck { expr, check } => {
                self.tagged(33, &[expr]);
                self.debug(check);
            }
            CheckedExprKind::OrFail {
                expr,
                ok_ty,
                err_ty,
                enclosing_ok_ty,
                in_generator,
            } => {
                self.tagged(34, &[expr]);
                self.ty(ok_ty);
                self.ty(err_ty);
                self.ty(enclosing_ok_ty);
                self.flag(*in_generator);
            }
            CheckedExprKind::OrDefault {
                expr,
                fallback,
                is_result,
            } => {
                self.tagged(35, &[expr, fallback]);
                self.flag(*is_result);
            }
            CheckedExprKind::LengthOf(e) => self.tagged(36, &[e]),
            CheckedExprKind::Retry { call, policy } => {
                let RetryPolicy {
                    retries,
                    wait_ms,
                    timeout,
                } = policy;
                self.tagged(37, &[call]);
                self.debug((retries, wait_ms));
                self.option(timeout.as_ref(), |h, (ms, error)| {
                    h.number(u64::from(*ms));
                    h.expr(error);
                });
            }
            CheckedExprKind::Batch {
                item,
                list,
                limit,
                call,
            } => {
                self.tagged(38, &[list, call]);
                self.text(item);
                self.number(u64::from(*limit));
            }
            CheckedExprKind::Rows {
                list,
                filters,
                order,
                take,
            } => {
                self.tagged(39, &[list]);
                self.exprs(filters);
                self.debug(order);
                self.option(take.as_ref(), |h, count| h.expr(count));
            }
            CheckedExprKind::Distinct(e) => self.tagged(40, &[e]),
            CheckedExprKind::OptionalField {
                target,
                field,
                flatten,
            } => {
                self.tagged(41, &[target]);
                self.text(field);
                self.flag(*flatten);
            }
            CheckedExprKind::Clamp { value, low, high } => self.tagged(42, &[value, low, high]),
            CheckedExprKind::Round(e) => self.tagged(43, &[e]),
            CheckedExprKind::Percent {
                value,
                rate,
                subtract,
            } => {
                self.tagged(44, &[value, rate]);
                self.flag(*subtract);
            }
            CheckedExprKind::LastOf(e) => self.tagged(45, &[e]),
            CheckedExprKind::FilterList {
                item_var,
                item_ty,
                list,
                predicate,
            } => {
                self.tagged(46, &[list, predicate]);
                self.text(item_var);
                self.ty(item_ty);
            }
            CheckedExprKind::MapList {
                item_var,
                item_ty,
                list,
                transform,
                out_ty,
            } => {
                self.tagged(47, &[list, transform]);
                self.text(item_var);
                self.ty(item_ty);
                self.ty(out_ty);
            }
            CheckedExprKind::SumOf {
                list,
                is_float,
                associative,
            } => {
                self.tagged(48, &[list]);
                self.flag(*is_float);
                self.flag(*associative);
            }
            CheckedExprKind::JoinText { list, sep } => self.tagged(49, &[list, sep]),
            CheckedExprKind::ItemAt { index, list } => self.tagged(50, &[index, list]),
            CheckedExprKind::ValueAt { key, map } => self.tagged(51, &[key, map]),
            CheckedExprKind::IfExpr {
                condition,
                then_expr,
                else_expr,
            } => self.tagged(52, &[condition, then_expr, else_expr]),
            CheckedExprKind::IfNarrow {
                subject,
                binding,
                is_result,
                guard,
                then_expr,
                else_expr,
            } => {
                self.tagged(53, &[subject, then_expr, else_expr]);
                self.text(binding);
                self.flag(*is_result);
                self.option(guard.as_ref(), |h, guard| h.expr(guard));
            }
            CheckedExprKind::Handle {
                capabilities,
                bindings,
                body,
            } => {
                self.byte(54);
                self.texts(capabilities);
                self.bindings(bindings);
                self.stmts(body);
            }
            CheckedExprKind::Resume(e) => self.tagged(55, &[e]),
        }
    }
}

// ============================================================================
// Persistent BLAKE3-Verified Store (`store.v1`)
// ============================================================================

const STORE_HEADER: &str = "CLARITY-STORE-V1";
/// Store directory next to the verified project when no `--store` is given.
pub const DEFAULT_STORE_DIR: &str = ".clarity-store";

#[derive(Debug, Clone)]
pub struct ClarityStore {
    dir: PathBuf,
    contracts: BTreeMap<String, CachedContractVerdict>,
    models: BTreeMap<String, CachedModelVerdict>,
    properties: BTreeMap<String, CachedPropertyVerdict>,
    tests: BTreeMap<String, CachedTestVerdict>,
    benches: BTreeMap<String, BenchBaseline>,
    pub integrity_reset: bool,
    /// Salt of every verdict key, so another compiler or prover build never reuses a verdict.
    engine: String,
}

/// Raise this when the meaning of a stored verdict or an item hash changes.
const VERDICT_SCHEMA: &str = "clarity-verdict-v2/dvc4";

/// Identifies the compiler and built-in prover that produce verdicts. The package version alone
/// stays the same across development builds, so this also covers the running executable.
pub fn engine_fingerprint() -> &'static str {
    static FINGERPRINT: OnceLock<String> = OnceLock::new();
    FINGERPRINT.get_or_init(|| {
        let mut digest = KeyDigest::new(VERDICT_SCHEMA);
        digest.bytes(env!("CARGO_PKG_VERSION").as_bytes());
        if let Ok(executable) = std::env::current_exe() {
            digest.file_identity(&executable);
        }
        digest.finish()
    })
}

/// Identifies the external solvers that `mode` may start: which files `PATH` offers, and whether
/// one of them changed. Empty for the built-in prover.
pub fn solver_fingerprint(mode: SolverMode) -> String {
    let programs: &[&str] = match mode {
        SolverMode::Builtin => return String::new(),
        SolverMode::Auto => &["z3", "cvc5"],
        SolverMode::Z3 => &["z3"],
        SolverMode::Cvc5 => &["cvc5"],
    };
    let mut digest = KeyDigest::new("solver");
    let path = std::env::var_os("PATH").unwrap_or_default();
    for directory in std::env::split_paths(&path) {
        for program in programs {
            let file_name = format!("{program}{}", std::env::consts::EXE_SUFFIX);
            digest.file_identity(&directory.join(file_name));
        }
    }
    digest.finish()
}

/// BLAKE3 over length-prefixed fields, so two different field lists never hash the same bytes.
struct KeyDigest(Blake3Hasher);

impl KeyDigest {
    fn new(purpose: &str) -> Self {
        let mut digest = Self(Blake3Hasher::new());
        digest.bytes(purpose.as_bytes());
        digest
    }

    fn bytes(&mut self, value: &[u8]) {
        self.0.update(&(value.len() as u64).to_le_bytes());
        self.0.update(value);
    }

    fn path(&mut self, path: &Path) {
        self.bytes(path.as_os_str().as_encoded_bytes());
    }

    /// Adds path, size, modification time, and permissions. Adds nothing for a missing file.
    fn file_identity(&mut self, path: &Path) {
        if let Ok(metadata) = fs::metadata(path) {
            self.path(path);
            let identity = (metadata.len(), metadata.modified().ok(), metadata.permissions());
            self.bytes(format!("{identity:?}").as_bytes());
        }
    }

    fn finish(&self) -> String {
        hex(&self.0.finalize())
    }
}

/// Creates a store directory. The default one lands inside a user's project, so it ignores itself.
fn create_store_dir(dir: &Path) -> Result<(), String> {
    fs::create_dir_all(dir)
        .map_err(|e| format!("Failed to create store directory '{}': {e}", dir.display()))?;
    let ignore_file = dir.join(".gitignore");
    if dir.file_name().is_some_and(|name| name == DEFAULT_STORE_DIR) && !ignore_file.exists() {
        fs::write(&ignore_file, "*\n")
            .map_err(|e| format!("Failed to write '{}': {e}", ignore_file.display()))?;
    }
    Ok(())
}

/// Replaces `path` in one step, so a concurrent reader sees the old or the new content.
fn write_atomically(path: &Path, content: &str) -> Result<(), String> {
    let temporary = path.with_extension(format!("tmp.{}", std::process::id()));
    fs::write(&temporary, content)
        .map_err(|e| format!("Failed to write store temp file '{}': {e}", temporary.display()))?;
    fs::rename(&temporary, path)
        .map_err(|e| format!("Failed to commit store file '{}': {e}", path.display()))
}

pub(crate) fn escape_field(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '\t' => out.push_str("\\t"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            _ => out.push(c),
        }
    }
    out
}

pub(crate) fn unescape_field(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('t') => out.push('\t'),
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('\\') => out.push('\\'),
                Some(other) => {
                    out.push('\\');
                    out.push(other);
                }
                None => out.push('\\'),
            }
        } else {
            out.push(c);
        }
    }
    out
}

impl ClarityStore {
    pub fn open(dir: &Path) -> Result<Self, String> {
        Self::open_for_engine(dir, engine_fingerprint())
    }

    fn open_for_engine(dir: &Path, engine: &str) -> Result<Self, String> {
        create_store_dir(dir)?;
        let mut store = Self {
            dir: dir.to_path_buf(),
            contracts: BTreeMap::new(),
            models: BTreeMap::new(),
            properties: BTreeMap::new(),
            tests: BTreeMap::new(),
            benches: BTreeMap::new(),
            integrity_reset: false,
            engine: engine.to_string(),
        };
        let path = store.store_file_path();
        if !path.exists() {
            return Ok(store);
        }
        let Ok(raw) = fs::read_to_string(&path) else {
            store.integrity_reset = true;
            return Ok(store);
        };
        if !store.parse_store_contents(&raw) {
            store.contracts.clear();
            store.models.clear();
            store.properties.clear();
            store.tests.clear();
            store.benches.clear();
            store.integrity_reset = true;
        }
        Ok(store)
    }

    fn cache_key(&self, item_name: &str, transitive_hash: &str, options_key: &str) -> String {
        let mut digest = KeyDigest::new(&self.engine);
        for part in [item_name, transitive_hash, options_key] {
            digest.bytes(part.as_bytes());
        }
        digest.finish()
    }

    fn store_file_path(&self) -> PathBuf {
        self.dir.join("store.v1")
    }

    fn parse_store_contents(&mut self, raw: &str) -> bool {
        let mut lines = raw.lines();
        let Some(header) = lines.next() else {
            return false;
        };
        let Some(expected_hash) = header.strip_prefix(&format!("{STORE_HEADER}\t")) else {
            return false;
        };
        let body = raw
            .split_once('\n')
            .map(|(_, rest)| rest)
            .unwrap_or("");
        if blake3_hex(body.as_bytes()) != expected_hash {
            return false;
        }

        for line in body.lines() {
            if line.is_empty() {
                continue;
            }
            let cols: Vec<&str> = line.split('\t').collect();
            match cols.as_slice() {
                ["C", key, proved, disproved, unknown, summary] => {
                    let (Ok(p), Ok(d), Ok(u)) = (
                        proved.parse::<usize>(),
                        disproved.parse::<usize>(),
                        unknown.parse::<usize>(),
                    ) else {
                        return false;
                    };
                    let decoded = unescape_field(summary);
                    let summary_lines = if decoded.is_empty() {
                        Vec::new()
                    } else {
                        decoded.lines().map(ToString::to_string).collect()
                    };
                    self.contracts.insert(
                        (*key).to_string(),
                        CachedContractVerdict {
                            proved: p,
                            disproved: d,
                            unknown: u,
                            summary_lines,
                        },
                    );
                }
                ["M", key, status, states, transitions, max_depth, scc_count, detail] => {
                    let (Ok(st), Ok(tr), Ok(md), Ok(sc)) = (
                        states.parse::<usize>(),
                        transitions.parse::<usize>(),
                        max_depth.parse::<usize>(),
                        scc_count.parse::<usize>(),
                    ) else {
                        return false;
                    };
                    self.models.insert(
                        (*key).to_string(),
                        CachedModelVerdict {
                            status: (*status).to_string(),
                            states: st,
                            transitions: tr,
                            max_depth: md,
                            scc_count: sc,
                            detail: unescape_field(detail),
                        },
                    );
                }
                ["P", key, passed, trials, seed, replay, detail] => {
                    let (Ok(tr), Ok(sd)) = (trials.parse::<usize>(), seed.parse::<u64>()) else {
                        return false;
                    };
                    self.properties.insert(
                        (*key).to_string(),
                        CachedPropertyVerdict {
                            passed: *passed == "1",
                            trials: tr,
                            seed: sd,
                            replay_token: unescape_field(replay),
                            detail: unescape_field(detail),
                        },
                    );
                }
                ["T", key, passed, skipped, detail] => {
                    self.tests.insert(
                        (*key).to_string(),
                        CachedTestVerdict {
                            passed: *passed == "1",
                            skipped: *skipped == "1",
                            detail: unescape_field(detail),
                        },
                    );
                }
                ["B", tag, metric, ms] => {
                    let Ok(val) = ms.parse::<f64>() else {
                        return false;
                    };
                    let entry = self
                        .benches
                        .entry((*tag).to_string())
                        .or_insert_with(|| BenchBaseline {
                            tag: (*tag).to_string(),
                            metrics_ms: BTreeMap::new(),
                        });
                    entry.metrics_ms.insert(unescape_field(metric), val);
                }
                _ => return false,
            }
        }
        true
    }

    pub fn save(&self) -> Result<(), String> {
        create_store_dir(&self.dir)?;
        let mut body = String::new();
        for (k, v) in &self.contracts {
            let joined = v.summary_lines.join("\n");
            let _ = writeln!(
                body,
                "C\t{}\t{}\t{}\t{}\t{}",
                k,
                v.proved,
                v.disproved,
                v.unknown,
                escape_field(&joined)
            );
        }
        for (k, v) in &self.models {
            let _ = writeln!(
                body,
                "M\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                k,
                v.status,
                v.states,
                v.transitions,
                v.max_depth,
                v.scc_count,
                escape_field(&v.detail)
            );
        }
        for (k, v) in &self.properties {
            let _ = writeln!(
                body,
                "P\t{}\t{}\t{}\t{}\t{}\t{}",
                k,
                u8::from(v.passed),
                v.trials,
                v.seed,
                escape_field(&v.replay_token),
                escape_field(&v.detail)
            );
        }
        for (k, v) in &self.tests {
            let _ = writeln!(
                body,
                "T\t{}\t{}\t{}\t{}",
                k,
                u8::from(v.passed),
                u8::from(v.skipped),
                escape_field(&v.detail)
            );
        }
        for (tag, base) in &self.benches {
            for (metric, ms) in &base.metrics_ms {
                let _ = writeln!(body, "B\t{}\t{}\t{:.6}", tag, escape_field(metric), ms);
            }
        }
        let digest = blake3_hex(body.as_bytes());
        let full = format!("{STORE_HEADER}\t{digest}\n{body}");

        write_atomically(&self.store_file_path(), &full)
    }

    pub fn get_contract(
        &self,
        item_name: &str,
        transitive_hash: &str,
        options_key: &str,
    ) -> Option<&CachedContractVerdict> {
        self.contracts
            .get(&self.cache_key(item_name, transitive_hash, options_key))
    }

    pub fn put_contract(
        &mut self,
        item_name: &str,
        transitive_hash: &str,
        options_key: &str,
        verdict: CachedContractVerdict,
    ) {
        let key = self.cache_key(item_name, transitive_hash, options_key);
        self.contracts.insert(key, verdict);
    }

    pub fn get_model(
        &self,
        item_name: &str,
        transitive_hash: &str,
        options_key: &str,
    ) -> Option<&CachedModelVerdict> {
        self.models
            .get(&self.cache_key(item_name, transitive_hash, options_key))
    }

    pub fn put_model(
        &mut self,
        item_name: &str,
        transitive_hash: &str,
        options_key: &str,
        verdict: CachedModelVerdict,
    ) {
        let key = self.cache_key(item_name, transitive_hash, options_key);
        self.models.insert(key, verdict);
    }

    pub fn get_property(
        &self,
        item_name: &str,
        transitive_hash: &str,
        options_key: &str,
    ) -> Option<&CachedPropertyVerdict> {
        self.properties
            .get(&self.cache_key(item_name, transitive_hash, options_key))
    }

    pub fn put_property(
        &mut self,
        item_name: &str,
        transitive_hash: &str,
        options_key: &str,
        verdict: CachedPropertyVerdict,
    ) {
        let key = self.cache_key(item_name, transitive_hash, options_key);
        self.properties.insert(key, verdict);
    }

    pub fn get_test(
        &self,
        item_name: &str,
        transitive_hash: &str,
        options_key: &str,
    ) -> Option<&CachedTestVerdict> {
        self.tests
            .get(&self.cache_key(item_name, transitive_hash, options_key))
    }

    pub fn put_test(
        &mut self,
        item_name: &str,
        transitive_hash: &str,
        options_key: &str,
        verdict: CachedTestVerdict,
    ) {
        let key = self.cache_key(item_name, transitive_hash, options_key);
        self.tests.insert(key, verdict);
    }

    pub fn save_bench_baseline(&mut self, tag: &str, metrics_ms: BTreeMap<String, f64>) {
        self.benches.insert(
            tag.to_string(),
            BenchBaseline {
                tag: tag.to_string(),
                metrics_ms,
            },
        );
    }

    pub fn load_bench_baseline(&self, tag: &str) -> Option<&BenchBaseline> {
        self.benches.get(tag)
    }

    pub fn entry_count(&self) -> usize {
        self.contracts.len() + self.models.len() + self.properties.len() + self.tests.len()
    }
}

// ============================================================================
// Whole-Run Verification Cache
// ============================================================================

const RUN_HEADER: &str = "CLARITY-RUN-V1";
/// Files next to a module whose appearance can change how the project resolves.
const PROJECT_FILES: [&str; 4] = ["clarity.toml", "package.json", "go.mod", "Cargo.toml"];
const SOURCE_EXTENSIONS: [&str; 10] = [
    "clarity", "ts", "tsx", "mts", "cts", "js", "mjs", "cjs", "go", "rs",
];

/// Every path that decides what a `clarity verify` run reads.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RunInputs {
    /// Files, including absent ones that the project loader looked for.
    paths: BTreeSet<PathBuf>,
    /// Directories whose source and project file names count, so a new sibling is noticed.
    listings: BTreeSet<PathBuf>,
}

impl RunInputs {
    /// What the loader reads before it opens the first module.
    pub fn of_config(input: &Path) -> Self {
        let root = if input.is_dir() {
            Some(input.to_path_buf())
        } else if input.file_name().is_some_and(|name| name == "clarity.toml") {
            input.parent().map(Path::to_path_buf)
        } else {
            None
        };
        let mut paths = BTreeSet::from([input.to_path_buf()]);
        if let Some(root) = root {
            paths.extend(PROJECT_FILES.map(|name| root.join(name)));
        }
        Self {
            paths,
            listings: BTreeSet::new(),
        }
    }

    /// Returns `None` when the project uses host packages or native sources. Resolving those reads
    /// package caches, environment variables, and toolchains that no path list describes.
    pub fn of_project(input: &Path, loaded: &LoadedProject) -> Option<Self> {
        if !loaded.local_native_files.is_empty() {
            return None;
        }
        let mut inputs = Self::of_config(input);
        inputs.paths.insert(loaded.root_dir.join(&loaded.config.entry));
        inputs.listings.insert(existing_dir(&loaded.root_dir));
        for module in &loaded.modules {
            if module.is_transpiled_source || !module.module.externals.is_empty() {
                return None;
            }
            let parent = module.path.parent()?;
            inputs.paths.insert(module.path.clone());
            inputs.listings.insert(parent.to_path_buf());
            for import in &module.module.imports {
                let mut candidate = parent.join(&import.path);
                if candidate.extension().is_none() {
                    candidate.set_extension("clarity");
                }
                let target = *module.resolved_imports.get(&import.path)?;
                if fs::canonicalize(&candidate).ok()? != loaded.modules[target].path {
                    return None;
                }
                inputs.paths.insert(candidate);
            }
        }
        Some(inputs)
    }

    /// Hashes the current state of every input. `None` means that an input exists but is unreadable.
    pub fn digest(&self) -> Option<String> {
        self.digest_with(&BTreeMap::new())
    }

    /// Like `digest`, but takes the content of already loaded modules from memory. The digest then
    /// describes the text that was verified, also when a file changed on disk in the meantime.
    pub fn digest_as_loaded(&self, loaded: &LoadedProject) -> Option<String> {
        let sources: BTreeMap<&Path, &str> = loaded
            .modules
            .iter()
            .filter_map(|module| {
                let file = loaded.sources.get(module.file)?;
                Some((module.path.as_path(), file.source.as_str()))
            })
            .collect();
        self.digest_with(&sources)
    }

    fn digest_with(&self, loaded: &BTreeMap<&Path, &str>) -> Option<String> {
        let mut digest = KeyDigest::new("inputs");
        for path in &self.paths {
            digest.path(path);
            let Ok(canonical) = fs::canonicalize(path) else {
                digest.bytes(b"absent");
                continue;
            };
            digest.path(&canonical);
            if let Some(source) = loaded.get(canonical.as_path()) {
                digest.bytes(b"file");
                digest.bytes(source.as_bytes());
            } else if canonical.is_dir() {
                digest.bytes(b"directory");
            } else {
                digest.bytes(b"file");
                digest.bytes(&fs::read(&canonical).ok()?);
            }
        }
        for directory in &self.listings {
            digest.path(directory);
            let mut names: Vec<std::ffi::OsString> = fs::read_dir(directory)
                .ok()?
                .filter_map(|entry| Some(entry.ok()?.file_name()))
                .filter(|name| affects_resolution(Path::new(name)))
                .collect();
            names.sort();
            digest.bytes(&(names.len() as u64).to_le_bytes());
            for name in names {
                digest.bytes(name.as_encoded_bytes());
            }
        }
        Some(digest.finish())
    }
}

fn existing_dir(path: &Path) -> PathBuf {
    if path.as_os_str().is_empty() {
        PathBuf::from(".")
    } else {
        path.to_path_buf()
    }
}

fn affects_resolution(name: &Path) -> bool {
    PROJECT_FILES.iter().any(|file| name == Path::new(file))
        || name
            .extension()
            .and_then(|extension| extension.to_str())
            .is_some_and(|extension| SOURCE_EXTENSIONS.contains(&extension))
}

/// Remembers the output of one successful `clarity verify` invocation.
///
/// The arguments and working directory select the file, so an invocation keeps one entry however
/// often its sources change. The entry holds the paths that the run read. A lookup hashes them
/// again and returns the output only when nothing differs, before any source is parsed.
pub struct RunCache {
    file: PathBuf,
    key: String,
}

impl RunCache {
    pub fn new(store_dir: &Path, args: &[String], solver: SolverMode) -> Option<Self> {
        let engine = format!("{}{}", engine_fingerprint(), solver_fingerprint(solver));
        Self::for_engine(store_dir, args, &engine)
    }

    fn for_engine(store_dir: &Path, args: &[String], engine: &str) -> Option<Self> {
        let mut invocation = KeyDigest::new("verify");
        invocation.path(&std::env::current_dir().ok()?);
        for arg in args {
            invocation.bytes(arg.as_bytes());
        }
        let invocation = invocation.finish();
        let mut key = KeyDigest::new(engine);
        key.bytes(invocation.as_bytes());
        Some(Self {
            file: store_dir.join("runs").join(format!("{}.v1", &invocation[..32])),
            key: key.finish(),
        })
    }

    /// Returns the standard output of the remembered run when it would repeat exactly.
    pub fn lookup(&self) -> Option<String> {
        let raw = fs::read_to_string(&self.file).ok()?;
        let (header, body) = raw.split_once('\n')?;
        let checksum = header.strip_prefix(RUN_HEADER)?.strip_prefix('\t')?;
        if blake3_hex(body.as_bytes()) != checksum {
            return None;
        }
        let (description, output) = body.split_once("\n\n")?;
        let mut lines = description.lines();
        if lines.next()? != self.key {
            return None;
        }
        let expected = lines.next()?;
        let mut inputs = RunInputs::default();
        for line in lines {
            match line.split_once('\t')? {
                ("P", path) => inputs.paths.insert(unescape_field(path).into()),
                ("D", path) => inputs.listings.insert(unescape_field(path).into()),
                _ => return None,
            };
        }
        (inputs.digest()? == expected).then(|| output.to_string())
    }

    /// Stores the output of a successful run. `input_digest` describes what the run verified.
    pub fn save(&self, inputs: &RunInputs, input_digest: &str, output: &str) -> Result<(), String> {
        let mut body = format!("{}\n{input_digest}\n", self.key);
        for (tag, paths) in [("P", &inputs.paths), ("D", &inputs.listings)] {
            for path in paths {
                let path = path
                    .to_str()
                    .ok_or_else(|| format!("Path '{}' is not UTF-8", path.display()))?;
                let _ = writeln!(body, "{tag}\t{}", escape_field(path));
            }
        }
        body.push('\n');
        body.push_str(output);
        if let Some(runs) = self.file.parent()
            && let Some(store_dir) = runs.parent()
        {
            create_store_dir(store_dir)?;
            fs::create_dir_all(runs)
                .map_err(|e| format!("Failed to create '{}': {e}", runs.display()))?;
        }
        let checksum = blake3_hex(body.as_bytes());
        write_atomically(&self.file, &format!("{RUN_HEADER}\t{checksum}\n{body}"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::Target;

    #[test]
    fn transitive_hashing_invalidates_only_affected_items_and_ignores_comments() {
        let base_src = r#"
pure function helperA(x: Integer) returns Integer {
    return x + 1
}

pure function callerOfA(x: Integer) returns Integer {
    return helperA(x) * 2
}

pure function unrelatedFn(x: Integer) returns Integer {
    return x * 3
}

model Toggle {
    state { on: Boolean = false }
    always "ok": on or not on
    transition flip { set on to not on }
}

property "propA" trials 10 seed 1 for (x: Integer in 0..=10) {
    prove callerOfA(x) == (x + 1) * 2
}

property "propUnrelated" trials 10 seed 1 for (x: Integer in 0..=10) {
    prove unrelatedFn(x) == x * 3
}
"#;
        let whitespace_src = format!("// Extra top comment\n\n{}\n// trailing comment\n", base_src);
        let edited_leaf_src = base_src.replace("return x + 1", "return x + 2");

        let (_, p_base) = crate::compile_source("s.clarity", base_src, &[Target::Rust]).unwrap();
        let (_, p_ws) =
            crate::compile_source("s.clarity", &whitespace_src, &[Target::Rust]).unwrap();
        let (_, p_edit) =
            crate::compile_source("s.clarity", &edited_leaf_src, &[Target::Rust]).unwrap();

        let h_base = compute_transitive_hashes(&p_base);
        let h_ws = compute_transitive_hashes(&p_ws);
        let h_edit = compute_transitive_hashes(&p_edit);

        // Whitespace/comment edits keep 100% identical hashes.
        assert_eq!(h_base.functions, h_ws.functions);
        assert_eq!(h_base.models, h_ws.models);
        assert_eq!(h_base.properties, h_ws.properties);

        let m = &p_base.modules[0].name;
        // Editing helperA invalidates helperA, callerOfA, and propA...
        assert_ne!(
            h_base.functions[&qualified_fn_key(m, "helperA")],
            h_edit.functions[&qualified_fn_key(m, "helperA")]
        );
        assert_ne!(
            h_base.functions[&qualified_fn_key(m, "callerOfA")],
            h_edit.functions[&qualified_fn_key(m, "callerOfA")]
        );
        assert_ne!(
            h_base.properties[&format!("{m}::propA")],
            h_edit.properties[&format!("{m}::propA")]
        );
        // ...while unrelatedFn, Toggle model, and propUnrelated remain 100% cache hits!
        assert_eq!(
            h_base.functions[&qualified_fn_key(m, "unrelatedFn")],
            h_edit.functions[&qualified_fn_key(m, "unrelatedFn")]
        );
        assert_eq!(
            h_base.models[&format!("{m}::Toggle")],
            h_edit.models[&format!("{m}::Toggle")]
        );
        assert_eq!(
            h_base.properties[&format!("{m}::propUnrelated")],
            h_edit.properties[&format!("{m}::propUnrelated")]
        );
    }

    #[test]
    fn store_persists_and_detects_tampering_via_blake3() {
        let dir = std::env::temp_dir().join(format!(
            "clarity-store-test-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);

        let mut store = ClarityStore::open(&dir).unwrap();
        store.put_contract(
            "main::f",
            "abc123",
            "dvc4",
            CachedContractVerdict {
                proved: 3,
                disproved: 0,
                unknown: 0,
                summary_lines: vec!["[PROVED] f".to_string()],
            },
        );
        store.put_model(
            "main::Airlock",
            "def456",
            "model",
            CachedModelVerdict {
                status: "proved".to_string(),
                states: 4,
                transitions: 6,
                max_depth: 2,
                scc_count: 1,
                detail: String::new(),
            },
        );
        let mut bench_map = BTreeMap::new();
        bench_map.insert("spin".to_string(), 12.5);
        store.save_bench_baseline("v1", bench_map);
        store.save().unwrap();

        let reloaded = ClarityStore::open(&dir).unwrap();
        assert!(!reloaded.integrity_reset);
        assert_eq!(
            reloaded.get_contract("main::f", "abc123", "dvc4").unwrap().proved,
            3
        );
        assert_eq!(
            reloaded.get_model("main::Airlock", "def456", "model").unwrap().states,
            4
        );
        assert_eq!(
            reloaded.load_bench_baseline("v1").unwrap().metrics_ms["spin"],
            12.5
        );

        // Tamper with a byte on disk -> BLAKE3 checksum detects it and safely resets!
        let path = dir.join("store.v1");
        let corrupted = fs::read_to_string(&path).unwrap().replace("proved", "hacked");
        fs::write(&path, corrupted).unwrap();
        let after_tamper = ClarityStore::open(&dir).unwrap();
        assert!(after_tamper.integrity_reset);
        assert_eq!(after_tamper.entry_count(), 0);

        let _ = fs::remove_dir_all(&dir);
    }

    fn hashes_of(source: &str) -> ItemHashes {
        let (_, program) = crate::compile_source("m.clarity", source, &[Target::Rust])
            .unwrap_or_else(|(_, diags)| panic!("{diags:?}\n{source}"));
        compute_transitive_hashes(&program)
    }

    /// Stores verdicts for `before`, then checks that `after` cannot reuse the one for `subject`.
    fn assert_edit_invalidates(what: &str, before: &str, from: &str, to: &str) {
        assert_eq!(before.matches(from).count(), 1, "{what}: '{from}' must occur once");
        let bystander = "\npure function bystander(x: Integer) returns Integer { return x * 3 }\n";
        let before = format!("{before}{bystander}");
        let after = before.replace(from, to);
        let (old, new) = (hashes_of(&before), hashes_of(&after));

        let dir = scratch_dir(what);
        let mut store = ClarityStore::open_for_engine(&dir, "engine").unwrap();
        for (name, hash) in &old.functions {
            store.put_contract(name, hash, "dvc4", proved_once());
        }
        let reuses = |name: &str| {
            let suffix = format!("::{name}");
            let (key, hash) = new.functions.iter().find(|(key, _)| key.ends_with(&suffix)).unwrap();
            assert!(old.functions.contains_key(key));
            store.get_contract(key, hash, "dvc4").is_some()
        };
        assert!(reuses("bystander"), "{what}: an unrelated function lost its verdict");
        assert!(!reuses("subject"), "{what}: a stale verdict was reused");
        fs::remove_dir_all(&dir).unwrap();
    }

    fn proved_once() -> CachedContractVerdict {
        CachedContractVerdict {
            proved: 1,
            disproved: 0,
            unknown: 0,
            summary_lines: Vec::new(),
        }
    }

    #[test]
    fn every_edited_statement_and_expression_invalidates_its_function() {
        let types = "record Row { a: Integer, b: Integer }\n\
                     choice Shape { empty, box(size: Integer), line(size: Integer) }\n";
        let cases = [
            ("item index", "xs: List of Integer", "Integer?", "return xs[1]", "xs[1]", "xs[2]"),
            ("item list", "xs: List of Integer, ys: List of Integer", "Integer?", "return xs[1]", "xs[1]", "ys[1]"),
            ("default value", "xs: List of Integer", "Integer", "return xs[0] or default 7", "default 7", "default 8"),
            ("query filter", "rows: List of Row", "List of Row", "return from rows where a is above 1", "above 1", "above 2"),
            ("query order field", "rows: List of Row", "List of Row", "return from rows order by a", "by a", "by b"),
            ("query direction", "rows: List of Row", "List of Row", "return from rows order by a ascending", "ascending", "descending"),
            ("query limit", "rows: List of Row", "List of Row", "return from rows take 1", "take 1", "take 2"),
            ("choice variant", "n: Integer", "Shape", "return box(n)", "box(n)", "line(n)"),
            ("choice argument", "n: Integer", "Shape", "return box(n)", "box(n)", "box(n + 1)"),
            ("map key", "n: Integer", "Map of Text to Integer", "mutable m: Map of Text to Integer = {}\nset m at \"k\" to n\nreturn m", "\"k\"", "\"j\""),
            ("map value", "n: Integer", "Map of Text to Integer", "mutable m: Map of Text to Integer = {}\nset m at \"k\" to n\nreturn m", "to n\n", "to n + 1\n"),
            ("early return fallback", "xs: List of Integer", "Integer", "let x = xs[0] or return 5\nreturn x", "return 5", "return 6"),
            ("matched binding", "n: Integer", "Integer", "let x = check n {\n when 1 => 10\n when _ => 20\n}\nreturn x", "=> 10", "=> 11"),
            ("matched pattern", "n: Integer", "Integer", "let x = check n {\n when 1 => 10\n when _ => 20\n}\nreturn x", "when 1", "when 2"),
            ("match arm result", "n: Integer", "Integer", "check n {\n when 1 => return 10\n when _ => return 20\n}", "return 20", "return 21"),
            ("swapped record fields", "n: Integer", "Row", "return Row { a: n, b: 0 }", "a: n, b: 0", "a: 0, b: n"),
            ("operator", "n: Integer", "Integer", "return n + 2", "+", "-"),
        ];
        for (what, params, returns, body, from, to) in cases {
            let source =
                format!("{types}pure function subject({params}) returns {returns} {{\n{body}\n}}\n");
            assert_edit_invalidates(what, &source, from, to);
        }
    }

    #[test]
    fn edits_outside_the_body_invalidate_the_functions_that_rely_on_them() {
        let cases = [
            (
                "invariant of a record that only the body names",
                "record Range { low: Integer, high: Integer, invariant \"order\": low <= high }\n\
                 pure function subject(n: Integer) returns Integer {\n\
                 let r = Range { low: n, high: n + 1 }\nreturn r.high\n}\n",
                "low <= high",
                "low < high",
            ),
            (
                "invariant of a record inside another record",
                "record Inner { v: Integer, invariant \"sign\": v >= 0 }\n\
                 record Outer { inner: Inner }\n\
                 pure function subject(o: Outer) returns Integer { return o.inner.v }\n",
                "v >= 0",
                "v >= 1",
            ),
            (
                "function that an invariant calls",
                "pure function floor() returns Integer { return 0 }\n\
                 record Level { v: Integer, invariant \"floor\": v >= floor() }\n\
                 pure function subject(l: Level) returns Integer { return l.v }\n",
                "return 0",
                "return 1",
            ),
            (
                "function that `decreases` calls",
                "pure function rank(n: Integer) returns Integer { return n + 0 }\n\
                 pure function subject(n: Integer) returns Integer\n\
                 require n >= 0\ndecreases rank(n)\n{\n\
                 if n == 0 { return 0 }\nreturn subject(n - 1)\n}\n",
                "n + 0",
                "n + 1",
            ),
            (
                "measure of `decreases`",
                "pure function subject(n: Integer) returns Integer\n\
                 require n >= 0\ndecreases n\n{\n\
                 if n == 0 { return 0 }\nreturn subject(n - 1)\n}\n",
                "decreases n",
                "decreases n + 1",
            ),
            (
                "bound of a refinement type",
                "type Percent = Integer where value is between 0 and 100\n\
                 pure function subject(p: Percent) returns Integer { return p }\n",
                "and 100",
                "and 90",
            ),
            (
                "contract of a callee",
                "pure function callee(n: Integer) returns Integer ensure result >= n { return n + 1 }\n\
                 pure function subject(n: Integer) returns Integer { return callee(n) }\n",
                "result >= n",
                "result > n",
            ),
            (
                "body two calls away",
                "pure function leaf(n: Integer) returns Integer { return n + 1 }\n\
                 pure function middle(n: Integer) returns Integer { return leaf(n) }\n\
                 pure function subject(n: Integer) returns Integer { return middle(n) }\n",
                "n + 1",
                "n + 2",
            ),
            (
                "loop invariant",
                "pure function subject(n: Integer) returns Integer\nrequire n >= 0\n{\n\
                 mutable i = n\nwhile i > 0 invariant i >= 0 decreases i {\nset i to i - 1\n}\nreturn i\n}\n",
                "invariant i >= 0",
                "invariant i > -1",
            ),
        ];
        for (what, source, from, to) in cases {
            assert_edit_invalidates(what, source, from, to);
        }
    }

    #[test]
    fn verdicts_are_not_shared_between_engines_or_options() {
        let dir = scratch_dir("engines");
        let mut store = ClarityStore::open_for_engine(&dir, "dvc4-a").unwrap();
        store.put_contract("m::f", "h", "dvc4", proved_once());
        store.save().unwrap();
        let reopen = |engine| ClarityStore::open_for_engine(&dir, engine).unwrap();
        assert!(reopen("dvc4-a").get_contract("m::f", "h", "dvc4").is_some());
        assert!(reopen("dvc4-a").get_contract("m::f", "h", "z3").is_none());
        assert!(reopen("dvc4-b").get_contract("m::f", "h", "dvc4").is_none());
        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn stored_fields_keep_every_character() {
        for text in ["", "plain", "tab\tline\nback\\slash\r", "é ≤ 日本 🦀", "\\t is not a tab"] {
            let escaped = escape_field(text);
            assert!(!escaped.contains(['\t', '\n']), "{escaped:?}");
            assert_eq!(unescape_field(&escaped), text);
        }
    }

    fn scratch_dir(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("clarity-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    const LIBRARY: &str = "public pure function one() returns Integer { return 1 }\n";
    const ENTRY: &str = "from \"./lib\" use { one }\nfunction main() { print(\"{one()}\") }\n";
    const MANIFEST: &str = "[package]\nname = \"demo\"\nentry = \"src/main.clarity\"\n";

    fn write_project(root: &Path) {
        fs::create_dir_all(root.join("src")).unwrap();
        fs::write(root.join("clarity.toml"), MANIFEST).unwrap();
        fs::write(root.join("src/main.clarity"), ENTRY).unwrap();
        fs::write(root.join("src/lib.clarity"), LIBRARY).unwrap();
    }

    fn project_inputs(input: &Path) -> (RunInputs, String) {
        let loaded = crate::project::load_project(input)
            .unwrap_or_else(|(_, diags)| panic!("{diags:?}"));
        let inputs = RunInputs::of_project(input, &loaded).expect("a pure Clarity project");
        let digest = inputs.digest_as_loaded(&loaded).unwrap();
        assert_eq!(Some(&digest), inputs.digest().as_ref());
        (inputs, digest)
    }

    #[test]
    fn a_remembered_run_repeats_until_any_input_changes() {
        let root = scratch_dir("run-cache");
        let store = root.join(DEFAULT_STORE_DIR);
        write_project(&root);
        let output = "Verified 'démo'\n\n  2 proved\n";
        let args = [root.display().to_string()];
        let cache = RunCache::for_engine(&store, &args, "engine").unwrap();
        assert_eq!(cache.lookup(), None);
        let (inputs, digest) = project_inputs(&root);
        cache.save(&inputs, &digest, output).unwrap();
        assert_eq!(cache.lookup().as_deref(), Some(output));

        type Edit = fn(&Path);
        let edits: [(&str, Edit); 9] = [
            ("entry", |r| fs::write(r.join("src/main.clarity"), format!("{ENTRY}\n")).unwrap()),
            ("imported module", |r| fs::write(r.join("src/lib.clarity"), LIBRARY.replace('1', "2")).unwrap()),
            ("manifest", |r| fs::write(r.join("clarity.toml"), format!("{MANIFEST}# note\n")).unwrap()),
            ("removed manifest", |r| fs::remove_file(r.join("clarity.toml")).unwrap()),
            ("new host manifest", |r| fs::write(r.join("package.json"), "{}").unwrap()),
            ("new sibling module", |r| fs::write(r.join("src/new.clarity"), LIBRARY).unwrap()),
            ("new native sibling", |r| fs::write(r.join("src/lib.ts"), "export {}").unwrap()),
            ("renamed module", |r| fs::rename(r.join("src/lib.clarity"), r.join("src/lib2.clarity")).unwrap()),
            ("removed module", |r| fs::remove_file(r.join("src/lib.clarity")).unwrap()),
        ];
        for (what, edit) in edits {
            edit(&root);
            assert_eq!(cache.lookup(), None, "{what}");
            for extra in ["package.json", "src/new.clarity", "src/lib.ts", "src/lib2.clarity"] {
                let _ = fs::remove_file(root.join(extra));
            }
            write_project(&root);
            assert_eq!(cache.lookup().as_deref(), Some(output), "{what}, undone");
        }

        // Files that no run reads do not cost a rerun.
        fs::write(root.join("src/notes.txt"), "x").unwrap();
        assert!(cache.lookup().is_some());
        fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn a_remembered_run_belongs_to_one_command_and_engine_and_is_checksummed() {
        let root = scratch_dir("run-identity");
        write_project(&root);
        let store = root.join(DEFAULT_STORE_DIR);
        let args = |extra: &[&str]| -> Vec<String> {
            let mut args = vec![root.display().to_string()];
            args.extend(extra.iter().map(|arg| arg.to_string()));
            args
        };
        let open = |extra: &[&str], engine| RunCache::for_engine(&store, &args(extra), engine).unwrap();
        let cache = open(&[], "engine");
        let (inputs, digest) = project_inputs(&root);
        cache.save(&inputs, &digest, "proved\n").unwrap();

        assert!(open(&[], "engine").lookup().is_some());
        assert_eq!(open(&["--solver", "z3"], "engine").lookup(), None);
        assert_eq!(open(&["--check-js-safe-int"], "engine").lookup(), None);
        assert_eq!(open(&[], "newer engine").lookup(), None);

        let raw = fs::read_to_string(&cache.file).unwrap();
        fs::write(&cache.file, raw.replace("proved\n", "forged\n")).unwrap();
        assert_eq!(cache.lookup(), None);
        assert_eq!(fs::read_to_string(store.join(".gitignore")).unwrap().trim(), "*");
        fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn projects_that_read_native_sources_are_never_remembered() {
        let root = scratch_dir("run-native");
        write_project(&root);
        let loaded = crate::project::load_project(&root).unwrap();
        assert!(RunInputs::of_project(&root, &loaded).is_some());

        fs::write(root.join("src/host.ts"), "export function two(): number { return 2; }\n").unwrap();
        let entry = ENTRY.replace("function main", "from \"./host.ts\" use { two }\nfunction main");
        fs::write(root.join("src/main.clarity"), entry).unwrap();
        let loaded = crate::project::load_project(&root)
            .unwrap_or_else(|(_, diags)| panic!("{diags:?}"));
        assert!(RunInputs::of_project(&root, &loaded).is_none());
        fs::remove_dir_all(&root).unwrap();
    }
}
