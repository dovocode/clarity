use std::collections::{BTreeMap, HashMap};
use std::path::PathBuf;

use crate::ast::{BinaryOp, ExternalCallableKind, StateCheckKind, Target, UnaryOp};
use crate::codegen::{
    GeneratedFile, GeneratedProject, escape_string_literal, expand_or_patterns, format_float,
    stmts_always_return, to_pascal_case, to_snake_case,
};
use crate::diagnostics::Span;
use crate::types::*;

#[derive(Debug, Clone)]
pub struct InPlaceRustModule {
    pub mod_ident: String,
    pub source_path: PathBuf,
    pub content: String,
}

pub fn runtime_rs_source() -> &'static str {
    RUNTIME_RS
}

/// Emits every Clarity module in `program` as a crate submodule suitable for inclusion via
/// `clarity-build` (`build.rs` + `$OUT_DIR`), plus any local native `.rs` root modules.
pub fn generate_in_place_modules(
    program: &CheckedProgram,
    skip_main: bool,
) -> (Vec<InPlaceRustModule>, Vec<(String, PathBuf)>) {
    let local_rust_sigs = collect_local_rust_fn_sigs(&program.local_native_files);
    let mut modules = Vec::with_capacity(program.modules.len());
    for (idx, module) in program.modules.iter().enumerate() {
        let is_entry = idx == program.entry_module_index;
        let mut emitter = RustModuleEmitter {
            program,
            module,
            is_entry,
            in_place: true,
            skip_main,
            in_test: false,
            local_rust_sigs: &local_rust_sigs,
            use_counts: HashMap::new(),
            loop_depth: 0,
            tmp_counter: 0,
            let_match_slot: None,
            out: String::new(),
            line_spans: BTreeMap::new(),
        };
        emitter.emit_module();
        modules.push(InPlaceRustModule {
            mod_ident: rs_ident(&module.name),
            source_path: module.source_path.clone(),
            content: emitter.out,
        });
    }
    let mut native_mods = Vec::new();
    for native in &program.local_native_files {
        if native.target == Target::Rust
            && let Some(mod_ident) = &native.rust_root_mod
        {
            native_mods.push((mod_ident.clone(), native.source_path.clone()));
        }
    }
    (modules, native_mods)
}

pub fn generate(program: &CheckedProgram) -> GeneratedProject {
    let mut files = Vec::new();
    files.push(GeneratedFile::plain(
        PathBuf::from("Cargo.toml"),
        emit_cargo_toml(program),
    ));
    files.push(GeneratedFile::plain(
        PathBuf::from("src/clarity_runtime.rs"),
        RUNTIME_RS.to_string(),
    ));
    if program.has_wasm_modules() {
        files.push(GeneratedFile::plain(
            PathBuf::from("src/clarity_wasm.rs"),
            crate::wasm_bridge::runtime_rs_wasm_source().to_string(),
        ));
    }
    if program.has_native_bridges() {
        files.push(GeneratedFile::plain(
            PathBuf::from("src/clarity_native_bridge.rs"),
            crate::native_bridge::runtime_rs_native_bridge_source().to_string(),
        ));
    }

    let local_rust_sigs = collect_local_rust_fn_sigs(&program.local_native_files);
    for native in &program.local_native_files {
        if native.target == Target::Rust {
            files.push(GeneratedFile::plain(
                native.staged_path.clone(),
                native.content.clone(),
            ));
        }
    }

    for (idx, module) in program.modules.iter().enumerate() {
        let is_entry = idx == program.entry_module_index;
        let filename = if is_entry && program.has_main() {
            "src/main.rs".to_string()
        } else if is_entry {
            "src/lib.rs".to_string()
        } else {
            format!("src/{}.rs", module.name)
        };
        let mut emitter = RustModuleEmitter {
            program,
            module,
            is_entry,
            in_place: false,
            skip_main: false,
            in_test: false,
            local_rust_sigs: &local_rust_sigs,
            use_counts: HashMap::new(),
            loop_depth: 0,
            tmp_counter: 0,
            let_match_slot: None,
            out: String::new(),
            line_spans: BTreeMap::new(),
        };
        emitter.emit_module();
        files.push(GeneratedFile {
            relative_path: PathBuf::from(filename),
            content: emitter.out,
            line_spans: emitter.line_spans,
        });
    }

    GeneratedProject {
        target: Target::Rust,
        files,
    }
}

fn emit_cargo_toml(program: &CheckedProgram) -> String {
    let mut deps: BTreeMap<String, (String, Vec<String>)> = BTreeMap::new();
    if program.has_wasm_modules() {
        deps.entry("wasmi".to_string())
            .or_insert_with(|| ("2".to_string(), Vec::new()));
        deps.entry("serde".to_string())
            .or_insert_with(|| ("1".to_string(), vec!["derive".to_string()]));
        deps.entry("serde_json".to_string())
            .or_insert_with(|| ("1".to_string(), Vec::new()));
    }
    for (name, spec) in &program.config.rust_dependencies {
        deps.insert(name.clone(), (spec.version.clone(), spec.features.clone()));
    }
    for module in &program.modules {
        for pkg in &module.external_packages {
            if pkg.target == Target::Rust && !pkg.is_local_native && pkg.package != "std" {
                if let Some(ver) = &pkg.version {
                    let entry = deps
                        .entry(pkg.package.clone())
                        .or_insert_with(|| (ver.clone(), Vec::new()));
                    for feat in &pkg.features {
                        if !entry.1.contains(feat) {
                            entry.1.push(feat.clone());
                        }
                    }
                } else if let Some(entry) = deps.get_mut(&pkg.package) {
                    for feat in &pkg.features {
                        if !entry.1.contains(feat) {
                            entry.1.push(feat.clone());
                        }
                    }
                }
            }
        }
    }

    let mut out = format!(
        "[package]\nname = {}\nversion = {}\nedition = \"2024\"\n\n[dependencies]\n",
        escape_string_literal(&program.config.rust_crate_name),
        escape_string_literal(&program.config.version)
    );
    for (name, (ver, feats)) in deps {
        if feats.is_empty() {
            out.push_str(&format!("{} = {}\n", name, escape_string_literal(&ver)));
        } else {
            let fs = feats
                .iter()
                .map(|f| escape_string_literal(f))
                .collect::<Vec<_>>()
                .join(", ");
            out.push_str(&format!(
                "{} = {{ version = {}, features = [{}] }}\n",
                name,
                escape_string_literal(&ver),
                fs
            ));
        }
    }
    out
}

const RUNTIME_RS: &str = r#"#![allow(dead_code)]

use std::borrow::Cow;
use std::collections::BTreeMap;

pub trait ClarityIntoText {
    fn into_clarity_text(self) -> String;
}

impl ClarityIntoText for String {
    fn into_clarity_text(self) -> String {
        self
    }
}

impl ClarityIntoText for &str {
    fn into_clarity_text(self) -> String {
        self.to_string()
    }
}

impl ClarityIntoText for Cow<'_, str> {
    fn into_clarity_text(self) -> String {
        self.into_owned()
    }
}

pub fn text_len(s: &str) -> i64 {
    s.chars().count() as i64
}

pub fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

pub fn sql_escape(s: &str) -> String {
    format!("'{}'", s.replace('\'', "''"))
}

pub fn item_at<T: Clone>(list: &[T], index: i64) -> Option<T> {
    if index < 0 {
        return None;
    }
    list.get(index as usize).cloned()
}

pub fn value_at<K: Ord, V: Clone>(map: &BTreeMap<K, V>, key: &K) -> Option<V> {
    map.get(key).cloned()
}

pub fn parse_whole(s: &str) -> Result<i64, String> {
    s.trim()
        .parse::<i64>()
        .map_err(|_| format!("Invalid whole number: {}", s))
}

pub fn parse_decimal(s: &str) -> Result<f64, String> {
    s.trim()
        .parse::<f64>()
        .ok()
        .filter(|v| v.is_finite())
        .ok_or_else(|| format!("Invalid decimal number: {}", s))
}

pub fn safe_divide(a: i64, b: i64) -> Result<i64, String> {
    if b == 0 {
        Err("Division by zero".to_string())
    } else {
        Ok(a / b)
    }
}

pub fn keys_of<K: Clone + Ord, V>(map: &BTreeMap<K, V>) -> Vec<K> {
    map.keys().cloned().collect()
}

pub fn combine<T, E>(items: Vec<Result<T, E>>) -> Result<Vec<T>, E> {
    items.into_iter().collect()
}

pub struct StreamSender<T> {
    tx: std::sync::mpsc::SyncSender<T>,
    pull: std::sync::mpsc::Receiver<()>,
}

impl<T> StreamSender<T> {
    pub fn emit(&self, value: T) -> bool {
        if self.tx.send(value).is_err() {
            return false;
        }
        self.pull.recv().is_ok()
    }
}

enum StreamState<T> {
    Pending(Box<dyn FnOnce(StreamSender<T>) + Send + 'static>),
    Running {
        rx: std::sync::mpsc::Receiver<T>,
        pull: std::sync::mpsc::SyncSender<()>,
    },
    Done,
}

pub struct Stream<T> {
    state: StreamState<T>,
}

impl<T: Send + 'static> Stream<T> {
    pub fn spawn<F>(f: F) -> Self
    where
        F: FnOnce(StreamSender<T>) + Send + 'static,
    {
        Self {
            state: StreamState::Pending(Box::new(f)),
        }
    }
}

impl<T: Send + 'static> Iterator for Stream<T> {
    type Item = T;

    fn next(&mut self) -> Option<Self::Item> {
        let state = std::mem::replace(&mut self.state, StreamState::Done);
        let (rx, pull) = match state {
            StreamState::Pending(f) => {
                let (tx, rx) = std::sync::mpsc::sync_channel(0);
                let (pull_tx, pull_rx) = std::sync::mpsc::sync_channel(0);
                let sender = StreamSender { tx, pull: pull_rx };
                std::thread::spawn(move || f(sender));
                (rx, pull_tx)
            }
            StreamState::Running { rx, pull } => {
                if pull.send(()).is_err() {
                    return None;
                }
                (rx, pull)
            }
            StreamState::Done => return None,
        };
        match rx.recv() {
            Ok(item) => {
                self.state = StreamState::Running { rx, pull };
                Some(item)
            }
            Err(_) => {
                self.state = StreamState::Done;
                None
            }
        }
    }
}

type SqlQueryHook = fn(i64, &str, &[String]) -> Result<String, String>;
type SqlExecHook = fn(i64, &str, &[String]) -> Result<i64, String>;

static SQL_HOOKS: std::sync::OnceLock<std::sync::Mutex<Option<(SqlQueryHook, SqlExecHook)>>> =
    std::sync::OnceLock::new();

pub fn register_sql_hooks(query: SqlQueryHook, exec: SqlExecHook) {
    let cell = SQL_HOOKS.get_or_init(|| std::sync::Mutex::new(None));
    if let Ok(mut guard) = cell.lock() {
        *guard = Some((query, exec));
    }
}

pub fn sql_query_json_hook(handle: i64, query: &str, params: &[String]) -> Option<Result<String, String>> {
    let hook = SQL_HOOKS
        .get()
        .and_then(|cell| cell.lock().ok())
        .and_then(|guard| guard.map(|(q, _)| q))?;
    Some(hook(handle, query, params))
}

pub fn sql_exec_hook(handle: i64, query: &str, params: &[String]) -> Option<Result<i64, String>> {
    let hook = SQL_HOOKS
        .get()
        .and_then(|cell| cell.lock().ok())
        .and_then(|guard| guard.map(|(_, e)| e))?;
    Some(hook(handle, query, params))
}
"#;

struct RustModuleEmitter<'a> {
    program: &'a CheckedProgram,
    module: &'a CheckedModule,
    is_entry: bool,
    in_place: bool,
    skip_main: bool,
    in_test: bool,
    local_rust_sigs: &'a HashMap<(String, String), LocalRustFnSig>,
    /// Remaining read count per local variable in the current function for last-use move optimization.
    use_counts: HashMap<String, usize>,
    loop_depth: usize,
    tmp_counter: usize,
    /// Active `(var_name, slot_ident)` when emitting a `LetMatch` block.
    let_match_slot: Option<(String, String)>,
    out: String,
    line_spans: BTreeMap<usize, Span>,
}

impl<'a> RustModuleEmitter<'a> {
    fn fresh_tmp(&mut self, prefix: &str) -> String {
        let id = self.tmp_counter;
        self.tmp_counter += 1;
        format!("__{}_{}", prefix, id)
    }

    fn mark_span(&mut self, span: Span) {
        let line = self.out.bytes().filter(|&b| b == b'\n').count() + 1;
        self.line_spans.entry(line).or_insert(span);
    }

    fn type_contains_external(&self, ty: &Type) -> bool {
        let mut visiting = std::collections::BTreeSet::new();
        self.type_contains_external_inner(ty, &mut visiting)
    }

    fn type_contains_external_inner(
        &self,
        ty: &Type,
        visiting: &mut std::collections::BTreeSet<(usize, String)>,
    ) -> bool {
        match ty {
            Type::External { .. } | Type::Host { .. } | Type::Stream(_) => true,
            Type::List(t) | Type::Optional(t) => self.type_contains_external_inner(t, visiting),
            Type::Map(k, v) | Type::Result(k, v) => {
                self.type_contains_external_inner(k, visiting)
                    || self.type_contains_external_inner(v, visiting)
            }
            Type::Record { module_id, name, type_args } => {
                if !visiting.insert((*module_id, name.clone())) {
                    return false;
                }
                let res = type_args
                    .iter()
                    .any(|t| self.type_contains_external_inner(t, visiting))
                    || self.program.record_def(*module_id, name).is_some_and(|r| {
                        r.fields
                            .iter()
                            .any(|(_, ft)| self.type_contains_external_inner(ft, visiting))
                    });
                visiting.remove(&(*module_id, name.clone()));
                res
            }
            Type::Choice { module_id, name, type_args } => {
                if !visiting.insert((*module_id, name.clone())) {
                    return false;
                }
                let res = type_args
                    .iter()
                    .any(|t| self.type_contains_external_inner(t, visiting))
                    || self.program.choice_def(*module_id, name).is_some_and(|c| {
                        c.variants.iter().any(|v| {
                            v.fields
                                .iter()
                                .any(|(_, ft)| self.type_contains_external_inner(ft, visiting))
                        })
                    });
                visiting.remove(&(*module_id, name.clone()));
                res
            }
            _ => false,
        }
    }

    fn emit_module(&mut self) {
        if let Some(canonical) = &self.module.node_builtin {
            self.out
                .push_str(&crate::node_compat::emit_rs_node_builtin(canonical));
            return;
        }
        if let Some(wasm) = &self.module.wasm_artifact {
            self.out
                .push_str(&crate::wasm_bridge::emit_rs_wasm_module(wasm));
            return;
        }
        if let Some(native) = &self.module.native_bridge {
            self.out
                .push_str(&crate::native_bridge::emit_rs_native_bridge_module(native));
            return;
        }
        if self.is_entry && !self.in_place {
            self.out.push_str("#![forbid(unsafe_code)]\n");
            self.out.push_str(
                "#![allow(unused_variables, unused_parens, dead_code, unused_imports, unused_mut, non_camel_case_types, clippy::all)]\n\n",
            );
            self.out.push_str("pub mod clarity_runtime;\n");
            if self.program.has_wasm_modules() {
                self.out.push_str("pub mod clarity_wasm;\n");
            }
            if self.program.has_native_bridges() {
                self.out.push_str("pub mod clarity_native_bridge;\n");
            }
            for (idx, m) in self.program.modules.iter().enumerate() {
                if idx != self.program.entry_module_index {
                    self.out.push_str(&format!("pub mod {};\n", rs_ident(&m.name)));
                }
            }
            for native in &self.program.local_native_files {
                if native.target == Target::Rust
                    && let Some(mod_ident) = &native.rust_root_mod
                {
                    self.out.push_str(&format!("pub mod {};\n", mod_ident));
                }
            }
            self.out.push('\n');
        }

        self.out
            .push_str("use std::collections::BTreeMap;\n");
        self.out
            .push_str("use crate::clarity_runtime::ClarityIntoText;\n");

        // Rust external trait imports declared in `use rust crate ... { trait "..." }`
        for pkg in &self.module.external_packages {
            if pkg.target == Target::Rust {
                for tr in &pkg.rust_traits {
                    self.out.push_str(&format!("use {};\n", tr));
                }
            }
        }

        // External Rust wrappers
        self.emit_external_wrappers();

        // Type aliases
        for alias in &self.module.type_aliases {
            self.out.push('\n');
            let vis = if alias.public { "pub " } else { "" };
            let tparams = format_rs_type_params(&alias.type_params);
            self.out.push_str(&format!(
                "{}type {}{} = {};\n",
                vis,
                to_pascal_case(&alias.name),
                tparams,
                self.rs_type(&alias.target)
            ));
        }

        // Records
        for rec in &self.module.records {
            self.out.push('\n');
            let vis = if rec.public { "pub " } else { "" };
            if !rec.fields.iter().any(|(_, ft)| self.type_contains_external(ft)) {
                self.out.push_str("#[derive(Debug, Clone, PartialEq)]\n");
            }
            let tparams = format_rs_type_params(&rec.type_params);
            self.out.push_str(&format!(
                "{}struct {}{} {{\n",
                vis,
                to_pascal_case(&rec.name),
                tparams
            ));
            for (fname, fty) in &rec.fields {
                self.out.push_str(&format!(
                    "    pub {}: {},\n",
                    rs_ident(fname),
                    self.rs_type(fty)
                ));
            }
            self.out.push_str("}\n");
        }

        // Choices (enums)
        for ch in &self.module.choices {
            self.out.push('\n');
            let vis = if ch.public { "pub " } else { "" };
            let has_ext = ch
                .variants
                .iter()
                .any(|v| v.fields.iter().any(|(_, ft)| self.type_contains_external(ft)));
            if !has_ext {
                self.out.push_str("#[derive(Debug, Clone, PartialEq)]\n");
            }
            let tparams = format_rs_type_params(&ch.type_params);
            self.out.push_str(&format!(
                "{}enum {}{} {{\n",
                vis,
                to_pascal_case(&ch.name),
                tparams
            ));
            for var in &ch.variants {
                let vname = to_pascal_case(&var.name);
                if var.fields.is_empty() {
                    self.out.push_str(&format!("    {},\n", vname));
                } else {
                    let fs = var
                        .fields
                        .iter()
                        .map(|(n, t)| format!("{}: {}", rs_ident(n), self.rs_type(t)))
                        .collect::<Vec<_>>()
                        .join(", ");
                    self.out.push_str(&format!("    {} {{ {} }},\n", vname, fs));
                }
            }
            self.out.push_str("}\n");
        }

        // Declarative verified state-machine models
        for model in &self.module.models {
            self.out.push('\n');
            self.mark_span(model.span);
            let vis = if model.public { "pub " } else { "" };
            let mname = to_pascal_case(&model.name);
            let msnake = to_snake_case(&model.name);
            let state_ty = format!("{}State", mname);
            let action_ty = format!("{}Action", mname);
            self.out
                .push_str("#[derive(Debug, Clone, PartialEq)]\n");
            self.out.push_str(&format!("{}struct {} {{\n", vis, state_ty));
            for sf in &model.state_fields {
                self.out.push_str(&format!(
                    "    {} {}: {},\n",
                    vis,
                    rs_ident(&sf.name),
                    self.rs_type(&sf.ty)
                ));
            }
            self.out.push_str("}\n");
            self.out
                .push_str("#[derive(Debug, Clone, Copy, PartialEq, Eq)]\n");
            self.out.push_str(&format!("{}enum {} {{\n", vis, action_ty));
            for tr in &model.transitions {
                self.out
                    .push_str(&format!("    {},\n", to_pascal_case(&tr.name)));
            }
            self.out.push_str("}\n");
            self.out.push_str(&format!(
                "{}fn create_{}() -> {} {{\n    {} {{\n",
                vis, msnake, state_ty, state_ty
            ));
            for sf in &model.state_fields {
                let expr = self.emit_expr(&sf.initial);
                self.out.push_str(&format!(
                    "        {}: {},\n",
                    rs_ident(&sf.name),
                    expr
                ));
            }
            self.out.push_str("    }\n}\n");
            self.out.push_str(&format!(
                "{}fn step_{}(state: {}, action: {}) -> Result<{}, String> {{\n",
                vis, msnake, state_ty, action_ty, state_ty
            ));
            for sf in &model.state_fields {
                let n = rs_ident(&sf.name);
                self.out
                    .push_str(&format!("    let mut {n} = state.{n};\n"));
            }
            if model.transitions.is_empty() {
                self.out.push_str("    match action {}\n}\n");
            } else {
                self.out.push_str("    match action {\n");
                for tr in &model.transitions {
                    let vname = to_pascal_case(&tr.name);
                    self.out
                        .push_str(&format!("        {}::{} => {{\n", action_ty, vname));
                    if let Some(guard) = &tr.guard {
                        let gexpr = self.emit_expr(guard);
                        self.out.push_str(&format!(
                            "            if !({}) {{ return Err({:?}.to_string()); }}\n",
                            gexpr,
                            format!("Guard failed for transition '{}'", tr.name)
                        ));
                    }
                    self.emit_stmts(&tr.body, 3);
                    let ret_fields = model
                        .state_fields
                        .iter()
                        .map(|sf| rs_ident(&sf.name))
                        .collect::<Vec<_>>()
                        .join(", ");
                    self.out.push_str(&format!(
                        "            Ok({} {{ {} }})\n        }}\n",
                        state_ty, ret_fields
                    ));
                }
                self.out.push_str("    }\n}\n");
            }
        }

        // Capabilities (typed runtime effect handler structs)
        let handled_caps = crate::codegen::program_handled_caps(self.program);
        for cap in &self.module.capabilities {
            if cap.methods.is_empty() {
                continue;
            }
            self.out.push('\n');
            self.mark_span(cap.span);
            let vis = if cap.public { "pub " } else { "" };
            let cname = to_pascal_case(&cap.name);
            self.out
                .push_str(&format!("#[derive(Clone)]\n{}struct {} {{\n", vis, cname));
            for m in &cap.methods {
                let ps: Vec<String> = m.params.iter().map(|(_, t)| self.rs_type(t)).collect();
                let ret = if m.return_type == Type::Nothing {
                    String::new()
                } else {
                    format!(" -> {}", self.rs_type(&m.return_type))
                };
                self.out.push_str(&format!(
                    "    pub {}: std::rc::Rc<dyn Fn({}){}>,\n",
                    rs_ident(&m.name),
                    ps.join(", "),
                    ret
                ));
            }
            self.out.push_str("}\n");

            if handled_caps.contains(&cap.name) {
                self.out.push_str(&format!(
                    "#[allow(dead_code)]\n{}struct {}__EffectHandler<'a, __R> {{\n",
                    vis, cname
                ));
                for m in &cap.methods {
                    let mut ps: Vec<String> =
                        m.params.iter().map(|(_, t)| self.rs_type(t)).collect();
                    if m.return_type == Type::Nothing {
                        ps.push("&dyn Fn() -> __R".to_string());
                    } else {
                        ps.push(format!("&dyn Fn({}) -> __R", self.rs_type(&m.return_type)));
                    }
                    self.out.push_str(&format!(
                        "    pub {}: &'a dyn Fn({}) -> __R,\n",
                        rs_ident(&m.name),
                        ps.join(", ")
                    ));
                }
                self.out.push_str("}\n");
            }
        }

        // Functions
        for func in &self.module.functions {
            if self.skip_main && func.name == "main" {
                continue;
            }
            self.out.push('\n');
            self.mark_span(func.span);
            let vis = if func.public && !(self.is_entry && !self.in_place && func.name == "main") {
                "pub "
            } else {
                ""
            };
            let mut param_list: Vec<String> = func
                .params
                .iter()
                .map(|(n, t)| format!("{}: {}", rs_ident(n), self.rs_type(t)))
                .collect();
            for (cap_name, cap_mod_id) in &func.runtime_caps {
                let cap_ty = self.qualified_type_path(*cap_mod_id, cap_name);
                param_list.push(format!(
                    "__cap_{}: &{}",
                    cap_name.to_ascii_lowercase(),
                    cap_ty
                ));
            }
            let params = param_list.join(", ");
            let ret = if func.return_type == Type::Nothing {
                String::new()
            } else {
                format!(" -> {}", self.rs_type(&func.return_type))
            };
            let tparams = format_rs_type_params(&func.type_params);
            self.out.push_str(&format!(
                "{}fn {}{}({}){} {{\n",
                vis,
                rs_ident(&func.name),
                tparams,
                params,
                ret
            ));
            let stmts = match &func.body {
                CheckedFunctionBody::Portable(s) => s,
                CheckedFunctionBody::TargetSpecific(map) => {
                    map.get(&Target::Rust).expect("rust target checked")
                }
            };
            self.use_counts.clear();
            count_var_uses_in_stmts(stmts, &mut self.use_counts);
            self.loop_depth = 0;
            if func.is_generator {
                self.out
                    .push_str("    crate::clarity_runtime::Stream::spawn(move |__tx| {\n");
                self.emit_stmts(stmts, 2);
                self.out.push_str("    })\n");
            } else {
                self.emit_stmts(stmts, 1);
            }
            self.out.push_str("}\n");

            if !func.is_async
                && !func.is_generator
                && func
                    .runtime_caps
                    .iter()
                    .any(|(c, _)| handled_caps.contains(c))
            {
                let mut cps_params: Vec<String> = func
                    .params
                    .iter()
                    .map(|(n, t)| format!("{}: {}", rs_ident(n), self.rs_type(t)))
                    .collect();
                for (cap_name, cap_mod_id) in &func.runtime_caps {
                    let base_ty = self.qualified_type_path(*cap_mod_id, cap_name);
                    let cap_ty = if handled_caps.contains(cap_name) {
                        format!("&{}__EffectHandler<'_, __R>", base_ty)
                    } else {
                        format!("&{}", base_ty)
                    };
                    cps_params.push(format!(
                        "__cap_{}: {}",
                        cap_name.to_ascii_lowercase(),
                        cap_ty
                    ));
                }
                if func.return_type == Type::Nothing {
                    cps_params.push("__k: &dyn Fn() -> __R".to_string());
                } else {
                    cps_params.push(format!(
                        "__k: &dyn Fn({}) -> __R",
                        self.rs_type(&func.return_type)
                    ));
                }
                let cps_tparams = if func.type_params.is_empty() {
                    "<__R>".to_string()
                } else {
                    let inner: Vec<String> = func
                        .type_params
                        .iter()
                        .map(|t| format!("{}: Clone + std::fmt::Debug + PartialEq", to_pascal_case(t)))
                        .collect();
                    format!("<{}, __R>", inner.join(", "))
                };
                self.out.push_str(&format!(
                    "\n#[allow(dead_code, unused_variables)]\n{}fn {}__cps{}({}) -> __R {{\n",
                    vis,
                    rs_ident(&func.name),
                    cps_tparams,
                    cps_params.join(", ")
                ));
                self.loop_depth += 1;
                let body_code = self.emit_cps_stmts_rs(
                    stmts,
                    &handled_caps,
                    "__k",
                    func.return_type == Type::Nothing,
                    false,
                );
                self.loop_depth -= 1;
                self.out.push_str(&format!("    {}\n", body_code));
                self.out.push_str("}\n");
            }
        }

        if !self.module.tests.is_empty() {
            self.out.push_str(
                "\n#[cfg(test)]\n#[allow(unused_imports, unused_variables, dead_code, unused_mut)]\nmod clarity_tests {\n    use super::*;\n",
            );
            self.in_test = true;
            for (idx, test) in self.module.tests.iter().enumerate() {
                self.out.push('\n');
                self.mark_span(test.span);
                let mut clean = String::new();
                for ch in test.name.chars() {
                    if ch.is_ascii_alphanumeric() {
                        clean.push(ch.to_ascii_lowercase());
                    } else if !clean.ends_with('_') {
                        clean.push('_');
                    }
                }
                let clean = clean.trim_matches('_');
                let fn_name = if clean.is_empty() {
                    format!("test_{}", idx)
                } else {
                    format!("test_{}_{}", idx, clean)
                };
                self.out.push_str("    #[test]\n");
                if test.skip {
                    self.out.push_str("    #[ignore]\n");
                }
                self.out.push_str(&format!("    fn {}() {{\n", fn_name));
                self.use_counts.clear();
                count_var_uses_in_stmts(&test.body, &mut self.use_counts);
                self.loop_depth = 0;
                self.emit_stmts(&test.body, 2);
                self.out.push_str("    }\n");
            }
            self.in_test = false;
            self.out.push_str("}\n");
        }
    }

    fn emit_external_wrappers(&mut self) {
        for ext in self.module.external_callables.values() {
            let Some(binding) = ext.bindings.get(&Target::Rust) else {
                continue;
            };
            self.out.push('\n');
            let wrapper_name = format!("__clarity_ext_{}", ext.name);
            let mut params = Vec::new();
            let mut arg_names = Vec::new();
            for (idx, (pname, pty)) in ext.params.iter().enumerate() {
                let borrowed = binding.borrowed_params.get(idx).copied().unwrap_or(false);
                let rty = if borrowed {
                    if *pty == Type::Text {
                        "&str".to_string()
                    } else {
                        format!("&{}", self.rs_type(pty))
                    }
                } else {
                    self.rs_type(pty)
                };
                let rname = rs_ident(pname);
                params.push(format!("{}: {}", rname, rty));
                let call_arg = if let Some(Some(cast)) = binding.param_casts.get(idx) {
                    format!("({} as {})", rname, cast)
                } else {
                    rname
                };
                arg_names.push(call_arg);
            }

            let ret_sig = if ext.return_type == Type::Nothing {
                String::new()
            } else {
                format!(" -> {}", self.rs_type(&ext.return_type))
            };

            let raw_call = match binding.kind {
                ExternalCallableKind::Function | ExternalCallableKind::Constructor => {
                    let sym = if binding.package.starts_with("crate::")
                        && !binding.target_symbol.contains("::")
                    {
                        format!("{}::{}", binding.package, binding.target_symbol)
                    } else {
                        binding.target_symbol.clone()
                    };
                    format!("{}({})", sym, arg_names.join(", "))
                }
                ExternalCallableKind::Method => {
                    let idx = binding.self_param_index.min(arg_names.len().saturating_sub(1));
                    let recv = &arg_names[idx];
                    let rest: Vec<&str> = arg_names
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| *i != idx)
                        .map(|(_, a)| a.as_str())
                        .collect();
                    format!("{}.{}({})", recv, binding.target_symbol, rest.join(", "))
                }
                ExternalCallableKind::Property => {
                    let idx = binding.self_param_index.min(arg_names.len().saturating_sub(1));
                    let recv = &arg_names[idx];
                    format!("{}.{}", recv, binding.target_symbol)
                }
            };

            let body_line = if binding.fallible_text {
                match &binding.raw_return_type {
                    Type::Text => format!(
                        "({}).map(ClarityIntoText::into_clarity_text).map_err(|e| e.to_string())",
                        raw_call
                    ),
                    Type::Whole => format!(
                        "({}).map(|v| v as i64).map_err(|e| e.to_string())",
                        raw_call
                    ),
                    _ => format!("({}).map_err(|e| e.to_string())", raw_call),
                }
            } else {
                match &binding.raw_return_type {
                    Type::Nothing => format!("{};", raw_call),
                    Type::Whole => format!("({}) as i64", raw_call),
                    Type::Text => format!("ClarityIntoText::into_clarity_text({})", raw_call),
                    Type::Optional(inner) if **inner == Type::Text => {
                        format!("({}).map(ClarityIntoText::into_clarity_text)", raw_call)
                    }
                    _ => raw_call,
                }
            };

            self.out.push_str(&format!(
                "fn {}({}){} {{\n    {}\n}}\n",
                wrapper_name,
                params.join(", "),
                ret_sig,
                body_line
            ));
        }
    }

    fn rs_type(&self, ty: &Type) -> String {
        match ty {
            Type::Text | Type::TemplateLiteral(_) => "String".to_string(),
            Type::Whole => "i64".to_string(),
            Type::Decimal => "f64".to_string(),
            Type::Flag => "bool".to_string(),
            Type::Nothing => "()".to_string(),
            Type::ClassRef => "()".to_string(),
            Type::TypeParam(name) => name.clone(),
            Type::Future(inner) => self.rs_type(inner),
            Type::Stream(inner) => {
                format!("crate::clarity_runtime::Stream<{}>", self.rs_type(inner))
            }
            Type::List(inner) => format!("Vec<{}>", self.rs_type(inner)),
            Type::Map(k, v) => format!("BTreeMap<{}, {}>", self.rs_type(k), self.rs_type(v)),
            Type::Optional(inner) => format!("Option<{}>", self.rs_type(inner)),
            Type::Result(ok_t, err_t) => {
                format!("Result<{}, {}>", self.rs_type(ok_t), self.rs_type(err_t))
            }
            Type::Record { module_id, name, type_args }
            | Type::Choice { module_id, name, type_args }
            | Type::Class { module_id, name, type_args } => {
                let base = self.qualified_type_path(*module_id, name);
                if type_args.is_empty() {
                    base
                } else {
                    let args: Vec<String> = type_args.iter().map(|t| self.rs_type(t)).collect();
                    format!("{}<{}>", base, args.join(", "))
                }
            }
            Type::External { module_id, name, type_args } => {
                let base = self
                    .program
                    .external_type_def(*module_id, name)
                    .and_then(|d| d.target_types.get(&Target::Rust))
                    .map(|spec| {
                        if spec.package.starts_with("crate::") && !spec.target_type.contains("::") {
                            format!("{}::{}", spec.package, spec.target_type)
                        } else {
                            spec.target_type.clone()
                        }
                    })
                    .unwrap_or_else(|| rs_ident(name));
                if type_args.is_empty() {
                    base
                } else {
                    let args: Vec<String> = type_args.iter().map(|t| self.rs_type(t)).collect();
                    format!("{}<{}>", base, args.join(", "))
                }
            }
            Type::Function { params, ret } => {
                let ps: Vec<String> = params.iter().map(|t| self.rs_type(t)).collect();
                format!("fn({}) -> {}", ps.join(", "), self.rs_type(ret))
            }
            Type::Host { .. } | Type::Unknown => "_".to_string(),
        }
    }

    fn qualified_type_path(&self, module_id: usize, name: &str) -> String {
        let tname = to_pascal_case(name);
        if module_id == self.module.id {
            tname
        } else {
            let m = &self.program.modules[module_id];
            format!("crate::{}::{}", rs_ident(&m.name), tname)
        }
    }

    fn qualified_func_path(&self, module_id: usize, name: &str) -> String {
        if module_id == self.module.id {
            rs_ident(name)
        } else {
            let m = &self.program.modules[module_id];
            format!("crate::{}::{}", rs_ident(&m.name), rs_ident(name))
        }
    }

    // Capture arguments once, in source order, before registering cleanup or starting tasks.
    fn prepare_task(
        &mut self,
        call: &CheckedExpr,
        prelude: &mut Vec<String>,
        repeat: bool,
    ) -> String {
        let CheckedExprKind::Call {
            callee: CallTarget::ModuleFunc { module_id, name },
            args,
        } = &call.kind
        else {
            unreachable!()
        };
        let mut values = vec![];
        for a in args {
            let tmp = self.fresh_tmp("arg");
            let value = self.emit_expr(a);

            prelude.push(format!("let {tmp} = {value};"));
            values.push(if repeat {
                format!("{tmp}.clone()")
            } else {
                tmp
            });
        }
        let function = self.qualified_func_path(*module_id, name);
        if let Some(target_fn) = self.program.modules[*module_id]
            .functions
            .iter()
            .find(|f| f.name == *name)
        {
            for (cap_name, _) in &target_fn.runtime_caps {
                values.push(format!("__cap_{}", cap_name.to_ascii_lowercase()));
            }
        }
        format!("{function}({})", values.join(", "))
    }

    fn emit_stmts(&mut self, stmts: &[CheckedStmt], indent: usize) {
        for stmt in stmts {
            self.emit_stmt(stmt, indent);
        }
    }

    fn emit_stmt(&mut self, stmt: &CheckedStmt, indent: usize) {
        self.mark_span(stmt.span);
        let pad = "    ".repeat(indent);
        match &stmt.kind {
            CheckedStmtKind::Let {
                name,
                mutable,
                ty,
                value,
            } => {
                let mut_kw = if *mutable { "mut " } else { "" };
                let val = self.emit_expr(value);
                if matches!(ty, Type::Host { .. }) {
                    self.out
                        .push_str(&format!("{}let {}{} = {};\n", pad, mut_kw, rs_ident(name), val));
                } else {
                    self.out.push_str(&format!(
                        "{}let {}{}: {} = {};\n",
                        pad,
                        mut_kw,
                        rs_ident(name),
                        self.rs_type(ty),
                        val
                    ));
                }
            }
            CheckedStmtKind::LetMatch {
                name,
                mutable,
                ty,
                match_stmt,
            } => {
                let mut_kw = if *mutable { "mut " } else { "" };
                let slot = self.fresh_tmp("slot");
                let ty_ann = if matches!(ty, Type::Host { .. }) {
                    String::new()
                } else {
                    format!(": {}", self.rs_type(ty))
                };
                let slot_ty = if matches!(ty, Type::Host { .. }) {
                    "Option<_>".to_string()
                } else {
                    format!("Option<{}>", self.rs_type(ty))
                };
                self.out.push_str(&format!(
                    "{}let {}{}{} = {{\n{}    let mut {}: {} = None;\n",
                    pad,
                    mut_kw,
                    rs_ident(name),
                    ty_ann,
                    pad,
                    slot,
                    slot_ty
                ));
                let prev_slot = self.let_match_slot.replace((name.clone(), slot.clone()));
                self.emit_stmt(match_stmt, indent + 1);
                self.let_match_slot = prev_slot;
                self.out.push_str(&format!(
                    "{}    {}.expect(\"clarity: exhaustive check\")\n{}}};\n",
                    pad, slot, pad
                ));
            }
            CheckedStmtKind::LetOrReturn {
                name,
                mutable,
                ty,
                expr,
                fallback,
                is_option,
            } => {
                let mut_kw = if *mutable { "mut " } else { "" };
                let raw = self.emit_expr(expr);
                let fb = self.emit_expr(fallback);
                let ty_ann = if matches!(ty, Type::Host { .. }) {
                    String::new()
                } else {
                    format!(": {}", self.rs_type(ty))
                };
                let (ok_pat, err_pat) = if *is_option {
                    ("Some(__v)", "None")
                } else {
                    ("Ok(__v)", "Err(_)")
                };
                self.out.push_str(&format!(
                    "{}let {}{}{} = match {} {{\n{}    {} => __v,\n{}    {} => return {},\n{}}};\n",
                    pad,
                    mut_kw,
                    rs_ident(name),
                    ty_ann,
                    raw,
                    pad,
                    ok_pat,
                    pad,
                    err_pat,
                    fb,
                    pad
                ));
            }
            CheckedStmtKind::TargetBlock(map) => {
                if let Some(stmts) = map.get(&Target::Rust) {
                    self.emit_stmts(stmts, indent);
                }
            }
            CheckedStmtKind::Set { name, value } => {
                let val = self.emit_expr(value);
                if let Some((ref target_name, ref slot)) = self.let_match_slot
                    && target_name == name
                {
                    self.out
                        .push_str(&format!("{}{} = Some({});\n", pad, slot, val));
                } else {
                    self.out
                        .push_str(&format!("{}{} = {};\n", pad, rs_ident(name), val));
                }
            }
            CheckedStmtKind::Append { value, target, .. } => {
                let val = self.emit_expr(value);
                self.out
                    .push_str(&format!("{}{}.push({});\n", pad, rs_ident(target), val));
            }
            CheckedStmtKind::Put {
                value,
                key,
                target,
                is_list,
                ..
            } => {
                let k = self.emit_expr(key);
                let v = self.emit_expr(value);
                if *is_list {
                    self.out.push_str(&format!(
                        "{}{}[({}) as usize] = {};\n",
                        pad,
                        rs_ident(target),
                        k,
                        v
                    ));
                } else {
                    self.out.push_str(&format!(
                        "{}{}.insert({}, {});\n",
                        pad,
                        rs_ident(target),
                        k,
                        v
                    ));
                }
            }
            CheckedStmtKind::Remove { key, target, .. } => {
                let k = self.emit_expr(key);
                self.out
                    .push_str(&format!("{}{}.remove(&({}));\n", pad, rs_ident(target), k));
            }
            CheckedStmtKind::If {
                condition,
                then_stmts,
                else_stmts,
            } => {
                let cond = self.emit_expr(condition);
                self.out.push_str(&format!("{}if {} {{\n", pad, cond));
                self.emit_stmts(then_stmts, indent + 1);
                if let Some(es) = else_stmts {
                    self.out.push_str(&format!("{}}} else {{\n", pad));
                    self.emit_stmts(es, indent + 1);
                }
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedStmtKind::ForEachList {
                var, list, body, ..
            } => {
                let l = self.emit_expr(list);
                self.out
                    .push_str(&format!("{}for {} in {} {{\n", pad, rs_ident(var), l));
                self.loop_depth += 1;
                self.emit_stmts(body, indent + 1);
                self.loop_depth -= 1;
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedStmtKind::ForEachMap {
                key_var,
                val_var,
                map,
                body,
                ..
            } => {
                let m = self.emit_expr(map);
                self.out.push_str(&format!(
                    "{}for ({}, {}) in {} {{\n",
                    pad,
                    rs_ident(key_var),
                    rs_ident(val_var),
                    m
                ));
                self.loop_depth += 1;
                self.emit_stmts(body, indent + 1);
                self.loop_depth -= 1;
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedStmtKind::ForRange {
                var,
                start,
                end,
                inclusive,
                body,
                ..
            } => {
                let s = self.emit_expr(start);
                let e = self.emit_expr(end);
                let dots = if *inclusive { "..=" } else { ".." };
                self.out.push_str(&format!(
                    "{}for {} in ({}){}({}) {{\n",
                    pad,
                    rs_ident(var),
                    s,
                    dots,
                    e
                ));
                self.loop_depth += 1;
                self.emit_stmts(body, indent + 1);
                self.loop_depth -= 1;
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedStmtKind::ForEachAwait {
                var, stream, body, ..
            } => {
                let s = self.emit_expr(stream);
                self.out
                    .push_str(&format!("{}for {} in {} {{\n", pad, rs_ident(var), s));
                self.loop_depth += 1;
                self.emit_stmts(body, indent + 1);
                self.loop_depth -= 1;
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedStmtKind::While {
                condition, body, ..
            } => {
                self.loop_depth += 1;
                let cond = self.emit_expr(condition);
                self.out.push_str(&format!("{}while {} {{\n", pad, cond));
                self.emit_stmts(body, indent + 1);
                self.loop_depth -= 1;
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedStmtKind::Match { subject, arms } => {
                let subj = self.emit_expr(subject);
                let tmp = self.fresh_tmp("match");
                let matched = self.fresh_tmp("matched");
                self.out
                    .push_str(&format!("{}let {} = {};\n", pad, tmp, subj));
                self.out
                    .push_str(&format!("{}let mut {} = false;\n", pad, matched));
                let tmp_ref = format!("(&{})", tmp);
                for arm in arms {
                    for pat in expand_or_patterns(&arm.pattern) {
                        self.out
                            .push_str(&format!("{}if !{} {{\n", pad, matched));
                        self.emit_rs_pattern_step(
                            &pat,
                            &tmp_ref,
                            &matched,
                            arm.guard.as_ref(),
                            &arm.body,
                            indent + 1,
                        );
                        self.out.push_str(&format!("{}}}\n", pad));
                    }
                }
                let all_return = !arms.is_empty() && arms.iter().all(|a| stmts_always_return(&a.body));
                self.out.push_str(&format!(
                    "{}if !{} {{\n{}    unreachable!(\"clarity: exhaustive check\");\n{}}}\n",
                    pad, matched, pad, pad
                ));
                if all_return {
                    self.out.push_str(&format!(
                        "{}unreachable!(\"clarity: exhaustive check\");\n",
                        pad
                    ));
                }
            }
            CheckedStmtKind::Return(opt_expr) => {
                if let Some(e) = opt_expr {
                    let val = self.emit_expr(e);
                    self.out.push_str(&format!("{}return {};\n", pad, val));
                } else {
                    self.out.push_str(&format!("{}return;\n", pad));
                }
            }
            CheckedStmtKind::Throw(e) => {
                let val = self.emit_expr(e);
                if matches!(e.ty, Type::Text) {
                    self.out.push_str(&format!("{}panic!(\"{{}}\", {});\n", pad, val));
                } else {
                    self.out.push_str(&format!("{}panic!(\"{{:?}}\", {});\n", pad, val));
                }
            }
            CheckedStmtKind::Yield(e) => {
                let val = self.emit_expr(e);
                self.out.push_str(&format!(
                    "{}if !__tx.emit({}) {{\n{}    return;\n{}}}\n",
                    pad, val, pad, pad
                ));
            }
            CheckedStmtKind::YieldAll(e) => {
                let val = self.emit_expr(e);
                self.out.push_str(&format!(
                    "{}for __v in {} {{\n{}    if !__tx.emit(__v) {{\n{}        return;\n{}    }}\n{}}}\n",
                    pad, val, pad, pad, pad, pad
                ));
            }
            CheckedStmtKind::Stop => {
                self.out.push_str(&format!("{}break;\n", pad));
            }
            CheckedStmtKind::Skip => {
                self.out.push_str(&format!("{}continue;\n", pad));
            }
            CheckedStmtKind::Always(call) => {
                let mut prelude = vec![];
                let action = self.prepare_task(call, &mut prelude, false);
                let guard = self.fresh_tmp("cleanup");
                self.out.push_str(&format!("{pad}{} let {guard} = {{ struct Cleanup<F:FnOnce()>(Option<F>); impl<F:FnOnce()> Drop for Cleanup<F> {{ fn drop(&mut self) {{ if let Some(cleanup)=self.0.take() {{cleanup()}} }} }} Cleanup(Some(move || {{ {action}; }})) }};\n",prelude.join(" ")));
            }
            CheckedStmtKind::Prove(e) => {
                if self.in_test {
                    let cond = self.emit_expr(e);
                    self.out.push_str(&format!(
                        "{}assert!({}, \"prove assertion failed\");\n",
                        pad, cond
                    ));
                }
            }
            CheckedStmtKind::Provide { bindings, body, .. } => {
                self.out.push_str(&format!("{}{{\n", pad));
                let inner_pad = "    ".repeat(indent + 1);
                for binding in bindings {
                    if binding.handlers.is_empty() {
                        continue;
                    }
                    let cap_mod_id = binding.module_id.unwrap_or(self.module.id);
                    let cap_ty = self.qualified_type_path(cap_mod_id, &binding.capability);
                    let cap_var = format!("__cap_{}", binding.capability.to_ascii_lowercase());
                    self.out.push_str(&format!(
                        "{}let {}_val = {} {{\n",
                        inner_pad, cap_var, cap_ty
                    ));
                    let method_pad = "    ".repeat(indent + 2);
                    for h in &binding.handlers {
                        let ps = h
                            .params
                            .iter()
                            .map(|(n, t)| format!("{}: {}", rs_ident(n), self.rs_type(t)))
                            .collect::<Vec<_>>()
                            .join(", ");
                        let ret = if h.return_type == Type::Nothing {
                            String::new()
                        } else {
                            format!(" -> {}", self.rs_type(&h.return_type))
                        };
                        self.out.push_str(&format!(
                            "{}{}: std::rc::Rc::new(move |{}|{} {{\n",
                            method_pad,
                            rs_ident(&h.name),
                            ps,
                            ret
                        ));
                        self.loop_depth += 1;
                        self.emit_stmts(&h.body, indent + 3);
                        self.loop_depth -= 1;
                        self.out.push_str(&format!("{}}}),\n", method_pad));
                    }
                    self.out.push_str(&format!("{}}};\n", inner_pad));
                    self.out.push_str(&format!(
                        "{}let {} = &{}_val;\n",
                        inner_pad, cap_var, cap_var
                    ));
                }
                self.emit_stmts(body, indent + 1);
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedStmtKind::Together(tasks) => {
                let mut pre = vec![];
                let mut workers = vec![];
                let mut names = vec![];
                let mut values = vec![];
                for (n, c) in tasks {
                    let action = self.prepare_task(c, &mut pre, false);
                    let handle = self.fresh_tmp("job");
                    names.push(rs_ident(n));
                    workers.push(format!("let {handle}=__scope.spawn(move || {action});"));
                    values.push(format!(
                        "{handle}.join().unwrap_or_else(|e| std::panic::resume_unwind(e))"
                    ));
                }
                self.out.push_str(&format!(
                    "{pad}{} let ({})=std::thread::scope(|__scope| {{ {} ({}) }});\n",
                    pre.join(" "),
                    names.join(", "),
                    workers.join(" "),
                    values.join(", ")
                ));
            }
            CheckedStmtKind::Race {
                name,
                mutable,
                ty,
                branches,
            } => {
                let mut_kw = if *mutable { "mut " } else { "" };
                let rty = self.rs_type(ty);
                let rendered: Vec<String> = branches.iter().map(|(_, e)| self.emit_expr(e)).collect();
                let async_mod = self
                    .program
                    .modules
                    .iter()
                    .find(|m| m.node_builtin.as_deref() == Some("clarity:async"))
                    .map(|m| rs_ident(&m.name));
                let mut spawn_code = String::new();
                for expr_code in &rendered {
                    spawn_code.push_str(&format!(
                        "__scope.spawn(|| {{ let __v: {rty} = {expr_code}; let mut __g = __winner.lock().unwrap(); if __g.is_none() {{ *__g = Some(__v); __notify.notify_all(); }} }}); "
                    ));
                }
                let parallel_block = format!(
                    "{{ let __winner: std::sync::Mutex<Option<{rty}>> = std::sync::Mutex::new(None); let __notify = std::sync::Condvar::new(); std::thread::scope(|__scope| {{ {spawn_code} let mut __g = __winner.lock().unwrap(); while __g.is_none() {{ __g = __notify.wait(__g).unwrap(); }} __g.take().unwrap() }}) }}"
                );
                if let Some(am) = async_mod {
                    let mut det_arms = String::new();
                    for expr_code in &rendered {
                        det_arms.push_str(&format!(
                            "crate::{am}::set_clock_ms(__t0); let __v: {rty} = {expr_code}; let __d = crate::{am}::now_ms().saturating_sub(__t0); if __best.as_ref().is_none_or(|(bd, _)| __d < *bd) {{ __best = Some((__d, __v)); }} "
                        ));
                    }
                    self.out.push_str(&format!(
                        "{pad}let {mut_kw}{}: {rty} = if crate::{am}::is_deterministic() {{ let __t0 = crate::{am}::now_ms(); let mut __best: Option<(i64, {rty})> = None; {det_arms} let (__bd, __bv) = __best.unwrap(); crate::{am}::set_clock_ms(__t0.saturating_add(__bd)); __bv }} else {parallel_block};\n",
                        rs_ident(name)
                    ));
                } else {
                    self.out.push_str(&format!(
                        "{pad}let {mut_kw}{}: {rty} = {parallel_block};\n",
                        rs_ident(name)
                    ));
                }
            }
            CheckedStmtKind::Discard(e) | CheckedStmtKind::Consume(e) => {
                let val = self.emit_expr(e);
                self.out.push_str(&format!("{}let _ = {};\n", pad, val));
            }
            CheckedStmtKind::Expr(e) => {
                let val = self.emit_expr(e);
                self.out.push_str(&format!("{}{};\n", pad, val));
            }
        }
    }

    fn emit_rs_pattern_step(
        &mut self,
        pat: &CheckedPattern,
        target_ref: &str,
        matched: &str,
        guard: Option<&CheckedExpr>,
        body: &[CheckedStmt],
        indent: usize,
    ) {
        let queue = vec![(pat.clone(), target_ref.to_string())];
        self.emit_rs_pattern_queue(&queue, matched, guard, body, indent);
    }

    fn emit_rs_pattern_queue(
        &mut self,
        queue: &[(CheckedPattern, String)],
        matched: &str,
        guard: Option<&CheckedExpr>,
        body: &[CheckedStmt],
        indent: usize,
    ) {
        let pad = "    ".repeat(indent);
        let Some(((pat, target_ref), rest)) = queue.split_first() else {
            if let Some(g) = guard {
                let g_expr = self.emit_expr(g);
                self.out.push_str(&format!("{}if {} {{\n", pad, g_expr));
                self.out
                    .push_str(&format!("{}    {} = true;\n", pad, matched));
                self.emit_stmts(body, indent + 1);
                self.out.push_str(&format!("{}}}\n", pad));
            } else {
                self.out.push_str(&format!("{}{} = true;\n", pad, matched));
                self.emit_stmts(body, indent);
            }
            return;
        };

        match pat {
            CheckedPattern::Wildcard => {
                self.emit_rs_pattern_queue(rest, matched, guard, body, indent);
            }
            CheckedPattern::Bind { name, ty } => {
                if name != "_" {
                    let rhs = if ty.is_copy_in_rust() {
                        format!("*({})", target_ref)
                    } else {
                        format!("({}).clone()", target_ref)
                    };
                    self.out
                        .push_str(&format!("{}let {} = {};\n", pad, rs_ident(name), rhs));
                }
                self.emit_rs_pattern_queue(rest, matched, guard, body, indent);
            }
            CheckedPattern::IntLit(v) => {
                self.out
                    .push_str(&format!("{}if *({}) == {}i64 {{\n", pad, target_ref, v));
                self.emit_rs_pattern_queue(rest, matched, guard, body, indent + 1);
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedPattern::DecimalLit(v) => {
                self.out.push_str(&format!(
                    "{}if *({}) == {}f64 {{\n",
                    pad,
                    target_ref,
                    format_float(*v)
                ));
                self.emit_rs_pattern_queue(rest, matched, guard, body, indent + 1);
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedPattern::BoolLit(b) => {
                self.out.push_str(&format!(
                    "{}if *({}) == {} {{\n",
                    pad,
                    target_ref,
                    if *b { "true" } else { "false" }
                ));
                self.emit_rs_pattern_queue(rest, matched, guard, body, indent + 1);
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedPattern::StringLit(s) => {
                self.out.push_str(&format!(
                    "{}if ({}).as_str() == {} {{\n",
                    pad,
                    target_ref,
                    escape_string_literal(s)
                ));
                self.emit_rs_pattern_queue(rest, matched, guard, body, indent + 1);
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedPattern::None => {
                self.out
                    .push_str(&format!("{}if ({}).is_none() {{\n", pad, target_ref));
                self.emit_rs_pattern_queue(rest, matched, guard, body, indent + 1);
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedPattern::Some(inner) => {
                let pv = self.fresh_tmp("p");
                self.out.push_str(&format!(
                    "{}if let Some(ref {}) = *({}) {{\n",
                    pad, pv, target_ref
                ));
                let mut next_q = vec![((**inner).clone(), pv)];
                next_q.extend_from_slice(rest);
                self.emit_rs_pattern_queue(&next_q, matched, guard, body, indent + 1);
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedPattern::Ok(inner) => {
                let pv = self.fresh_tmp("p");
                self.out.push_str(&format!(
                    "{}if let Ok(ref {}) = *({}) {{\n",
                    pad, pv, target_ref
                ));
                let mut next_q = vec![((**inner).clone(), pv)];
                next_q.extend_from_slice(rest);
                self.emit_rs_pattern_queue(&next_q, matched, guard, body, indent + 1);
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedPattern::Error(inner) => {
                let pv = self.fresh_tmp("p");
                self.out.push_str(&format!(
                    "{}if let Err(ref {}) = *({}) {{\n",
                    pad, pv, target_ref
                ));
                let mut next_q = vec![((**inner).clone(), pv)];
                next_q.extend_from_slice(rest);
                self.emit_rs_pattern_queue(&next_q, matched, guard, body, indent + 1);
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedPattern::Variant {
                module_id,
                choice_name,
                variant_name,
                fields,
            } => {
                let enum_path = self.qualified_type_path(*module_id, choice_name);
                let pv_name = to_pascal_case(variant_name);
                let mut next_q = Vec::with_capacity(fields.len() + rest.len());
                if fields.is_empty() {
                    self.out.push_str(&format!(
                        "{}if let {}::{} = *({}) {{\n",
                        pad, enum_path, pv_name, target_ref
                    ));
                } else {
                    let mut bindings = Vec::new();
                    for (fname, _, fpat) in fields {
                        if matches!(fpat, CheckedPattern::Wildcard) {
                            continue;
                        }
                        let fv = self.fresh_tmp("p");
                        bindings.push(format!("{}: ref {}", rs_ident(fname), fv));
                        next_q.push((fpat.clone(), fv));
                    }
                    let field_pat = if bindings.is_empty() {
                        "..".to_string()
                    } else if bindings.len() < fields.len() {
                        format!("{}, ..", bindings.join(", "))
                    } else {
                        bindings.join(", ")
                    };
                    self.out.push_str(&format!(
                        "{}if let {}::{} {{ {} }} = *({}) {{\n",
                        pad, enum_path, pv_name, field_pat, target_ref
                    ));
                }
                next_q.extend_from_slice(rest);
                self.emit_rs_pattern_queue(&next_q, matched, guard, body, indent + 1);
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedPattern::Record { fields, .. } => {
                let mut next_q = Vec::with_capacity(fields.len() + rest.len());
                for (fname, _, fpat) in fields {
                    if matches!(fpat, CheckedPattern::Wildcard) {
                        continue;
                    }
                    let fv = self.fresh_tmp("p");
                    self.out.push_str(&format!(
                        "{}let {} = &({}).{};\n",
                        pad,
                        fv,
                        target_ref,
                        rs_ident(fname)
                    ));
                    next_q.push((fpat.clone(), fv));
                }
                next_q.extend_from_slice(rest);
                self.emit_rs_pattern_queue(&next_q, matched, guard, body, indent);
            }
            CheckedPattern::List {
                elements,
                rest: rest_bind,
                ..
            } => {
                let cmp = if rest_bind.is_some() { ">=" } else { "==" };
                self.out.push_str(&format!(
                    "{}if ({}).len() {} {} {{\n",
                    pad,
                    target_ref,
                    cmp,
                    elements.len()
                ));
                let mut next_q = Vec::with_capacity(elements.len() + rest.len());
                for (i, epat) in elements.iter().enumerate() {
                    if matches!(epat, CheckedPattern::Wildcard) {
                        continue;
                    }
                    let ev = self.fresh_tmp("p");
                    self.out.push_str(&format!(
                        "{}    let {} = &({})[{}];\n",
                        pad, ev, target_ref, i
                    ));
                    next_q.push((epat.clone(), ev));
                }
                if let Some(rname) = rest_bind
                    && rname != "_"
                {
                    self.out.push_str(&format!(
                        "{}    let {} = ({})[{}..].to_vec();\n",
                        pad,
                        rs_ident(rname),
                        target_ref,
                        elements.len()
                    ));
                }
                next_q.extend_from_slice(rest);
                self.emit_rs_pattern_queue(&next_q, matched, guard, body, indent + 1);
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedPattern::Or(alts) => {
                for alt in alts {
                    let mut next_q = vec![(alt.clone(), target_ref.clone())];
                    next_q.extend_from_slice(rest);
                    self.emit_rs_pattern_queue(&next_q, matched, guard, body, indent);
                }
            }
        }
    }

    fn emit_expr(&mut self, expr: &CheckedExpr) -> String {
        match &expr.kind {
            CheckedExprKind::IntLit(v) => format!("{}_i64", v),
            CheckedExprKind::DecimalLit(v) => format!("{}_f64", format_float(*v)),
            CheckedExprKind::BoolLit(v) => if *v { "true" } else { "false" }.to_string(),
            CheckedExprKind::StringLit(s) => format!("{}.to_string()", escape_string_literal(s)),
            CheckedExprKind::InterpolatedString(parts) => {
                let mut fmt_str = String::new();
                let mut fmt_args = Vec::new();
                for p in parts {
                    match p {
                        CheckedStringPart::Literal(lit) => {
                            for ch in lit.chars() {
                                match ch {
                                    '{' => fmt_str.push_str("{{"),
                                    '}' => fmt_str.push_str("}}"),
                                    c => fmt_str.push(c),
                                }
                            }
                        }
                        CheckedStringPart::Expr(e) => {
                            fmt_str.push_str("{}");
                            fmt_args.push(self.emit_expr(e));
                        }
                    }
                }
                if fmt_args.is_empty() {
                    format!(
                        "{}.to_string()",
                        escape_string_literal(&fmt_str.replace("{{", "{").replace("}}", "}"))
                    )
                } else {
                    format!(
                        "format!({}, {})",
                        escape_string_literal(&fmt_str),
                        fmt_args.join(", ")
                    )
                }
            }
            CheckedExprKind::LocalVar(name) => {
                let r = rs_ident(name);
                if name == crate::ast::QUERY_ROW {
                    return r;
                }
                let remaining = self
                    .use_counts
                    .get_mut(name)
                    .map(|c| {
                        *c = c.saturating_sub(1);
                        *c
                    })
                    .unwrap_or(1);
                if expr.ty.is_copy_in_rust()
                    || self.type_contains_external(&expr.ty)
                    || (self.loop_depth == 0 && remaining == 0)
                {
                    r
                } else {
                    format!("{}.clone()", r)
                }
            }
            CheckedExprKind::SelfField(name) => format!("self.{}", rs_ident(name)),
            CheckedExprKind::ClassRef { name, .. } => to_pascal_case(name),
            CheckedExprKind::ClassMethodCall {
                receiver,
                method_name,
                args,
                ..
            } => {
                let recv = self.emit_expr(receiver);
                let ra: Vec<String> = args.iter().map(|a| self.emit_expr(a)).collect();
                format!("{}.{}({})", recv, rs_ident(method_name), ra.join(", "))
            }
            CheckedExprKind::Await(inner) => {
                if matches!(inner.ty, Type::Host { target: Target::Rust, .. }) {
                    format!("({}).await", self.emit_expr(inner))
                } else {
                    self.emit_expr(inner)
                }
            }
            CheckedExprKind::ObjectLit(_) => "()".to_string(),
            CheckedExprKind::TargetCast {
                expr: inner,
                target_type,
            } => {
                format!("(({}) as {})", self.emit_expr(inner), target_type)
            }
            CheckedExprKind::HostSymbol {
                package,
                original_name,
                is_namespace,
                ..
            } => {
                let crate_ident = if package.starts_with("crate::") {
                    package.clone()
                } else {
                    package.replace('-', "_")
                };
                if *is_namespace {
                    crate_ident
                } else {
                    let sym = original_name.as_deref().unwrap_or("");
                    format!("{}::{}", crate_ident, sym)
                }
            }
            CheckedExprKind::HostMember {
                target_expr,
                member,
                ..
            } => {
                let sep = if is_rust_static_path(target_expr) {
                    "::"
                } else {
                    "."
                };
                format!("{}{}{}", self.emit_expr(target_expr), sep, member)
            }
            CheckedExprKind::HostCall { callee, args, .. } => {
                let c = self.emit_expr(callee);
                let local_sig = resolve_local_rust_callee_sig(callee, self.local_rust_sigs);
                let ra: Vec<String> = args
                    .iter()
                    .enumerate()
                    .map(|(i, a)| {
                        let rendered = self.emit_expr(a);
                        if let Some(sig) = local_sig
                            && let Some(param_ty) = sig.param_types.get(i)
                        {
                            adapt_rust_local_arg(&rendered, &a.ty, param_ty)
                        } else {
                            rendered
                        }
                    })
                    .collect();
                let call = format!("{}({})", c, ra.join(", "));
                let returns_borrowed_str = local_sig.is_some_and(|s| s.returns_borrowed_str);
                if expr.ty == Type::Text || returns_borrowed_str {
                    format!("ClarityIntoText::into_clarity_text({})", call)
                } else if matches!(&expr.ty, Type::Optional(inner) if **inner == Type::Text) {
                    format!("({}).map(ClarityIntoText::into_clarity_text)", call)
                } else {
                    call
                }
            }
            CheckedExprKind::HostNew { callee, args, .. } => {
                let c = self.emit_expr(callee);
                let ra: Vec<String> = args.iter().map(|a| self.emit_expr(a)).collect();
                format!("{}::new({})", c, ra.join(", "))
            }
            CheckedExprKind::FuncRef { module_id, name } => {
                self.qualified_func_path(*module_id, name)
            }
            CheckedExprKind::ExternalFuncRef { module_id, name } => {
                let ext = self
                    .program
                    .external_callable_def(*module_id, name)
                    .expect("external exists");
                let binding = ext.bindings.get(&Target::Rust).expect("rust binding");
                let wrapper = format!("__clarity_ext_{}", name);
                if binding.borrowed_params.iter().any(|b| *b) {
                    let ps: Vec<String> = ext
                        .params
                        .iter()
                        .enumerate()
                        .map(|(i, (_, t))| format!("a{}: {}", i, self.rs_type(t)))
                        .collect();
                    let call_args: Vec<String> = ext
                        .params
                        .iter()
                        .enumerate()
                        .map(|(i, _)| {
                            if binding.borrowed_params.get(i).copied().unwrap_or(false) {
                                format!("&a{}", i)
                            } else {
                                format!("a{}", i)
                            }
                        })
                        .collect();
                    format!("(|{}| {}({}))", ps.join(", "), wrapper, call_args.join(", "))
                } else {
                    wrapper
                }
            }
            CheckedExprKind::NoneLit => {
                format!("None::<{}>", match &expr.ty {
                    Type::Optional(t) => self.rs_type(t),
                    _ => "_".to_string(),
                })
            }
            CheckedExprKind::ListLit(items) => {
                let vals: Vec<String> = items.iter().map(|i| self.emit_expr(i)).collect();
                format!("vec![{}]", vals.join(", "))
            }
            CheckedExprKind::MapLit(entries) => {
                if entries.is_empty() {
                    "BTreeMap::new()".to_string()
                } else {
                    let pairs: Vec<String> = entries
                        .iter()
                        .map(|(k, v)| format!("({}, {})", self.emit_expr(k), self.emit_expr(v)))
                        .collect();
                    format!("BTreeMap::from([{}])", pairs.join(", "))
                }
            }
            CheckedExprKind::RecordLit {
                module_id,
                name,
                fields,
            } => {
                let path = self.qualified_type_path(*module_id, name);
                let fs: Vec<String> = fields
                    .iter()
                    .map(|(n, e)| format!("{}: {}", rs_ident(n), self.emit_expr(e)))
                    .collect();
                format!("{} {{ {} }}", path, fs.join(", "))
            }
            CheckedExprKind::RecordUpdate {
                module_id,
                name,
                base,
                updates,
            } => {
                let path = self.qualified_type_path(*module_id, name);
                let b = self.emit_expr(base);
                let us: Vec<String> = updates
                    .iter()
                    .map(|(n, e)| format!("{}: {}", rs_ident(n), self.emit_expr(e)))
                    .collect();
                format!("{} {{ {}, ..{} }}", path, us.join(", "), b)
            }
            CheckedExprKind::ChoiceUnit {
                module_id,
                choice_name,
                variant_name,
            } => {
                let path = self.qualified_type_path(*module_id, choice_name);
                format!("{}::{}", path, to_pascal_case(variant_name))
            }
            CheckedExprKind::ChoiceConstruct {
                module_id,
                choice_name,
                variant_name,
                args,
            } => {
                let path = self.qualified_type_path(*module_id, choice_name);
                let fs: Vec<String> = args
                    .iter()
                    .map(|(n, e)| format!("{}: {}", rs_ident(n), self.emit_expr(e)))
                    .collect();
                format!("{}::{} {{ {} }}", path, to_pascal_case(variant_name), fs.join(", "))
            }
            CheckedExprKind::FieldAccess { target, field } => {
                let t = self.emit_expr(target);
                if expr.ty.is_copy_in_rust() || matches!(expr.ty, Type::External { .. }) {
                    format!("{}.{}", t, rs_ident(field))
                } else {
                    format!("{}.{}.clone()", t, rs_ident(field))
                }
            }
            CheckedExprKind::CapabilityCall {
                capability,
                method,
                args,
                ..
            } => {
                let ra: Vec<String> = args.iter().map(|a| self.emit_expr(a)).collect();
                format!(
                    "(__cap_{}.{})({})",
                    capability.to_ascii_lowercase(),
                    rs_ident(method),
                    ra.join(", ")
                )
            }
            CheckedExprKind::Call { callee, args } => match callee {
                CallTarget::ModuleFunc { module_id, name } => {
                    let fname = self.qualified_func_path(*module_id, name);
                    let mut ra: Vec<String> = args.iter().map(|a| self.emit_expr(a)).collect();
                    if let Some(target_fn) = self.program.modules[*module_id]
                        .functions
                        .iter()
                        .find(|f| f.name == *name)
                    {
                        for (cap_name, _) in &target_fn.runtime_caps {
                            ra.push(format!("__cap_{}", cap_name.to_ascii_lowercase()));
                        }
                    }
                    format!("{}({})", fname, ra.join(", "))
                }
                CallTarget::External { module_id, name } => {
                    let borrowed_flags = self
                        .program
                        .external_callable_def(*module_id, name)
                        .and_then(|d| d.bindings.get(&Target::Rust))
                        .map(|b| b.borrowed_params.clone())
                        .unwrap_or_default();
                    let ra: Vec<String> = args
                        .iter()
                        .enumerate()
                        .map(|(i, a)| {
                            let borrowed = borrowed_flags.get(i).copied().unwrap_or(false);
                            if borrowed {
                                if let CheckedExprKind::LocalVar(v) = &a.kind {
                                    if let Some(c) = self.use_counts.get_mut(v) {
                                        *c = c.saturating_sub(1);
                                    }
                                    format!("&{}", rs_ident(v))
                                } else {
                                    format!("&({})", self.emit_expr(a))
                                }
                            } else {
                                self.emit_expr(a)
                            }
                        })
                        .collect();
                    format!("__clarity_ext_{}({})", name, ra.join(", "))
                }
                CallTarget::CExtern {
                    library, symbol, ..
                } => {
                    format!(
                        "panic!(\"C FFI {}::{} requires clarity compile\")",
                        library, symbol
                    )
                }
                CallTarget::Indirect(e) => {
                    let f = self.emit_expr(e);
                    let ra: Vec<String> = args.iter().map(|a| self.emit_expr(a)).collect();
                    format!("({})({})", f, ra.join(", "))
                }
                CallTarget::Builtin(b) => {
                    let ra: Vec<String> = args.iter().map(|a| self.emit_expr(a)).collect();
                    match b {
                        BuiltinFunc::Print => format!("println!(\"{{}}\", {})", ra[0]),
                        BuiltinFunc::ReadFile => {
                            format!("std::fs::read_to_string(&({})).unwrap_or_default()", ra[0])
                        }
                        BuiltinFunc::WriteFile => {
                            format!("{{ let _ = std::fs::write(&({}), &({})); }}", ra[0], ra[1])
                        }
                        BuiltinFunc::ClockMs => {
                            "(std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_millis() as i64).unwrap_or(0))".to_string()
                        }
                        BuiltinFunc::ServeHttpOnce => format!(
                            "{{ use std::io::{{Read, Write}}; if let Ok(ln) = std::net::TcpListener::bind(format!(\"127.0.0.1:{{}}\", {})) {{ if let Ok((mut s, _)) = ln.accept() {{ let mut buf = [0u8; 4096]; let _ = s.read(&mut buf); let body = {}; let resp = format!(\"HTTP/1.1 200 OK\\r\\nContent-Length: {{}}\\r\\nConnection: close\\r\\n\\r\\n{{}}\", body.len(), body); s.write_all(resp.as_bytes()).map(|_| resp.len() as i64).unwrap_or(-1) }} else {{ -1 }} }} else {{ -1 }} }}",
                            ra[0], ra[1]
                        ),
                        BuiltinFunc::CReadI64
                        | BuiltinFunc::CWriteI64
                        | BuiltinFunc::CReadF64
                        | BuiltinFunc::CWriteF64
                        | BuiltinFunc::CReadU8
                        | BuiltinFunc::CWriteU8
                        | BuiltinFunc::CReadCStr => {
                            "panic!(\"C memory intrinsics require clarity compile\")".to_string()
                        }
                        BuiltinFunc::ToText => format!("format!(\"{{}}\", {})", ra[0]),
                        BuiltinFunc::JsonEscape => {
                            format!("crate::clarity_runtime::json_escape(&({}))", ra[0])
                        }
                        BuiltinFunc::SqlEscape => {
                            format!("crate::clarity_runtime::sql_escape(&({}))", ra[0])
                        }
                        BuiltinFunc::ParseWhole => {
                            format!("crate::clarity_runtime::parse_whole(&({}))", ra[0])
                        }
                        BuiltinFunc::ParseDecimal => {
                            format!("crate::clarity_runtime::parse_decimal(&({}))", ra[0])
                        }
                        BuiltinFunc::SafeDivide => {
                            format!("crate::clarity_runtime::safe_divide({}, {})", ra[0], ra[1])
                        }
                        BuiltinFunc::Contains => match args[0].ty {
                            Type::Text => format!("({}).contains(&({}))", ra[0], ra[1]),
                            Type::List(_) => format!("({}).contains(&({}))", ra[0], ra[1]),
                            Type::Map(_, _) => format!("({}).contains_key(&({}))", ra[0], ra[1]),
                            _ => "false".to_string(),
                        },
                        BuiltinFunc::KeysOf => {
                            format!("crate::clarity_runtime::keys_of(&({}))", ra[0])
                        }
                        BuiltinFunc::Combine => {
                            format!("crate::clarity_runtime::combine({})", ra[0])
                        }
                        BuiltinFunc::Ok => format!("Ok({})", ra[0]),
                        BuiltinFunc::Error => format!("Err({})", ra[0]),
                        BuiltinFunc::Some => format!("Some({})", ra[0]),
                    }
                }
            },
            CheckedExprKind::Combinator {
                receiver,
                kind,
                arg,
            } => {
                let r = self.emit_expr(receiver);
                let a = self.emit_expr(arg);
                match kind {
                    CombinatorKind::ResultMap | CombinatorKind::OptionMap => {
                        format!("({}).map({})", r, a)
                    }
                    CombinatorKind::ResultAndThen | CombinatorKind::OptionAndThen => {
                        format!("({}).and_then({})", r, a)
                    }
                    CombinatorKind::ResultMapError => format!("({}).map_err({})", r, a),
                    CombinatorKind::ResultOrElse => format!("({}).or_else({})", r, a),
                    CombinatorKind::ResultUnwrapOr | CombinatorKind::OptionUnwrapOr => {
                        format!("({}).unwrap_or({})", r, a)
                    }
                    CombinatorKind::OptionOkOr => format!("({}).ok_or({})", r, a),
                }
            }
            CheckedExprKind::Lambda {
                params,
                ret_ty,
                captures,
                body,
            } => {
                let ps: Vec<String> = params
                    .iter()
                    .map(|(n, t)| format!("{}: {}", rs_ident(n), self.rs_type(t)))
                    .collect();
                let ret_s = self.rs_type(ret_ty);
                let closure_body = match body {
                    CheckedLambdaBody::Expr(e) => {
                        self.loop_depth += 1;
                        let out = self.emit_expr(e);
                        self.loop_depth -= 1;
                        out
                    }
                    CheckedLambdaBody::Block(stmts) => {
                        let saved = std::mem::take(&mut self.out);
                        self.loop_depth += 1;
                        self.emit_stmts(stmts, 2);
                        self.loop_depth -= 1;
                        let code = std::mem::replace(&mut self.out, saved);
                        format!("{{\n{}}}", code)
                    }
                };
                let mut pre_clones = Vec::new();
                for (cname, cty) in captures {
                    if !cty.is_copy_in_rust() && !self.type_contains_external(cty) {
                        let r = rs_ident(cname);
                        pre_clones.push(format!("let {} = {}.clone();", r, r));
                    }
                }
                if pre_clones.is_empty() {
                    format!("(move |{}| -> {} {{ {} }})", ps.join(", "), ret_s, closure_body)
                } else {
                    format!(
                        "{{ {} move |{}| -> {} {{ {} }} }}",
                        pre_clones.join(" "),
                        ps.join(", "),
                        ret_s,
                        closure_body
                    )
                }
            }
            CheckedExprKind::Unary { op, expr: inner } => {
                let v = self.emit_expr(inner);
                match op {
                    UnaryOp::Neg => format!("(-({}))", v),
                    UnaryOp::Not => format!("(!({}))", v),
                }
            }
            CheckedExprKind::Binary { op, left, right } => {
                let l = self.emit_expr(left);
                let r = self.emit_expr(right);
                match op {
                    BinaryOp::Add => format!("({} + {})", l, r),
                    BinaryOp::Sub => format!("({} - {})", l, r),
                    BinaryOp::Mul => format!("({} * {})", l, r),
                    BinaryOp::Div => format!("({} / {})", l, r),
                    BinaryOp::Mod => format!("({} % {})", l, r),
                    BinaryOp::JoinText => format!("format!(\"{{}}{{}}\", {}, {})", l, r),
                    BinaryOp::Eq => format!("({} == {})", l, r),
                    BinaryOp::Neq => format!("({} != {})", l, r),
                    BinaryOp::Lt => format!("({} < {})", l, r),
                    BinaryOp::Gt => format!("({} > {})", l, r),
                    BinaryOp::Lte => format!("({} <= {})", l, r),
                    BinaryOp::Gte => format!("({} >= {})", l, r),
                    BinaryOp::And => format!("({} && {})", l, r),
                    BinaryOp::Or => format!("({} || {})", l, r),
                }
            }
            CheckedExprKind::StateCheck { expr: inner, check } => {
                let v = self.emit_expr(inner);
                match check {
                    StateCheckKind::IsOk => format!("({}).is_ok()", v),
                    StateCheckKind::IsError => format!("({}).is_err()", v),
                    StateCheckKind::IsSome => format!("({}).is_some()", v),
                    StateCheckKind::IsNone => format!("({}).is_none()", v),
                }
            }
            CheckedExprKind::OrFail {
                expr: inner,
                in_generator,
                ..
            } => {
                let inner_expr = if matches!(inner.ty, Type::Host { .. }) {
                    format!("({}).map_err(|e| e.to_string())", self.emit_expr(inner))
                } else {
                    self.emit_expr(inner)
                };
                if *in_generator {
                    format!(
                        "(match {} {{ Ok(__v) => __v, Err(__e) => {{ let _ = __tx.emit(Err(__e)); return; }} }})",
                        inner_expr
                    )
                } else {
                    format!("({})?", inner_expr)
                }
            }
            CheckedExprKind::OrDefault {
                expr: inner,
                fallback,
                ..
            } => {
                let v = self.emit_expr(inner);
                let fb = self.emit_expr(fallback);
                format!("({}).unwrap_or({})", v, fb)
            }
            CheckedExprKind::LengthOf(inner) => {
                let v = self.emit_expr(inner);
                match inner.ty {
                    Type::Text => format!("crate::clarity_runtime::text_len(&({}))", v),
                    _ => format!("(({}).len() as i64)", v),
                }
            }
            CheckedExprKind::ItemAt { index, list } => {
                let l = self.emit_expr(list);
                let i = self.emit_expr(index);
                format!("crate::clarity_runtime::item_at(&({}), {})", l, i)
            }
            CheckedExprKind::ValueAt { key, map } => {
                let m = self.emit_expr(map);
                let k = self.emit_expr(key);
                format!("crate::clarity_runtime::value_at(&({}), &({}))", m, k)
            }
            CheckedExprKind::Between {
                value,
                low,
                high,
                negated,
            } => {
                let v = self.emit_expr(value);
                let l = self.emit_expr(low);
                let h = self.emit_expr(high);
                if *negated {
                    format!("({{ let __b = {}; (__b < ({})) || (__b > ({})) }})", v, l, h)
                } else {
                    format!("({{ let __b = {}; (__b >= ({})) && (__b <= ({})) }})", v, l, h)
                }
            }
            CheckedExprKind::Retry { call, policy } => {
                let mut pre = vec![];
                let action = self.prepare_task(call, &mut pre, policy.retries > 0);
                let args = pre.join(" ");
                let start=policy.timeout.as_ref().map(|(n,_)|format!("let __end=std::time::Instant::now()+std::time::Duration::from_millis({n});")).unwrap_or_default();
                let deadline = policy
                    .timeout
                    .as_ref()
                    .map(|(_, failure)| {
                        format!(
                            "if std::time::Instant::now() >= __end {{break 'attempts {}}}",
                            self.emit_expr(failure)
                        )
                    })
                    .unwrap_or_default();
                if policy.retries == 0 {
                    return format!(
                        "({{ {args} {start} 'attempts: {{ {deadline} let __result={action}; {deadline} __result }} }})"
                    );
                }
                let delay = format!("std::time::Duration::from_millis({})", policy.wait_ms);
                let wait = match (policy.wait_ms, &policy.timeout) {
                    (0, _) => String::new(),
                    (_, Some(_)) => format!(
                        "std::thread::sleep({delay}.min(__end.saturating_duration_since(std::time::Instant::now())));"
                    ),
                    _ => format!("std::thread::sleep({delay});"),
                };
                let retries = policy.retries;
                format!(
                    "({{
                    {args} {start}
                    let mut __attempt=0;
                    'attempts: loop {{
                        {deadline}
                        let __result={action};
                        {deadline}
                        if __result.is_ok() || __attempt >= {retries} {{break __result}}
                        __attempt+=1;
                        {wait}
                    }}
                }})"
                )
            }
            CheckedExprKind::Batch {
                list,
                item,
                call,
                limit,
            } => {
                let source = self.emit_expr(list);
                let v = rs_ident(item);
                self.loop_depth += 1;
                let mut pre = vec![];
                let action = self.prepare_task(call, &mut pre, false);
                self.loop_depth -= 1;
                let args = pre.join(" ");
                format!("({{
                    let mut __out=Vec::new();
                    for __chunk in ({source}).chunks({limit}) {{
                        std::thread::scope(|__scope| {{
                            let mut __jobs=Vec::new();
                            for {v} in __chunk.iter().cloned() {{
                                {args}
                                __jobs.push(__scope.spawn(move || {action}));
                            }}
                            for __job in __jobs {{
                                __out.push(__job.join().unwrap_or_else(|e|std::panic::resume_unwind(e)));
                            }}
                        }});
                    }}
                    __out
                }})")
            }
            CheckedExprKind::Rows {
                list,
                filters,
                order,
                take,
            } => {
                let src = self.emit_expr(list);
                let limit = take
                    .as_ref()
                    .map(|t| format!("({}).max(0) as usize", self.emit_expr(t)))
                    .unwrap_or_else(|| "usize::MAX".into());
                let v = rs_ident(crate::ast::QUERY_ROW);
                let mut iter = format!("({src}).into_iter()");
                self.loop_depth += 1;
                for f in filters {
                    iter.push_str(&format!(
                        ".filter(|__row| {{ let {v}=__row; {} }})",
                        self.emit_expr(f)
                    ));
                }
                self.loop_depth -= 1;
                if let Some((field, desc)) = order {
                    let k = rs_ident(field);
                    let (a, b) = if *desc { ("b", "a") } else { ("a", "b") };
                    format!(
                        "({{
                            let __iter = {iter};
                            let __limit = {limit};
                            if __limit == 0 {{
                                Vec::new()
                            }} else {{
                                let mut __rows = __iter.collect::<Vec<_>>();
                                __rows.sort_by(|a,b| {a}.{k}.partial_cmp(&{b}.{k}).unwrap_or(std::cmp::Ordering::Equal));
                                __rows.truncate(__limit);
                                __rows
                            }}
                        }})"
                    )
                } else {
                    format!("({iter}.take({limit}).collect::<Vec<_>>())")
                }
            }
            CheckedExprKind::Distinct(list) => format!(
                "({{let mut __seen=std::collections::HashSet::new(); ({}).into_iter().filter(|v| __seen.insert(v.clone())).collect::<Vec<_>>()}})",
                self.emit_expr(list)
            ),
            CheckedExprKind::OptionalField {
                target,
                field,
                flatten,
            } => {
                let op = if *flatten { "and_then" } else { "map" };
                format!(
                    "({}).{op}(|v| v.{})",
                    self.emit_expr(target),
                    rs_ident(field)
                )
            }
            CheckedExprKind::Clamp { value, low, high } => format!(
                "({}).max({}).min({})",
                self.emit_expr(value),
                self.emit_expr(low),
                self.emit_expr(high)
            ),
            CheckedExprKind::Round(value) => format!(
                "({{let x={}; let base=x.floor(); if x-base>=0.5 {{base+1.0}} else {{base}}}})",
                self.emit_expr(value)
            ),
            CheckedExprKind::Percent {
                value,
                rate,
                subtract,
            } => {
                let op = if *subtract { "-" } else { "+" };
                format!(
                    "(((({}) as i128 * (100_i128 {op} ({}) as i128) + 50).div_euclid(100)) as i64)",
                    self.emit_expr(value),
                    self.emit_expr(rate)
                )
            }
            CheckedExprKind::LastOf(list) => {
                let l = self.emit_expr(list);
                format!("(({}).last().cloned())", l)
            }
            CheckedExprKind::FilterList {
                item_var,
                list,
                predicate,
                ..
            } => {
                let l = self.emit_expr(list);
                let v = rs_ident(item_var);
                self.loop_depth += 1;
                let p = self.emit_expr(predicate);
                self.loop_depth -= 1;
                format!(
                    "(({}).into_iter().filter(|__item| {{ let {} = __item.clone(); {} }}).collect::<Vec<_>>())",
                    l, v, p
                )
            }
            CheckedExprKind::MapList {
                item_var,
                list,
                transform,
                ..
            } => {
                let l = self.emit_expr(list);
                let v = rs_ident(item_var);
                self.loop_depth += 1;
                let tr = self.emit_expr(transform);
                self.loop_depth -= 1;
                format!(
                    "(({}).into_iter().map(|{}| {{ {} }}).collect::<Vec<_>>())",
                    l, v, tr
                )
            }
            CheckedExprKind::SumOf { list, is_float, .. } => {
                let l = self.emit_expr(list);
                let rty = if *is_float { "f64" } else { "i64" };
                format!("(({}).into_iter().sum::<{}>())", l, rty)
            }
            CheckedExprKind::JoinText { list, sep } => {
                let l = self.emit_expr(list);
                let s = self.emit_expr(sep);
                format!("(({}).join(&({})))", l, s)
            }
            CheckedExprKind::IfExpr {
                condition,
                then_expr,
                else_expr,
            } => {
                let c = self.emit_expr(condition);
                let t = self.emit_expr(then_expr);
                let e = self.emit_expr(else_expr);
                format!("(if {} {{ {} }} else {{ {} }})", c, t, e)
            }
            CheckedExprKind::IfNarrow {
                subject,
                binding,
                is_result,
                guard,
                then_expr,
                else_expr,
            } => {
                let s = self.emit_expr(subject);
                let b = rs_ident(binding);
                let t = self.emit_expr(then_expr);
                let e = self.emit_expr(else_expr);
                let pat = if *is_result {
                    format!("Ok({})", b)
                } else {
                    format!("Some({})", b)
                };
                if let Some(g) = guard {
                    let gs = self.emit_expr(g);
                    format!(
                        "(match {} {{ {} if ({}) => {{ {} }}, _ => {{ {} }} }})",
                        s, pat, gs, t, e
                    )
                } else {
                    format!("(match {} {{ {} => {{ {} }}, _ => {{ {} }} }})", s, pat, t, e)
                }
            }
            CheckedExprKind::Resume(arg) => {
                let a = self.emit_expr(arg);
                format!("(__resume)({})", a)
            }
            CheckedExprKind::Handle {
                capabilities,
                bindings,
                body,
            } => {
                let handled_caps: std::collections::BTreeSet<String> =
                    capabilities.iter().cloned().collect();
                let res_ty = if expr.ty == Type::Nothing {
                    "()".to_string()
                } else {
                    self.rs_type(&expr.ty)
                };
                let mut code = String::from("{\n");
                for binding in bindings {
                    if binding.handlers.is_empty() {
                        continue;
                    }
                    let cap_mod_id = binding.module_id.unwrap_or(self.module.id);
                    let base_ty = self.qualified_type_path(cap_mod_id, &binding.capability);
                    let cap_lower = binding.capability.to_ascii_lowercase();
                    let cap_def = binding.module_id.and_then(|mid| {
                        self.program.modules[mid]
                            .capabilities
                            .iter()
                            .find(|c| c.name == binding.capability)
                    });
                    let mut field_inits = Vec::new();
                    for h in &binding.handlers {
                        let op_ret = cap_def
                            .and_then(|c| c.methods.iter().find(|m| m.name == h.name))
                            .map(|m| m.return_type.clone())
                            .unwrap_or(Type::Unknown);
                        let mut ps: Vec<String> = h
                            .params
                            .iter()
                            .map(|(n, t)| format!("{}: {}", rs_ident(n), self.rs_type(t)))
                            .collect();
                        if op_ret == Type::Nothing {
                            ps.push(format!("__resume: &dyn Fn() -> {}", res_ty));
                        } else {
                            ps.push(format!(
                                "__resume: &dyn Fn({}) -> {}",
                                self.rs_type(&op_ret),
                                res_ty
                            ));
                        }
                        let hvar = format!("__h_{}_{}", cap_lower, rs_ident(&h.name));
                        let saved_out = std::mem::take(&mut self.out);
                        self.loop_depth += 1;
                        self.emit_stmts(&h.body, 2);
                        self.loop_depth -= 1;
                        let hbody_str = std::mem::replace(&mut self.out, saved_out);
                        code.push_str(&format!(
                            "    let {} = |{}| -> {} {{\n        let _ = __resume;\n{}    }};\n",
                            hvar,
                            ps.join(", "),
                            res_ty,
                            hbody_str
                        ));
                        field_inits.push(format!("{}: &{}", rs_ident(&h.name), hvar));
                    }
                    code.push_str(&format!(
                        "    let __cap_{}_val = {}__EffectHandler {{ {} }};\n",
                        cap_lower,
                        base_ty,
                        field_inits.join(", ")
                    ));
                    code.push_str(&format!(
                        "    let __cap_{} = &__cap_{}_val;\n",
                        cap_lower, cap_lower
                    ));
                }
                let id_k = if expr.ty == Type::Nothing {
                    "&|| ()".to_string()
                } else {
                    format!("&|__v: {}| __v", res_ty)
                };
                self.loop_depth += 1;
                let body_cps = self.emit_cps_stmts_rs(
                    body,
                    &handled_caps,
                    &id_k,
                    expr.ty == Type::Nothing,
                    true,
                );
                self.loop_depth -= 1;
                code.push_str(&format!("    {}\n}}", body_cps));
                code
            }
        }
    }

    fn emit_cps_stmts_rs(
        &mut self,
        stmts: &[CheckedStmt],
        handled_caps: &std::collections::BTreeSet<String>,
        k_expr: &str,
        ret_is_void: bool,
        allow_tail_expr: bool,
    ) -> String {
        if stmts.is_empty() {
            return if ret_is_void {
                format!("({})()", k_expr)
            } else {
                "unreachable!()".to_string()
            };
        }
        let first = &stmts[0];
        let rest = &stmts[1..];
        match &first.kind {
            CheckedStmtKind::Return(Some(e)) => self.emit_cps_expr_rs(e, handled_caps, &|_, v| {
                format!("({})({})", k_expr, v)
            }),
            CheckedStmtKind::Return(None) => format!("({})()", k_expr),
            CheckedStmtKind::Let {
                name,
                mutable,
                value,
                ..
            } => {
                let mut_kw = if *mutable { "mut " } else { "" };
                let ident = rs_ident(name);
                self.emit_cps_expr_rs(value, handled_caps, &|this, v| {
                    let tail =
                        this.emit_cps_stmts_rs(rest, handled_caps, k_expr, ret_is_void, allow_tail_expr);
                    format!("{{ let {}{} = {}; {} }}", mut_kw, ident, v, tail)
                })
            }
            CheckedStmtKind::Set { name, value } => {
                let ident = rs_ident(name);
                self.emit_cps_expr_rs(value, handled_caps, &|this, v| {
                    let tail =
                        this.emit_cps_stmts_rs(rest, handled_caps, k_expr, ret_is_void, allow_tail_expr);
                    format!("{{ {} = {}; {} }}", ident, v, tail)
                })
            }
            CheckedStmtKind::If {
                condition,
                then_stmts,
                else_stmts,
            } => self.emit_cps_expr_rs(condition, handled_caps, &|this, c| {
                if rest.is_empty() {
                    let t = this.emit_cps_stmts_rs(
                        then_stmts,
                        handled_caps,
                        k_expr,
                        ret_is_void,
                        allow_tail_expr,
                    );
                    if let Some(es) = else_stmts {
                        let e = this.emit_cps_stmts_rs(
                            es,
                            handled_caps,
                            k_expr,
                            ret_is_void,
                            allow_tail_expr,
                        );
                        format!("if {} {{ {} }} else {{ {} }}", c, t, e)
                    } else {
                        format!("if {} {{ {} }} else {{ unreachable!() }}", c, t)
                    }
                } else {
                    let join = this.fresh_tmp("join");
                    let tail = this.emit_cps_stmts_rs(
                        rest,
                        handled_caps,
                        k_expr,
                        ret_is_void,
                        allow_tail_expr,
                    );
                    let t_cont = if crate::codegen::stmts_always_return(then_stmts) {
                        this.emit_cps_stmts_rs(then_stmts, handled_caps, k_expr, ret_is_void, false)
                    } else {
                        this.emit_cps_branch_with_join_rs(then_stmts, handled_caps, k_expr, &join)
                    };
                    let e_cont = if let Some(es) = else_stmts {
                        if crate::codegen::stmts_always_return(es) {
                            this.emit_cps_stmts_rs(es, handled_caps, k_expr, ret_is_void, false)
                        } else {
                            this.emit_cps_branch_with_join_rs(es, handled_caps, k_expr, &join)
                        }
                    } else {
                        format!("{}()", join)
                    };
                    format!(
                        "{{ let {} = || {{ {} }}; if {} {{ {} }} else {{ {} }} }}",
                        join, tail, c, t_cont, e_cont
                    )
                }
            }),
            CheckedStmtKind::Expr(e) if rest.is_empty() && allow_tail_expr && !ret_is_void => {
                self.emit_cps_expr_rs(e, handled_caps, &|_, v| {
                    format!("({})({})", k_expr, v)
                })
            }
            CheckedStmtKind::Expr(e)
            | CheckedStmtKind::Discard(e)
            | CheckedStmtKind::Consume(e) => {
                self.emit_cps_expr_rs(e, handled_caps, &|this, v| {
                    let tail =
                        this.emit_cps_stmts_rs(rest, handled_caps, k_expr, ret_is_void, allow_tail_expr);
                    format!("{{ let _ = {}; {} }}", v, tail)
                })
            }
            _ => {
                let saved_out = std::mem::take(&mut self.out);
                self.emit_stmt(first, 0);
                let stmt_str = std::mem::replace(&mut self.out, saved_out);
                let tail =
                    self.emit_cps_stmts_rs(rest, handled_caps, k_expr, ret_is_void, allow_tail_expr);
                format!("{{ {} {} }}", stmt_str.trim(), tail)
            }
        }
    }

    fn emit_cps_branch_with_join_rs(
        &mut self,
        stmts: &[CheckedStmt],
        handled_caps: &std::collections::BTreeSet<String>,
        k_expr: &str,
        join_fn: &str,
    ) -> String {
        if stmts.is_empty() {
            return format!("{}()", join_fn);
        }
        let first = &stmts[0];
        let rest = &stmts[1..];
        match &first.kind {
            CheckedStmtKind::Return(Some(e)) => self.emit_cps_expr_rs(e, handled_caps, &|_, v| {
                format!("({})({})", k_expr, v)
            }),
            CheckedStmtKind::Return(None) => format!("({})()", k_expr),
            CheckedStmtKind::Let {
                name,
                mutable,
                value,
                ..
            } => {
                let mut_kw = if *mutable { "mut " } else { "" };
                let ident = rs_ident(name);
                self.emit_cps_expr_rs(value, handled_caps, &|this, v| {
                    let tail = this.emit_cps_branch_with_join_rs(rest, handled_caps, k_expr, join_fn);
                    format!("{{ let {}{} = {}; {} }}", mut_kw, ident, v, tail)
                })
            }
            CheckedStmtKind::Set { name, value } => {
                let ident = rs_ident(name);
                self.emit_cps_expr_rs(value, handled_caps, &|this, v| {
                    let tail = this.emit_cps_branch_with_join_rs(rest, handled_caps, k_expr, join_fn);
                    format!("{{ {} = {}; {} }}", ident, v, tail)
                })
            }
            CheckedStmtKind::Expr(e)
            | CheckedStmtKind::Discard(e)
            | CheckedStmtKind::Consume(e) => {
                self.emit_cps_expr_rs(e, handled_caps, &|this, v| {
                    let tail = this.emit_cps_branch_with_join_rs(rest, handled_caps, k_expr, join_fn);
                    format!("{{ let _ = {}; {} }}", v, tail)
                })
            }
            _ => {
                let saved_out = std::mem::take(&mut self.out);
                self.emit_stmt(first, 0);
                let stmt_str = std::mem::replace(&mut self.out, saved_out);
                let tail = self.emit_cps_branch_with_join_rs(rest, handled_caps, k_expr, join_fn);
                format!("{{ {} {} }}", stmt_str.trim(), tail)
            }
        }
    }

    fn emit_cps_expr_rs(
        &mut self,
        expr: &CheckedExpr,
        handled_caps: &std::collections::BTreeSet<String>,
        cont: &dyn Fn(&mut Self, String) -> String,
    ) -> String {
        if !crate::codegen::expr_needs_cps(self.program, expr, handled_caps) {
            let v = self.emit_expr(expr);
            return cont(self, v);
        }
        match &expr.kind {
            CheckedExprKind::CapabilityCall {
                capability,
                method,
                args,
                ..
            } => {
                let cap_lower = capability.to_ascii_lowercase();
                let mname = rs_ident(method);
                let res_var = self.fresh_tmp("eff");
                let res_ty = self.rs_type(&expr.ty);
                let is_void = expr.ty == Type::Nothing;
                self.emit_cps_args_rs(args, handled_caps, Vec::new(), &|this, mut vals| {
                    let cont_body = cont(this, res_var.clone());
                    let k_cb = if is_void {
                        format!("&|| {{ {} }}", cont_body)
                    } else {
                        format!("&|{}: {}| {{ {} }}", res_var, res_ty, cont_body)
                    };
                    vals.push(k_cb);
                    format!("(__cap_{}.{})({})", cap_lower, mname, vals.join(", "))
                })
            }
            CheckedExprKind::Call {
                callee: CallTarget::ModuleFunc { module_id, name },
                args,
            } => {
                let fname = self.qualified_func_path(*module_id, name);
                let runtime_caps: Vec<String> = self.program.modules[*module_id]
                    .functions
                    .iter()
                    .find(|f| f.name == *name)
                    .map(|f| f.runtime_caps.iter().map(|(c, _)| c.clone()).collect())
                    .unwrap_or_default();
                let res_var = self.fresh_tmp("eff");
                let res_ty = self.rs_type(&expr.ty);
                let is_void = expr.ty == Type::Nothing;
                self.emit_cps_args_rs(args, handled_caps, Vec::new(), &|this, mut vals| {
                    for c in &runtime_caps {
                        vals.push(format!("__cap_{}", c.to_ascii_lowercase()));
                    }
                    let cont_body = cont(this, res_var.clone());
                    let k_cb = if is_void {
                        format!("&|| {{ {} }}", cont_body)
                    } else {
                        format!("&|{}: {}| {{ {} }}", res_var, res_ty, cont_body)
                    };
                    vals.push(k_cb);
                    format!("{}__cps({})", fname, vals.join(", "))
                })
            }
            CheckedExprKind::Binary { op, left, right } => {
                let op = *op;
                self.emit_cps_expr_rs(left, handled_caps, &|this, lhs| match op {
                    BinaryOp::And => {
                        let r_code = this.emit_cps_expr_rs(right, handled_caps, cont);
                        let f_code = cont(this, "false".to_string());
                        format!("if {} {{ {} }} else {{ {} }}", lhs, r_code, f_code)
                    }
                    BinaryOp::Or => {
                        let t_code = cont(this, "true".to_string());
                        let r_code = this.emit_cps_expr_rs(right, handled_caps, cont);
                        format!("if {} {{ {} }} else {{ {} }}", lhs, t_code, r_code)
                    }
                    _ => this.emit_cps_expr_rs(right, handled_caps, &|this2, rhs| {
                        let combined = match op {
                            BinaryOp::Add => format!("({} + {})", lhs, rhs),
                            BinaryOp::JoinText => format!("format!(\"{{}}{{}}\", {}, {})", lhs, rhs),
                            BinaryOp::Sub => format!("({} - {})", lhs, rhs),
                            BinaryOp::Mul => format!("({} * {})", lhs, rhs),
                            BinaryOp::Div => format!("({} / {})", lhs, rhs),
                            BinaryOp::Mod => format!("({} % {})", lhs, rhs),
                            BinaryOp::Eq => format!("({} == {})", lhs, rhs),
                            BinaryOp::Neq => format!("({} != {})", lhs, rhs),
                            BinaryOp::Lt => format!("({} < {})", lhs, rhs),
                            BinaryOp::Lte => format!("({} <= {})", lhs, rhs),
                            BinaryOp::Gt => format!("({} > {})", lhs, rhs),
                            BinaryOp::Gte => format!("({} >= {})", lhs, rhs),
                            BinaryOp::And | BinaryOp::Or => unreachable!(),
                        };
                        cont(this2, combined)
                    }),
                })
            }
            CheckedExprKind::Unary { op, expr: inner } => {
                let op = *op;
                self.emit_cps_expr_rs(inner, handled_caps, &|this, v| {
                    let combined = match op {
                        UnaryOp::Neg => format!("(-({}))", v),
                        UnaryOp::Not => format!("(!({}))", v),
                    };
                    cont(this, combined)
                })
            }
            CheckedExprKind::IfExpr {
                condition,
                then_expr,
                else_expr,
            } => self.emit_cps_expr_rs(condition, handled_caps, &|this, cond| {
                let t = this.emit_cps_expr_rs(then_expr, handled_caps, cont);
                let e = this.emit_cps_expr_rs(else_expr, handled_caps, cont);
                format!("if {} {{ {} }} else {{ {} }}", cond, t, e)
            }),
            _ => {
                let v = self.emit_expr(expr);
                cont(self, v)
            }
        }
    }

    fn emit_cps_args_rs(
        &mut self,
        args: &[CheckedExpr],
        handled_caps: &std::collections::BTreeSet<String>,
        acc: Vec<String>,
        cont: &dyn Fn(&mut Self, Vec<String>) -> String,
    ) -> String {
        if args.is_empty() {
            return cont(self, acc);
        }
        let first = &args[0];
        let rest = &args[1..];
        self.emit_cps_expr_rs(first, handled_caps, &|this, v| {
            let mut next = acc.clone();
            next.push(v);
            this.emit_cps_args_rs(rest, handled_caps, next, cont)
        })
    }
}

fn count_var_uses_in_stmts(stmts: &[CheckedStmt], counts: &mut HashMap<String, usize>) {
    for stmt in stmts {
        match &stmt.kind {
            CheckedStmtKind::Let { value, .. }
            | CheckedStmtKind::Set { value, .. }
            | CheckedStmtKind::Always(value)
            | CheckedStmtKind::Prove(value)
            | CheckedStmtKind::Discard(value)
            | CheckedStmtKind::Consume(value)
            | CheckedStmtKind::Expr(value) => count_var_uses_in_expr(value, counts),
            CheckedStmtKind::Provide { bindings, body, .. } => {
                for b in bindings {
                    for h in &b.handlers {
                        count_var_uses_in_stmts(&h.body, counts);
                    }
                }
                count_var_uses_in_stmts(body, counts);
            }
            CheckedStmtKind::LetMatch { match_stmt, .. } => {
                count_var_uses_in_stmts(std::slice::from_ref(match_stmt.as_ref()), counts);
            }
            CheckedStmtKind::Together(tasks) => {
                for (_, e) in tasks {
                    count_var_uses_in_expr(e, counts);
                }
            }
            CheckedStmtKind::Race { branches, .. } => {
                for (_, e) in branches {
                    count_var_uses_in_expr(e, counts);
                }
            }
            CheckedStmtKind::LetOrReturn { expr, fallback, .. } => {
                count_var_uses_in_expr(expr, counts);
                count_var_uses_in_expr(fallback, counts);
            }
            CheckedStmtKind::TargetBlock(map) => {
                if let Some(stmts) = map.get(&Target::Rust) {
                    count_var_uses_in_stmts(stmts, counts);
                }
            }
            CheckedStmtKind::Append { value, target, .. } => {
                *counts.entry(target.clone()).or_insert(0) += 1;
                count_var_uses_in_expr(value, counts);
            }
            CheckedStmtKind::Put {
                value, key, target, ..
            } => {
                *counts.entry(target.clone()).or_insert(0) += 1;
                count_var_uses_in_expr(key, counts);
                count_var_uses_in_expr(value, counts);
            }
            CheckedStmtKind::Remove { key, target, .. } => {
                *counts.entry(target.clone()).or_insert(0) += 1;
                count_var_uses_in_expr(key, counts);
            }
            CheckedStmtKind::If {
                condition,
                then_stmts,
                else_stmts,
            } => {
                count_var_uses_in_expr(condition, counts);
                count_var_uses_in_stmts(then_stmts, counts);
                if let Some(es) = else_stmts {
                    count_var_uses_in_stmts(es, counts);
                }
            }
            CheckedStmtKind::ForEachList { list, body, .. } => {
                count_var_uses_in_expr(list, counts);
                count_var_uses_in_stmts(body, counts);
            }
            CheckedStmtKind::ForEachMap { map, body, .. } => {
                count_var_uses_in_expr(map, counts);
                count_var_uses_in_stmts(body, counts);
            }
            CheckedStmtKind::ForRange {
                start, end, body, ..
            } => {
                count_var_uses_in_expr(start, counts);
                count_var_uses_in_expr(end, counts);
                count_var_uses_in_stmts(body, counts);
            }
            CheckedStmtKind::While {
                condition, body, ..
            } => {
                count_var_uses_in_expr(condition, counts);
                count_var_uses_in_stmts(body, counts);
            }
            CheckedStmtKind::Match { subject, arms } => {
                count_var_uses_in_expr(subject, counts);
                for arm in arms {
                    let alt_count = expand_or_patterns(&arm.pattern).len().max(1);
                    for _ in 0..alt_count {
                        if let Some(g) = &arm.guard {
                            count_var_uses_in_expr(g, counts);
                        }
                        count_var_uses_in_stmts(&arm.body, counts);
                    }
                }
            }
            CheckedStmtKind::ForEachAwait { stream, body, .. } => {
                count_var_uses_in_expr(stream, counts);
                count_var_uses_in_stmts(body, counts);
            }
            CheckedStmtKind::Yield(e) | CheckedStmtKind::YieldAll(e) | CheckedStmtKind::Throw(e) => {
                count_var_uses_in_expr(e, counts);
            }
            CheckedStmtKind::Return(Some(e)) => count_var_uses_in_expr(e, counts),
            CheckedStmtKind::Return(None) | CheckedStmtKind::Stop | CheckedStmtKind::Skip => {}
        }
    }
}

fn count_var_uses_in_expr(expr: &CheckedExpr, counts: &mut HashMap<String, usize>) {
    match &expr.kind {
        CheckedExprKind::LocalVar(name) => {
            *counts.entry(name.clone()).or_insert(0) += 1;
        }
        CheckedExprKind::InterpolatedString(parts) => {
            for p in parts {
                if let CheckedStringPart::Expr(e) = p {
                    count_var_uses_in_expr(e, counts);
                }
            }
        }
        CheckedExprKind::ListLit(items) => {
            for i in items {
                count_var_uses_in_expr(i, counts);
            }
        }
        CheckedExprKind::MapLit(entries) => {
            for (k, v) in entries {
                count_var_uses_in_expr(k, counts);
                count_var_uses_in_expr(v, counts);
            }
        }
        CheckedExprKind::RecordLit { fields, .. } => {
            for (_, e) in fields {
                count_var_uses_in_expr(e, counts);
            }
        }
        CheckedExprKind::RecordUpdate { base, updates, .. } => {
            count_var_uses_in_expr(base, counts);
            for (_, e) in updates {
                count_var_uses_in_expr(e, counts);
            }
        }
        CheckedExprKind::ChoiceConstruct { args, .. } => {
            for (_, e) in args {
                count_var_uses_in_expr(e, counts);
            }
        }
        CheckedExprKind::FieldAccess { target, .. }
        | CheckedExprKind::Unary { expr: target, .. }
        | CheckedExprKind::StateCheck { expr: target, .. }
        | CheckedExprKind::OrFail { expr: target, .. }
        | CheckedExprKind::LengthOf(target) => count_var_uses_in_expr(target, counts),
        CheckedExprKind::Call { callee, args } => {
            if let CallTarget::Indirect(e) = callee {
                count_var_uses_in_expr(e, counts);
            }
            for a in args {
                count_var_uses_in_expr(a, counts);
            }
        }
        CheckedExprKind::CapabilityCall { args, .. } => {
            for a in args {
                count_var_uses_in_expr(a, counts);
            }
        }
        CheckedExprKind::ClassMethodCall { receiver, args, .. } => {
            count_var_uses_in_expr(receiver, counts);
            for a in args {
                count_var_uses_in_expr(a, counts);
            }
        }
        CheckedExprKind::Await(inner) | CheckedExprKind::TargetCast { expr: inner, .. } => {
            count_var_uses_in_expr(inner, counts);
        }
        CheckedExprKind::ObjectLit(fields) => {
            for (_, v) in fields {
                count_var_uses_in_expr(v, counts);
            }
        }
        CheckedExprKind::HostMember { target_expr, .. } => {
            count_var_uses_in_expr(target_expr, counts);
        }
        CheckedExprKind::HostCall { callee, args, .. }
        | CheckedExprKind::HostNew { callee, args, .. } => {
            count_var_uses_in_expr(callee, counts);
            for a in args {
                count_var_uses_in_expr(a, counts);
            }
        }
        CheckedExprKind::Combinator { receiver, arg, .. } => {
            count_var_uses_in_expr(receiver, counts);
            count_var_uses_in_expr(arg, counts);
        }
        CheckedExprKind::Lambda { captures, body, .. } => {
            for (cname, _) in captures {
                *counts.entry(cname.clone()).or_insert(0) += 1;
            }
            match body {
                CheckedLambdaBody::Expr(e) => count_var_uses_in_expr(e, counts),
                CheckedLambdaBody::Block(stmts) => count_var_uses_in_stmts(stmts, counts),
            }
        }
        CheckedExprKind::Binary { left, right, .. } => {
            count_var_uses_in_expr(left, counts);
            count_var_uses_in_expr(right, counts);
        }
        CheckedExprKind::OrDefault {
            expr: inner,
            fallback,
            ..
        } => {
            count_var_uses_in_expr(inner, counts);
            count_var_uses_in_expr(fallback, counts);
        }
        CheckedExprKind::ItemAt { index, list } => {
            count_var_uses_in_expr(index, counts);
            count_var_uses_in_expr(list, counts);
        }
        CheckedExprKind::ValueAt { key, map } => {
            count_var_uses_in_expr(key, counts);
            count_var_uses_in_expr(map, counts);
        }
        CheckedExprKind::IfExpr {
            condition,
            then_expr,
            else_expr,
        } => {
            count_var_uses_in_expr(condition, counts);
            count_var_uses_in_expr(then_expr, counts);
            count_var_uses_in_expr(else_expr, counts);
        }

        CheckedExprKind::Retry { call, .. } => count_var_uses_in_expr(call, counts),
        CheckedExprKind::Batch { list, call, .. } => {
            count_var_uses_in_expr(list, counts);
            count_var_uses_in_expr(call, counts);
        }
        CheckedExprKind::Rows {
            list,
            filters,
            take,
            ..
        } => {
            count_var_uses_in_expr(list, counts);
            for f in filters {
                count_var_uses_in_expr(f, counts);
            }
            if let Some(t) = take {
                count_var_uses_in_expr(t, counts);
            }
        }
        CheckedExprKind::Distinct(e)
        | CheckedExprKind::Round(e)
        | CheckedExprKind::OptionalField { target: e, .. } => count_var_uses_in_expr(e, counts),
        CheckedExprKind::Percent { value, rate, .. } => {
            count_var_uses_in_expr(value, counts);
            count_var_uses_in_expr(rate, counts);
        }
        CheckedExprKind::Clamp { value, low, high }
        | CheckedExprKind::Between {
            value, low, high, ..
        } => {
            count_var_uses_in_expr(value, counts);
            count_var_uses_in_expr(low, counts);
            count_var_uses_in_expr(high, counts);
        }
        CheckedExprKind::LastOf(list) | CheckedExprKind::SumOf { list, .. } => {
            count_var_uses_in_expr(list, counts);
        }
        CheckedExprKind::FilterList {
            list, predicate, ..
        } => {
            count_var_uses_in_expr(list, counts);
            count_var_uses_in_expr(predicate, counts);
        }
        CheckedExprKind::MapList {
            list, transform, ..
        } => {
            count_var_uses_in_expr(list, counts);
            count_var_uses_in_expr(transform, counts);
        }
        CheckedExprKind::JoinText { list, sep } => {
            count_var_uses_in_expr(list, counts);
            count_var_uses_in_expr(sep, counts);
        }
        CheckedExprKind::IfNarrow {
            subject,
            guard,
            then_expr,
            else_expr,
            ..
        } => {
            count_var_uses_in_expr(subject, counts);
            if let Some(g) = guard {
                count_var_uses_in_expr(g, counts);
            }
            count_var_uses_in_expr(then_expr, counts);
            count_var_uses_in_expr(else_expr, counts);
        }
        CheckedExprKind::Resume(arg) => {
            count_var_uses_in_expr(arg, counts);
        }
        CheckedExprKind::Handle { bindings, body, .. } => {
            for b in bindings {
                for h in &b.handlers {
                    count_var_uses_in_stmts(&h.body, counts);
                }
            }
            count_var_uses_in_stmts(body, counts);
        }
        CheckedExprKind::IntLit(_)
        | CheckedExprKind::DecimalLit(_)
        | CheckedExprKind::BoolLit(_)
        | CheckedExprKind::StringLit(_)
        | CheckedExprKind::FuncRef { .. }
        | CheckedExprKind::ExternalFuncRef { .. }
        | CheckedExprKind::NoneLit
        | CheckedExprKind::ChoiceUnit { .. }
        | CheckedExprKind::SelfField(_)
        | CheckedExprKind::ClassRef { .. }
        | CheckedExprKind::HostSymbol { .. } => {}
    }
}

fn is_rust_static_path(expr: &CheckedExpr) -> bool {
    match &expr.kind {
        CheckedExprKind::HostSymbol { .. } => true,
        CheckedExprKind::HostMember { target_expr, .. } => is_rust_static_path(target_expr),
        _ => false,
    }
}

fn format_rs_type_params(params: &[String]) -> String {
    if params.is_empty() {
        String::new()
    } else {
        format!("<{}>", params.join(", "))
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
        | "box" | "do" | "final" | "macro" | "override" | "priv" | "try" | "typeof"
        | "unsized" | "virtual" | "yield" | "gen" => format!("r#{}", snake),
        _ => snake,
    }
}

#[derive(Debug, Clone)]
struct LocalRustFnSig {
    param_types: Vec<String>,
    returns_borrowed_str: bool,
}

fn collect_local_rust_fn_sigs(
    native_files: &[crate::project::LocalNativeFile],
) -> HashMap<(String, String), LocalRustFnSig> {
    let mut out = HashMap::new();
    for nf in native_files {
        if nf.target != Target::Rust {
            continue;
        }
        let Some(mod_ident) = &nf.rust_root_mod else {
            continue;
        };
        let pkg_key = format!("crate::{}", mod_ident);
        parse_top_level_rust_pub_fns(&nf.content, &pkg_key, &mut out);
    }
    out
}

fn parse_top_level_rust_pub_fns(
    source: &str,
    pkg_key: &str,
    out: &mut HashMap<(String, String), LocalRustFnSig>,
) {
    let bytes = source.as_bytes();
    let mut i = 0usize;
    let mut brace_depth = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'/') {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'*') {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(bytes.len());
            continue;
        }
        if bytes[i] == b'"' {
            i += 1;
            while i < bytes.len() && bytes[i] != b'"' {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                    continue;
                }
                i += 1;
            }
            i = (i + 1).min(bytes.len());
            continue;
        }
        if bytes[i] == b'{' {
            brace_depth += 1;
            i += 1;
            continue;
        }
        if bytes[i] == b'}' {
            brace_depth = brace_depth.saturating_sub(1);
            i += 1;
            continue;
        }
        if brace_depth == 0
            && (i == 0 || (!bytes[i - 1].is_ascii_alphanumeric() && bytes[i - 1] != b'_'))
            && source[i..].starts_with("pub")
            && bytes.get(i + 3).is_some_and(|b| b.is_ascii_whitespace() || *b == b'(')
        {
            let mut j = i + 3;
            while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            if bytes.get(j) == Some(&b'(') {
                let mut d = 1usize;
                j += 1;
                while j < bytes.len() && d > 0 {
                    if bytes[j] == b'(' {
                        d += 1;
                    } else if bytes[j] == b')' {
                        d -= 1;
                    }
                    j += 1;
                }
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
            }
            if source[j..].starts_with("async")
                && bytes.get(j + 5).is_some_and(|b| b.is_ascii_whitespace())
            {
                j += 5;
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
            }
            if source[j..].starts_with("fn")
                && bytes.get(j + 2).is_some_and(|b| b.is_ascii_whitespace())
            {
                j += 2;
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                let name_start = j;
                while j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
                    j += 1;
                }
                let fn_name = &source[name_start..j];
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if bytes.get(j) == Some(&b'<') {
                    let mut ad = 1usize;
                    j += 1;
                    while j < bytes.len() && ad > 0 {
                        if bytes[j] == b'<' {
                            ad += 1;
                        } else if bytes[j] == b'>' {
                            ad -= 1;
                        }
                        j += 1;
                    }
                    while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                        j += 1;
                    }
                }
                if !fn_name.is_empty() && bytes.get(j) == Some(&b'(') {
                    let params_start = j + 1;
                    let mut pd = 1usize;
                    j += 1;
                    while j < bytes.len() && pd > 0 {
                        if bytes[j] == b'(' {
                            pd += 1;
                        } else if bytes[j] == b')' {
                            pd -= 1;
                        }
                        j += 1;
                    }
                    if pd == 0 {
                        let params_raw = &source[params_start..j - 1];
                        let param_types = split_rust_param_types(params_raw);
                        while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                            j += 1;
                        }
                        let mut returns_borrowed_str = false;
                        if source[j..].starts_with("->") {
                            let ret_start = j + 2;
                            let mut rk = ret_start;
                            while rk < bytes.len() && bytes[rk] != b'{' && bytes[rk] != b';' {
                                rk += 1;
                            }
                            let ret_ty = source[ret_start..rk].trim();
                            if ret_ty == "&str"
                                || (ret_ty.starts_with("&'") && ret_ty.ends_with(" str"))
                            {
                                returns_borrowed_str = true;
                            }
                        }
                        out.insert(
                            (pkg_key.to_string(), fn_name.to_string()),
                            LocalRustFnSig {
                                param_types,
                                returns_borrowed_str,
                            },
                        );
                        i = j;
                        continue;
                    }
                }
            }
        }
        i += 1;
    }
}

fn split_rust_param_types(params_raw: &str) -> Vec<String> {
    let mut parts = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (idx, ch) in params_raw.char_indices() {
        match ch {
            '(' | '[' | '{' | '<' => depth += 1,
            ')' | ']' | '}' | '>' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                parts.push(&params_raw[start..idx]);
                start = idx + 1;
            }
            _ => {}
        }
    }
    if start < params_raw.len() {
        parts.push(&params_raw[start..]);
    }
    let mut tys = Vec::new();
    for p in parts {
        let p = p.trim();
        if p.is_empty() {
            continue;
        }
        if let Some((_, ty)) = p.split_once(':') {
            tys.push(ty.trim().to_string());
        }
    }
    tys
}

fn resolve_local_rust_callee_sig<'a>(
    callee: &CheckedExpr,
    sigs: &'a HashMap<(String, String), LocalRustFnSig>,
) -> Option<&'a LocalRustFnSig> {
    match &callee.kind {
        CheckedExprKind::HostSymbol {
            package,
            original_name: Some(sym),
            is_namespace: false,
            ..
        } if package.starts_with("crate::") => sigs.get(&(package.clone(), sym.clone())),
        CheckedExprKind::HostMember {
            target_expr,
            member,
            ..
        } => {
            if let CheckedExprKind::HostSymbol {
                package,
                is_namespace: true,
                ..
            } = &target_expr.kind
                && package.starts_with("crate::")
            {
                sigs.get(&(package.clone(), member.clone()))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn adapt_rust_local_arg(rendered: &str, arg_ty: &Type, param_ty: &str) -> String {
    let pt = param_ty.trim();
    if pt.starts_with("&mut ") {
        return format!("&mut ({})", rendered);
    }
    if pt.starts_with('&') {
        return format!("&({})", rendered);
    }
    if *arg_ty == Type::Whole
        && matches!(
            pt,
            "i8" | "i16" | "i32" | "i128" | "isize" | "u8" | "u16" | "u32" | "u64" | "u128" | "usize"
        )
    {
        return format!("(({}) as {})", rendered, pt);
    }
    if *arg_ty == Type::Decimal && pt == "f32" {
        return format!("(({}) as f32)", rendered);
    }
    rendered.to_string()
}
