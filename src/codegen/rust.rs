use std::collections::{BTreeMap, HashMap};
use std::path::PathBuf;

use crate::ast::{BinaryOp, ExternalCallableKind, StateCheckKind, Target, UnaryOp};
use crate::codegen::{
    GeneratedFile, GeneratedProject, escape_string_literal, expand_or_patterns, format_float,
    stmts_always_return, to_pascal_case, to_snake_case,
};
use crate::diagnostics::Span;
use crate::types::*;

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
    for (name, spec) in &program.config.rust_dependencies {
        deps.insert(name.clone(), (spec.version.clone(), spec.features.clone()));
    }
    for module in &program.modules {
        for pkg in &module.external_packages {
            if pkg.target == Target::Rust && pkg.package != "std" {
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
"#;

struct RustModuleEmitter<'a> {
    program: &'a CheckedProgram,
    module: &'a CheckedModule,
    is_entry: bool,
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
        match ty {
            Type::External { .. } | Type::Host { .. } | Type::Stream(_) => true,
            Type::List(t) | Type::Optional(t) => self.type_contains_external(t),
            Type::Map(k, v) | Type::Result(k, v) => {
                self.type_contains_external(k) || self.type_contains_external(v)
            }
            Type::Record { module_id, name, type_args } => {
                type_args.iter().any(|t| self.type_contains_external(t))
                    || self
                        .program
                        .record_def(*module_id, name)
                        .is_some_and(|r| r.fields.iter().any(|(_, ft)| self.type_contains_external(ft)))
            }
            Type::Choice { module_id, name, type_args } => {
                type_args.iter().any(|t| self.type_contains_external(t))
                    || self
                        .program
                        .choice_def(*module_id, name)
                        .is_some_and(|c| {
                            c.variants
                                .iter()
                                .any(|v| v.fields.iter().any(|(_, ft)| self.type_contains_external(ft)))
                        })
            }
            _ => false,
        }
    }

    fn emit_module(&mut self) {
        if self.is_entry {
            self.out.push_str("#![forbid(unsafe_code)]\n");
            self.out.push_str(
                "#![allow(unused_variables, unused_parens, dead_code, unused_imports, unused_mut, non_camel_case_types, clippy::all)]\n\n",
            );
            self.out.push_str("pub mod clarity_runtime;\n");
            for (idx, m) in self.program.modules.iter().enumerate() {
                if idx != self.program.entry_module_index {
                    self.out.push_str(&format!("pub mod {};\n", rs_ident(&m.name)));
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

        // Functions
        for func in &self.module.functions {
            self.out.push('\n');
            self.mark_span(func.span);
            let vis = if func.public && !(self.is_entry && func.name == "main") {
                "pub "
            } else {
                ""
            };
            let params = func
                .params
                .iter()
                .map(|(n, t)| format!("{}: {}", rs_ident(n), self.rs_type(t)))
                .collect::<Vec<_>>()
                .join(", ");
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
                    format!("{}({})", binding.target_symbol, arg_names.join(", "))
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
                    .map(|spec| spec.target_type.clone())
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
                value, key, target, ..
            } => {
                let k = self.emit_expr(key);
                let v = self.emit_expr(value);
                self.out.push_str(&format!(
                    "{}{}.insert({}, {});\n",
                    pad,
                    rs_ident(target),
                    k,
                    v
                ));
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
            CheckedStmtKind::While { condition, body } => {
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
            CheckedStmtKind::Discard(e) => {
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
                let crate_ident = package.replace('-', "_");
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
                let ra: Vec<String> = args.iter().map(|a| self.emit_expr(a)).collect();
                let call = format!("{}({})", c, ra.join(", "));
                if expr.ty == Type::Text {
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
            CheckedExprKind::Call { callee, args } => match callee {
                CallTarget::ModuleFunc { module_id, name } => {
                    let fname = self.qualified_func_path(*module_id, name);
                    let ra: Vec<String> = args.iter().map(|a| self.emit_expr(a)).collect();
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
                CallTarget::Indirect(e) => {
                    let f = self.emit_expr(e);
                    let ra: Vec<String> = args.iter().map(|a| self.emit_expr(a)).collect();
                    format!("({})({})", f, ra.join(", "))
                }
                CallTarget::Builtin(b) => {
                    let ra: Vec<String> = args.iter().map(|a| self.emit_expr(a)).collect();
                    match b {
                        BuiltinFunc::Print => format!("println!(\"{{}}\", {})", ra[0]),
                        BuiltinFunc::ToText => format!("format!(\"{{}}\", {})", ra[0]),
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
        }
    }
}

fn count_var_uses_in_stmts(stmts: &[CheckedStmt], counts: &mut HashMap<String, usize>) {
    for stmt in stmts {
        match &stmt.kind {
            CheckedStmtKind::Let { value, .. }
            | CheckedStmtKind::Set { value, .. }
            | CheckedStmtKind::Discard(value)
            | CheckedStmtKind::Expr(value) => count_var_uses_in_expr(value, counts),
            CheckedStmtKind::LetMatch { match_stmt, .. } => {
                count_var_uses_in_stmts(std::slice::from_ref(match_stmt.as_ref()), counts);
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
            CheckedStmtKind::While { condition, body } => {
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
