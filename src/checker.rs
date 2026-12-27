use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::PathBuf;

use crate::ast::*;
use crate::diagnostics::{Diagnostic, Span};
use crate::host_go::GoInspector;
use crate::migrate::naming::{to_clarity_type_name, to_clarity_value_name};
use crate::native_bridge::NativeBridgeArtifact;
use crate::project::{LoadedProject, wasm_opt_in_hint};
use crate::types::*;
use crate::wasm_bridge::{WasmExportedFunc, WasmModuleArtifact};

pub fn check_project(
    project: &LoadedProject,
    active_targets: &[Target],
) -> Result<CheckedProgram, Vec<Diagnostic>> {
    let mut checker = ProjectChecker::new(project, active_targets);
    checker.check()
}

#[derive(Debug, Clone)]
struct ExportedFunctionSig {
    public: bool,
    is_pure: bool,
    is_async: bool,
    is_generator: bool,
    type_params: Vec<String>,
    phrase_slots: Vec<Vec<String>>,
    params: Vec<(String, Type)>,
    ret: Type,
    uses: Vec<String>,
}

#[derive(Debug, Clone)]
struct ClassMethodSig {
    is_async: bool,
    is_generator: bool,
    phrase_slots: Vec<Vec<String>>,
    params: Vec<(String, Type)>,
    ret: Type,
}

#[derive(Debug, Clone)]
struct ClassSig {
    public: bool,
    name: String,
    methods: HashMap<String, ClassMethodSig>,
}

#[derive(Debug, Clone)]
struct ModuleExports {
    aliases: HashMap<String, (bool, Vec<String>, Type, Option<CheckedRefinement>)>,
    records: HashMap<String, (bool, CheckedRecord)>,
    choices: HashMap<String, (bool, CheckedChoice)>,
    classes: HashMap<String, ClassSig>,
    capabilities: HashMap<String, CheckedCapability>,
    functions: HashMap<String, ExportedFunctionSig>,
}

#[derive(Debug, Clone)]
struct LocalBinding {
    ty: Type,
    mutable: bool,
    depth: usize,
    int_bounds: Option<(i64, i64)>,
}

#[derive(Debug, Clone)]
enum ResolvedTypeRef {
    Alias {
        type_params: Vec<String>,
        target: Type,
    },
    Record { module_id: usize, name: String },
    Choice { module_id: usize, name: String },
    Class { module_id: usize, name: String },
    External { module_id: usize, name: String },
}

#[derive(Debug, Clone)]
struct ImportedFunctionRef {
    module_id: usize,
    name: String,
    #[allow(dead_code)]
    is_pure: bool,
    is_async: bool,
    is_generator: bool,
    type_params: Vec<String>,
    phrase_slots: Vec<Vec<String>>,
    params: Vec<(String, Type)>,
    ret: Type,
    inferred_ret: bool,
    uses: Vec<String>,
}

#[derive(Debug, Clone)]
struct InferredSymbolEntry {
    target: Target,
    package: String,
    local_name: String,
    original_name: Option<String>,
    is_namespace: bool,
}

fn is_valid_c_abi_type(
    scope: &ModuleScope,
    ty: &Type,
    allow_void: bool,
    allow_callback: bool,
    depth: usize,
) -> bool {
    match ty {
        Type::Whole | Type::Decimal | Type::Flag | Type::Text | Type::Unknown => true,
        Type::Nothing => allow_void,
        Type::Record {
            name, type_args, ..
        } if type_args.is_empty() && depth < 4 => scope
            .records
            .get(name)
            .is_some_and(|rec| {
                !rec.fields.is_empty()
                    && rec
                        .fields
                        .iter()
                        .all(|(_, fty)| is_valid_c_abi_type(scope, fty, false, false, depth + 1))
            }),
        Type::Function { params, ret } if allow_callback && depth < 4 => {
            params
                .iter()
                .all(|p| is_valid_c_abi_type(scope, p, false, false, depth + 1))
                && is_valid_c_abi_type(scope, ret, true, false, depth + 1)
        }
        _ => false,
    }
}

#[derive(Debug, Clone)]
struct CExternSig {
    library: String,
    symbol: String,
    name: String,
    params: Vec<(String, Type)>,
    c_params: Vec<CAbiType>,
    is_variadic: bool,
    return_type: Type,
    c_return_type: CAbiType,
}

fn c_abi_type_from_type(scope: &ModuleScope, ty: &Type, depth: usize) -> CAbiType {
    if depth > 8 {
        return CAbiType::Ptr;
    }
    match ty {
        Type::Whole => CAbiType::Int,
        Type::Decimal => CAbiType::Float,
        Type::Flag => CAbiType::Bool,
        Type::Text | Type::TemplateLiteral(_) => CAbiType::Str,
        Type::Nothing => CAbiType::Void,
        Type::Record { name, .. } => {
            if let Some(rec) = scope.records.get(name) {
                if let Some(ref abi) = rec.c_field_abi {
                    CAbiType::Struct(abi.clone())
                } else {
                    CAbiType::Struct(
                        rec.fields
                            .iter()
                            .map(|(_, fty)| c_abi_type_from_type(scope, fty, depth + 1))
                            .collect(),
                    )
                }
            } else {
                CAbiType::Ptr
            }
        }
        Type::Function { params, ret } => CAbiType::Callback {
            params: params
                .iter()
                .map(|p| c_abi_type_from_type(scope, p, depth + 1))
                .collect(),
            ret: Box::new(c_abi_type_from_type(scope, ret, depth + 1)),
        },
        _ => CAbiType::Ptr,
    }
}

fn c_abi_type_from_expr(
    scope: &ModuleScope,
    expr: &TypeExpr,
    resolved: &Type,
    depth: usize,
) -> CAbiType {
    if depth > 8 {
        return CAbiType::Ptr;
    }
    match &expr.kind {
        TypeExprKind::Named(name) if matches!(name.as_str(), "Int32" | "CInt") => CAbiType::Int32,
        TypeExprKind::Function { params, ret } => {
            let (r_params, r_ret) = match resolved {
                Type::Function { params: rp, ret: rr } => (rp.as_slice(), rr.as_ref()),
                _ => (&[][..], &Type::Nothing),
            };
            let c_params = params
                .iter()
                .enumerate()
                .map(|(idx, p)| {
                    let rt = r_params.get(idx).unwrap_or(&Type::Whole);
                    c_abi_type_from_expr(scope, p, rt, depth + 1)
                })
                .collect();
            let c_ret = c_abi_type_from_expr(scope, ret, r_ret, depth + 1);
            CAbiType::Callback {
                params: c_params,
                ret: Box::new(c_ret),
            }
        }
        _ => c_abi_type_from_type(scope, resolved, depth),
    }
}

fn c_abi_has_int32(ty: &CAbiType) -> bool {
    match ty {
        CAbiType::Int32 => true,
        CAbiType::Struct(fields) => fields.iter().any(c_abi_has_int32),
        CAbiType::Callback { params, ret } => {
            params.iter().any(c_abi_has_int32) || c_abi_has_int32(ret)
        }
        _ => false,
    }
}

struct ModuleScope {
    types: HashMap<String, ResolvedTypeRef>,
    refinements: HashMap<String, CheckedRefinement>,
    functions: HashMap<String, ImportedFunctionRef>,
    c_externs: HashMap<String, CExternSig>,
    inferred_symbols: HashMap<String, InferredSymbolEntry>,
    inferred_imports: Vec<CheckedInferredImport>,
    external_types: BTreeMap<String, CheckedExternalType>,
    external_decorators: BTreeMap<String, CheckedExternalDecorator>,
    external_callables: BTreeMap<String, CheckedExternalCallable>,
    external_phrase_slots: HashMap<String, Vec<Vec<String>>>,
    records: HashMap<String, CheckedRecord>,
    choices: HashMap<String, CheckedChoice>,
    classes: HashMap<String, ClassSig>,
    capabilities: HashMap<String, (usize, CheckedCapability)>,
    local_imports: Vec<CheckedLocalImport>,
}

struct ProjectChecker<'a> {
    project: &'a LoadedProject,
    active_targets: Vec<Target>,
    go_inspector: GoInspector,
    exports: Vec<ModuleExports>,
    scopes: Vec<ModuleScope>,
    diagnostics: Vec<Diagnostic>,
}

impl<'a> ProjectChecker<'a> {
    fn new(project: &'a LoadedProject, active_targets: &[Target]) -> Self {
        let mut go_inspector = GoInspector::new();
        go_inspector.register_local_module(project.config.go_module.clone());
        for (mod_path, version) in &project.config.go_dependencies {
            go_inspector.register_module(mod_path.clone(), version.clone());
        }
        for nf in &project.local_native_files {
            if nf.target == Target::Go {
                go_inspector.register_local_file(nf.staged_path.clone(), nf.content.clone());
            }
        }
        Self {
            project,
            active_targets: active_targets.to_vec(),
            go_inspector,
            exports: Vec::new(),
            scopes: Vec::new(),
            diagnostics: Vec::new(),
        }
    }

    fn check(&mut self) -> Result<CheckedProgram, Vec<Diagnostic>> {
        // Register declarations and check bodies module by module in topological order
        // so inferred function return types from dependencies are available to downstream modules.
        let mut checked_modules = Vec::with_capacity(self.project.modules.len());
        for mod_idx in 0..self.project.modules.len() {
            let loaded = &self.project.modules[mod_idx];
            if let Some(canonical) = &loaded.node_builtin {
                let (scope, export, checked) =
                    self.build_node_builtin_checked_module(mod_idx, canonical);
                self.scopes.push(scope);
                self.exports.push(export);
                checked_modules.push(checked);
                continue;
            }
            if let Some(wasm) = &loaded.wasm_artifact {
                let (scope, export, checked) = self.build_bridged_checked_module(
                    mod_idx,
                    &wasm.functions,
                    Some(wasm.clone()),
                    None,
                );
                self.scopes.push(scope);
                self.exports.push(export);
                checked_modules.push(checked);
                continue;
            }
            if let Some(native) = &loaded.native_bridge {
                let (scope, export, checked) = self.build_bridged_checked_module(
                    mod_idx,
                    &native.functions,
                    None,
                    Some(native.clone()),
                );
                self.scopes.push(scope);
                self.exports.push(export);
                checked_modules.push(checked);
                continue;
            }

            let diag_checkpoint = self.diagnostics.len();
            let (scope, export) = self.register_module(mod_idx);
            self.scopes.push(scope);
            self.exports.push(export);
            let mut checked = self.check_module_bodies(mod_idx);

            // Tier 1 (native transpiling) always runs first. If a transpiled source module fails
            // static checking, fall back to Tier 2 (Wasm) and/or Tier 3 (Native Bridge) ONLY if
            // this specific package is opted in; otherwise attach a clear hint.
            if self.diagnostics.len() > diag_checkpoint
                && let Some(meta) = &self.project.modules[mod_idx].transpile_meta
            {
                let mut resolved_fallback = false;
                let mut fallback_errors: Vec<String> = Vec::new();

                if meta.allow_wasm {
                    match crate::wasm_bridge::compile_wasm_package(
                        meta.source_target,
                        &meta.package_name,
                        &self.project.modules[mod_idx].path,
                        &self.project.root_dir,
                        &meta.from_dir,
                    ) {
                        Ok(artifact) => {
                            self.diagnostics.truncate(diag_checkpoint);
                            let funcs = artifact.functions.clone();
                            let (w_scope, w_export, w_checked) = self.build_bridged_checked_module(
                                mod_idx,
                                &funcs,
                                Some(artifact),
                                None,
                            );
                            self.scopes[mod_idx] = w_scope;
                            self.exports[mod_idx] = w_export;
                            checked = w_checked;
                            resolved_fallback = true;
                        }
                        Err(wasm_err) => {
                            fallback_errors.push(format!("WebAssembly fallback: {}", wasm_err));
                        }
                    }
                }

                if !resolved_fallback && meta.allow_native {
                    match crate::native_bridge::compile_native_bridge_package(
                        meta.source_target,
                        &meta.package_name,
                        &self.project.modules[mod_idx].path,
                        &self.project.root_dir,
                        &meta.from_dir,
                    ) {
                        Ok(artifact) => {
                            self.diagnostics.truncate(diag_checkpoint);
                            let funcs = artifact.functions.clone();
                            let (n_scope, n_export, n_checked) = self.build_bridged_checked_module(
                                mod_idx,
                                &funcs,
                                None,
                                Some(artifact),
                            );
                            self.scopes[mod_idx] = n_scope;
                            self.exports[mod_idx] = n_export;
                            checked = n_checked;
                            resolved_fallback = true;
                        }
                        Err(native_err) => {
                            fallback_errors.push(format!("Native bridge fallback: {}", native_err));
                        }
                    }
                }

                if !resolved_fallback {
                    if !fallback_errors.is_empty() {
                        self.diagnostics.truncate(diag_checkpoint);
                        self.diagnostics.push(Diagnostic::global(
                            "E202",
                            format!(
                                "Native transpiling failed and opted-in fallback also failed for '{}': {}",
                                meta.package_name,
                                fallback_errors.join("; ")
                            ),
                        ));
                    } else if let Some(first) = self.diagnostics.get_mut(diag_checkpoint)
                        && first.hint.is_none()
                    {
                        first.hint = Some(wasm_opt_in_hint(meta.source_target, &meta.package_name));
                    }
                }
            }

            for f in &checked.functions {
                if let Some(sig) = self.exports[mod_idx].functions.get_mut(&f.name) {
                    sig.ret = f.return_type.clone();
                }
            }
            checked_modules.push(checked);
        }

        if self.diagnostics.is_empty() {
            let program = CheckedProgram {
                config: self.project.config.clone(),
                modules: checked_modules,
                entry_module_index: self.project.entry_module_index,
                local_native_files: self.project.local_native_files.clone(),
            };
            check_program_linearity(&program, &mut self.diagnostics);
            if self.diagnostics.is_empty() {
                Ok(program)
            } else {
                Err(std::mem::take(&mut self.diagnostics))
            }
        } else {
            Err(std::mem::take(&mut self.diagnostics))
        }
    }

    fn build_node_builtin_checked_module(
        &self,
        mod_idx: usize,
        canonical: &str,
    ) -> (ModuleScope, ModuleExports, CheckedModule) {
        let loaded = &self.project.modules[mod_idx];
        let spec = crate::node_compat::node_builtin_spec(canonical, mod_idx)
            .expect("node_builtin canonical spec exists");
        let mut scope_types = HashMap::new();
        let mut scope_records = HashMap::new();
        let mut export_records = HashMap::new();
        let mut checked_records = Vec::with_capacity(spec.records.len());

        for r in spec.records {
            let checked_rec = CheckedRecord {
                public: true,
                is_linear: false,
                name: r.name.clone(),
                type_params: Vec::new(),
                fields: r.fields,
                c_field_abi: None,
                invariants: Vec::new(),
            };
            scope_types.insert(
                r.name.clone(),
                ResolvedTypeRef::Record {
                    module_id: mod_idx,
                    name: r.name.clone(),
                },
            );
            scope_records.insert(r.name.clone(), checked_rec.clone());
            export_records.insert(r.name.clone(), (true, checked_rec.clone()));
            checked_records.push(checked_rec);
        }

        let mut scope_fns = HashMap::new();
        let mut export_fns = HashMap::new();
        let mut checked_fns = Vec::with_capacity(spec.functions.len());

        for f in spec.functions {
            scope_fns.insert(
                f.name.clone(),
                ImportedFunctionRef {
                    module_id: mod_idx,
                    name: f.name.clone(),
                    is_pure: false,
                    is_async: false,
                    is_generator: false,
                    type_params: f.type_params.clone(),
                    phrase_slots: Vec::new(),
                    params: f.params.clone(),
                    ret: f.return_type.clone(),
                    inferred_ret: false,
                    uses: Vec::new(),
                },
            );
            export_fns.insert(
                f.name.clone(),
                ExportedFunctionSig {
                    public: true,
                    is_pure: false,
                    is_async: false,
                    is_generator: false,
                    type_params: f.type_params.clone(),
                    phrase_slots: Vec::new(),
                    params: f.params.clone(),
                    ret: f.return_type.clone(),
                    uses: Vec::new(),
                },
            );
            checked_fns.push(CheckedFunction {
                public: true,
                is_pure: false,
                is_async: false,
                is_generator: false,
                name: f.name,
                type_params: f.type_params,
                param_refinements: vec![None; f.params.len()],
                params: f.params,
                return_type: f.return_type,
                return_refinement: None,
                inferred_return_type: false,
                uses: Vec::new(),
                runtime_caps: Vec::new(),
                requires: Vec::new(),
                ensures: Vec::new(),
                decreases: None,
                budget: None,
                body: CheckedFunctionBody::Portable(Vec::new()),
                span: Span::new(loaded.file, 0, 0),
            });
        }

        let scope = ModuleScope {
            types: scope_types,
            refinements: HashMap::new(),
            functions: scope_fns,
            c_externs: HashMap::new(),
            inferred_symbols: HashMap::new(),
            inferred_imports: Vec::new(),
            external_types: BTreeMap::new(),
            external_decorators: BTreeMap::new(),
            external_callables: BTreeMap::new(),
            external_phrase_slots: HashMap::new(),
            records: scope_records,
            choices: HashMap::new(),
            classes: HashMap::new(),
            capabilities: HashMap::new(),
            local_imports: Vec::new(),
        };
        let exports = ModuleExports {
            aliases: HashMap::new(),
            records: export_records,
            choices: HashMap::new(),
            classes: HashMap::new(),
            capabilities: HashMap::new(),
            functions: export_fns,
        };
        let checked = CheckedModule {
            id: mod_idx,
            name: loaded.module.name.clone(),
            source_path: loaded.path.clone(),
            is_transpiled_source: true,
            wasm_artifact: None,
            native_bridge: None,
            node_builtin: Some(canonical.to_string()),
            local_imports: Vec::new(),
            external_packages: Vec::new(),
            in_place_native_paths: HashMap::new(),
            inferred_imports: Vec::new(),
            external_types: BTreeMap::new(),
            external_decorators: BTreeMap::new(),
            external_callables: BTreeMap::new(),
            type_aliases: Vec::new(),
            records: checked_records,
            choices: Vec::new(),
            classes: Vec::new(),
            capabilities: Vec::new(),
            models: Vec::new(),
            properties: Vec::new(),
            tests: Vec::new(),
            functions: checked_fns,
        };
        (scope, exports, checked)
    }

    fn build_bridged_checked_module(
        &self,
        mod_idx: usize,
        functions: &[WasmExportedFunc],
        wasm_artifact: Option<WasmModuleArtifact>,
        native_bridge: Option<NativeBridgeArtifact>,
    ) -> (ModuleScope, ModuleExports, CheckedModule) {
        let loaded = &self.project.modules[mod_idx];
        let mut scope_fns = HashMap::new();
        let mut export_fns = HashMap::new();
        let mut checked_fns = Vec::with_capacity(functions.len());

        for f in functions {
            let params: Vec<(String, Type)> = f
                .params
                .iter()
                .map(|(n, ty)| (n.clone(), ty.to_clarity_type()))
                .collect();
            let ret = f.return_type.to_clarity_type();
            scope_fns.insert(
                f.clarity_name.clone(),
                ImportedFunctionRef {
                    module_id: mod_idx,
                    name: f.clarity_name.clone(),
                    is_pure: false,
                    is_async: false,
                    is_generator: false,
                    type_params: Vec::new(),
                    phrase_slots: Vec::new(),
                    params: params.clone(),
                    ret: ret.clone(),
                    inferred_ret: false,
                    uses: Vec::new(),
                },
            );
            export_fns.insert(
                f.clarity_name.clone(),
                ExportedFunctionSig {
                    public: true,
                    is_pure: false,
                    is_async: false,
                    is_generator: false,
                    type_params: Vec::new(),
                    phrase_slots: Vec::new(),
                    params: params.clone(),
                    ret: ret.clone(),
                    uses: Vec::new(),
                },
            );
            checked_fns.push(CheckedFunction {
                public: true,
                is_pure: false,
                is_async: false,
                is_generator: false,
                name: f.clarity_name.clone(),
                type_params: Vec::new(),
                param_refinements: vec![None; params.len()],
                params,
                return_type: ret,
                return_refinement: None,
                inferred_return_type: false,
                uses: Vec::new(),
                runtime_caps: Vec::new(),
                requires: Vec::new(),
                ensures: Vec::new(),
                decreases: None,
                budget: None,
                body: CheckedFunctionBody::Portable(Vec::new()),
                span: Span::new(loaded.file, 0, 0),
            });
        }

        let scope = ModuleScope {
            types: HashMap::new(),
            refinements: HashMap::new(),
            functions: scope_fns,
            c_externs: HashMap::new(),
            inferred_symbols: HashMap::new(),
            inferred_imports: Vec::new(),
            external_types: BTreeMap::new(),
            external_decorators: BTreeMap::new(),
            external_callables: BTreeMap::new(),
            external_phrase_slots: HashMap::new(),
            records: HashMap::new(),
            choices: HashMap::new(),
            classes: HashMap::new(),
            capabilities: HashMap::new(),
            local_imports: Vec::new(),
        };
        let exports = ModuleExports {
            aliases: HashMap::new(),
            records: HashMap::new(),
            choices: HashMap::new(),
            classes: HashMap::new(),
            capabilities: HashMap::new(),
            functions: export_fns,
        };
        let checked = CheckedModule {
            id: mod_idx,
            name: loaded.module.name.clone(),
            source_path: loaded.path.clone(),
            is_transpiled_source: true,
            wasm_artifact,
            native_bridge,
            node_builtin: None,
            local_imports: Vec::new(),
            external_packages: Vec::new(),
            in_place_native_paths: HashMap::new(),
            inferred_imports: Vec::new(),
            external_types: BTreeMap::new(),
            external_decorators: BTreeMap::new(),
            external_callables: BTreeMap::new(),
            type_aliases: Vec::new(),
            records: Vec::new(),
            choices: Vec::new(),
            classes: Vec::new(),
            capabilities: Vec::new(),
            models: Vec::new(),
            properties: Vec::new(),
            tests: Vec::new(),
            functions: checked_fns,
        };
        (scope, exports, checked)
    }

    fn register_module(&mut self, mod_idx: usize) -> (ModuleScope, ModuleExports) {
        let loaded = &self.project.modules[mod_idx];
        let m = &loaded.module;

        let mut scope = ModuleScope {
            types: HashMap::new(),
            refinements: HashMap::new(),
            functions: HashMap::new(),
            c_externs: HashMap::new(),
            inferred_symbols: HashMap::new(),
            inferred_imports: Vec::new(),
            external_types: BTreeMap::new(),
            external_decorators: BTreeMap::new(),
            external_callables: BTreeMap::new(),
            external_phrase_slots: HashMap::new(),
            records: HashMap::new(),
            choices: HashMap::new(),
            classes: HashMap::new(),
            capabilities: HashMap::new(),
            local_imports: Vec::new(),
        };

        // 1a. Import symbols from already-registered dependency modules.
        for imp in &m.imports {
            let Some(&src_id) = loaded.resolved_imports.get(&imp.path) else {
                continue;
            };
            let src_mod_name = self.project.modules[src_id].module.name.clone();
            let src_is_node_builtin = self.project.modules[src_id].node_builtin.is_some();
            let case_normalize = imp.transpile || src_is_node_builtin;
            let src_exports = &self.exports[src_id];
            for item in &imp.items {
                let local_name = item.alias.clone().unwrap_or_else(|| item.name.clone());
                let lookup_type_name = if case_normalize
                    && !src_exports.records.contains_key(&item.name)
                    && !src_exports.choices.contains_key(&item.name)
                    && !src_exports.aliases.contains_key(&item.name)
                    && !src_exports.classes.contains_key(&item.name)
                {
                    to_clarity_type_name(&item.name)
                } else {
                    item.name.clone()
                };
                let lookup_fn_name = if case_normalize
                    && !src_exports.functions.contains_key(&item.name)
                {
                    let norm = to_clarity_value_name(&item.name);
                    if src_exports.functions.contains_key(&norm) {
                        norm
                    } else if src_is_node_builtin {
                        src_exports
                            .functions
                            .keys()
                            .find(|k| k.eq_ignore_ascii_case(&norm))
                            .cloned()
                            .unwrap_or(norm)
                    } else {
                        norm
                    }
                } else {
                    item.name.clone()
                };
                if let Some((public, rec)) = src_exports.records.get(&lookup_type_name) {
                    if !public {
                        self.diagnostics.push(Diagnostic::error(
                            "E205",
                            format!(
                                "Type '{}' in module '{}' is private; mark it 'public'",
                                item.name, src_mod_name
                            ),
                            item.span,
                        ));
                    }
                    scope.types.insert(
                        local_name.clone(),
                        ResolvedTypeRef::Record {
                            module_id: src_id,
                            name: rec.name.clone(),
                        },
                    );
                    scope.local_imports.push(CheckedLocalImport {
                        source_module_id: src_id,
                        source_module_name: src_mod_name.clone(),
                        symbol_name: rec.name.clone(),
                        local_name,
                        kind: ImportedSymbolKind::Record,
                    });
                } else if let Some((public, choice)) = src_exports.choices.get(&lookup_type_name) {
                    if !public {
                        self.diagnostics.push(Diagnostic::error(
                            "E205",
                            format!(
                                "Choice '{}' in module '{}' is private; mark it 'public'",
                                item.name, src_mod_name
                            ),
                            item.span,
                        ));
                    }
                    scope.types.insert(
                        local_name.clone(),
                        ResolvedTypeRef::Choice {
                            module_id: src_id,
                            name: choice.name.clone(),
                        },
                    );
                    scope.local_imports.push(CheckedLocalImport {
                        source_module_id: src_id,
                        source_module_name: src_mod_name.clone(),
                        symbol_name: choice.name.clone(),
                        local_name,
                        kind: ImportedSymbolKind::Choice,
                    });
                } else if let Some((public, alias_params, alias_ty, alias_ref)) =
                    src_exports.aliases.get(&lookup_type_name)
                {
                    if !public {
                        self.diagnostics.push(Diagnostic::error(
                            "E205",
                            format!(
                                "Type alias '{}' in module '{}' is private; mark it 'public'",
                                item.name, src_mod_name
                            ),
                            item.span,
                        ));
                    }
                    scope.types.insert(
                        local_name.clone(),
                        ResolvedTypeRef::Alias {
                            type_params: alias_params.clone(),
                            target: alias_ty.clone(),
                        },
                    );
                    if let Some(refinement) = alias_ref {
                        scope
                            .refinements
                            .insert(local_name.clone(), refinement.clone());
                    }
                    scope.local_imports.push(CheckedLocalImport {
                        source_module_id: src_id,
                        source_module_name: src_mod_name.clone(),
                        symbol_name: lookup_type_name.clone(),
                        local_name,
                        kind: ImportedSymbolKind::TypeAlias,
                    });
                } else if let Some(cls) = src_exports.classes.get(&lookup_type_name) {
                    if !cls.public {
                        self.diagnostics.push(Diagnostic::error(
                            "E205",
                            format!(
                                "Class '{}' in module '{}' is private; mark it 'public'",
                                item.name, src_mod_name
                            ),
                            item.span,
                        ));
                    }
                    scope.types.insert(
                        local_name.clone(),
                        ResolvedTypeRef::Class {
                            module_id: src_id,
                            name: cls.name.clone(),
                        },
                    );
                    scope.local_imports.push(CheckedLocalImport {
                        source_module_id: src_id,
                        source_module_name: src_mod_name.clone(),
                        symbol_name: cls.name.clone(),
                        local_name,
                        kind: ImportedSymbolKind::Class,
                    });
                } else if let Some(cap) = src_exports.capabilities.get(&lookup_type_name) {
                    if !cap.public {
                        self.diagnostics.push(Diagnostic::error(
                            "E205",
                            format!(
                                "Capability '{}' in module '{}' is private; mark it 'public'",
                                item.name, src_mod_name
                            ),
                            item.span,
                        ));
                    }
                    scope
                        .capabilities
                        .insert(local_name.clone(), (src_id, cap.clone()));
                    scope.local_imports.push(CheckedLocalImport {
                        source_module_id: src_id,
                        source_module_name: src_mod_name.clone(),
                        symbol_name: cap.name.clone(),
                        local_name,
                        kind: ImportedSymbolKind::Capability,
                    });
                } else if let Some(ExportedFunctionSig {
                    public,
                    is_pure,
                    is_async,
                    is_generator,
                    type_params,
                    phrase_slots,
                    params,
                    ret,
                    uses,
                }) = src_exports.functions.get(&lookup_fn_name)
                {
                    if !public {
                        self.diagnostics.push(Diagnostic::error(
                            "E205",
                            format!(
                                "Action '{}' in module '{}' is private; mark it 'public'",
                                item.name.replace('_', " "),
                                src_mod_name
                            ),
                            item.span,
                        ));
                    }
                    scope.functions.insert(
                        local_name.clone(),
                        ImportedFunctionRef {
                            module_id: src_id,
                            name: lookup_fn_name.clone(),
                            is_pure: *is_pure,
                            is_async: *is_async,
                            is_generator: *is_generator,
                            type_params: type_params.clone(),
                            phrase_slots: phrase_slots.clone(),
                            params: params.clone(),
                            ret: ret.clone(),
                            inferred_ret: false,
                            uses: uses.clone(),
                        },
                    );
                    scope.local_imports.push(CheckedLocalImport {
                        source_module_id: src_id,
                        source_module_name: src_mod_name.clone(),
                        symbol_name: lookup_fn_name.clone(),
                        local_name,
                        kind: ImportedSymbolKind::Function,
                    });
                } else {
                    self.diagnostics.push(Diagnostic::error(
                        "E204",
                        format!(
                            "Module '{}' has no symbol named '{}'",
                            src_mod_name, item.name
                        ),
                        item.span,
                    ));
                }
            }
        }

        // 1b. Pre-register local nominal type names (records, choices, external types, inferred host imports).
        for ext in &m.externals {
            let resolved_pkg = loaded
                .resolved_native_imports
                .get(&ext.package)
                .map(|r| r.emitted_specifier.clone())
                .unwrap_or_else(|| ext.package.clone());
            if ext.target == Target::Go
                && !loaded.resolved_native_imports.contains_key(&ext.package)
                && let Some(ver) = &ext.version
            {
                let mod_path = ext.go_module.clone().unwrap_or_else(|| ext.package.clone());
                self.go_inspector.register_module(mod_path, ver.clone());
            }
            match &ext.import_kind {
                ExternalImportKind::Namespace { alias, is_default } => {
                    let entry = InferredSymbolEntry {
                        target: ext.target,
                        package: resolved_pkg.clone(),
                        local_name: alias.clone(),
                        original_name: None,
                        is_namespace: !is_default,
                    };
                    scope.inferred_symbols.insert(alias.clone(), entry);
                    scope.inferred_imports.push(CheckedInferredImport {
                        target: ext.target,
                        package: resolved_pkg.clone(),
                        local_name: alias.clone(),
                        original_name: None,
                        is_default: *is_default,
                        is_namespace: !is_default,
                        type_only: false,
                    });
                }
                ExternalImportKind::InferredNamed(items) => {
                    for item in items {
                        let local_name = item.alias.clone().unwrap_or_else(|| item.name.clone());
                        if item.type_only {
                            scope.types.insert(
                                local_name.clone(),
                                ResolvedTypeRef::External {
                                    module_id: mod_idx,
                                    name: local_name.clone(),
                                },
                            );
                            let entry = scope
                                .external_types
                                .entry(local_name.clone())
                                .or_insert_with(|| CheckedExternalType {
                                    name: local_name.clone(),
                                    target_types: HashMap::new(),
                                });
                            entry.target_types.insert(
                                ext.target,
                                CheckedExternalTypeSpec {
                                    package: resolved_pkg.clone(),
                                    target_type: item.name.clone(),
                                    global: false,
                                },
                            );
                        } else {
                            let entry = InferredSymbolEntry {
                                target: ext.target,
                                package: resolved_pkg.clone(),
                                local_name: local_name.clone(),
                                original_name: Some(item.name.clone()),
                                is_namespace: false,
                            };
                            scope.inferred_symbols.insert(local_name.clone(), entry);
                            scope.inferred_imports.push(CheckedInferredImport {
                                target: ext.target,
                                package: resolved_pkg.clone(),
                                local_name: local_name.clone(),
                                original_name: Some(item.name.clone()),
                                is_default: false,
                                is_namespace: false,
                                type_only: false,
                            });
                            let dec_entry = scope
                                .external_decorators
                                .entry(local_name.clone())
                                .or_insert_with(|| CheckedExternalDecorator {
                                    name: local_name.clone(),
                                    params: Vec::new(),
                                    target_packages: HashMap::new(),
                                });
                            dec_entry
                                .target_packages
                                .insert(ext.target, (resolved_pkg.clone(), item.name.clone()));
                        }
                    }
                }
                ExternalImportKind::Explicit | ExternalImportKind::DependencyOnly => {}
            }
            for item in &ext.items {
                if let ExternalItem::Type {
                    name,
                    target_type,
                    global,
                    ..
                } = item
                {
                    scope.types.insert(
                        name.clone(),
                        ResolvedTypeRef::External {
                            module_id: mod_idx,
                            name: name.clone(),
                        },
                    );
                    let entry = scope
                        .external_types
                        .entry(name.clone())
                        .or_insert_with(|| CheckedExternalType {
                            name: name.clone(),
                            target_types: HashMap::new(),
                        });
                    entry.target_types.insert(
                        ext.target,
                        CheckedExternalTypeSpec {
                            package: resolved_pkg.clone(),
                            target_type: target_type.clone(),
                            global: *global,
                        },
                    );
                }
            }
        }

        for rec in &m.records {
            if scope.types.contains_key(&rec.name) {
                self.diagnostics.push(Diagnostic::error(
                    "E206",
                    format!("Duplicate type name '{}'", rec.name),
                    rec.span,
                ));
            }
            scope.types.insert(
                rec.name.clone(),
                ResolvedTypeRef::Record {
                    module_id: mod_idx,
                    name: rec.name.clone(),
                },
            );
        }

        for ch in &m.choices {
            if scope.types.contains_key(&ch.name) {
                self.diagnostics.push(Diagnostic::error(
                    "E206",
                    format!("Duplicate type name '{}'", ch.name),
                    ch.span,
                ));
            }
            scope.types.insert(
                ch.name.clone(),
                ResolvedTypeRef::Choice {
                    module_id: mod_idx,
                    name: ch.name.clone(),
                },
            );
        }

        for cls in &m.classes {
            if scope.types.contains_key(&cls.name) {
                self.diagnostics.push(Diagnostic::error(
                    "E206",
                    format!("Duplicate class/type name '{}'", cls.name),
                    cls.span,
                ));
            }
            scope.types.insert(
                cls.name.clone(),
                ResolvedTypeRef::Class {
                    module_id: mod_idx,
                    name: cls.name.clone(),
                },
            );
        }

        // 1c. Resolve aliases.
        let mut exported_aliases = HashMap::new();
        for alias in &m.aliases {
            let resolved = resolve_type_expr_with_params(
                &scope,
                &alias.type_params,
                &mut self.diagnostics,
                &alias.target,
            );
            scope.types.insert(
                alias.name.clone(),
                ResolvedTypeRef::Alias {
                    type_params: alias.type_params.clone(),
                    target: resolved.clone(),
                },
            );
            exported_aliases.insert(
                alias.name.clone(),
                (alias.public, alias.type_params.clone(), resolved, None),
            );
        }

        // 1d. Resolve record fields.
        let mut exported_records = HashMap::new();
        for rec in &m.records {
            let mut seen_fields = HashSet::new();
            let mut fields = Vec::new();
            let mut field_abi = Vec::new();
            for f in &rec.fields {
                if !seen_fields.insert(f.name.clone()) {
                    self.diagnostics.push(Diagnostic::error(
                        "E207",
                        format!("Duplicate field '{}' in type '{}'", f.name, rec.name),
                        f.span,
                    ));
                }
                let ty = resolve_type_expr_with_params(
                    &scope,
                    &rec.type_params,
                    &mut self.diagnostics,
                    &f.ty,
                );
                let abi = c_abi_type_from_expr(&scope, &f.ty, &ty, 0);
                field_abi.push(abi);
                fields.push((f.name.clone(), ty));
            }
            let c_field_abi = if field_abi.iter().any(c_abi_has_int32) {
                Some(field_abi)
            } else {
                None
            };
            let checked_rec = CheckedRecord {
                public: rec.public,
                is_linear: rec.is_linear,
                name: rec.name.clone(),
                type_params: rec.type_params.clone(),
                fields,
                c_field_abi,
                invariants: Vec::new(),
            };
            scope.records.insert(rec.name.clone(), checked_rec.clone());
            exported_records.insert(rec.name.clone(), (rec.public, checked_rec));
        }

        // 1e. Resolve choice variants.
        let mut exported_choices = HashMap::new();
        for ch in &m.choices {
            let mut seen_variants = HashSet::new();
            let mut variants = Vec::new();
            for v in &ch.variants {
                if !seen_variants.insert(v.name.clone()) {
                    self.diagnostics.push(Diagnostic::error(
                        "E207",
                        format!("Duplicate variant '{}' in choice '{}'", v.name, ch.name),
                        v.span,
                    ));
                }
                let mut fields = Vec::new();
                for f in &v.fields {
                    let ty = resolve_type_expr_with_params(
                        &scope,
                        &ch.type_params,
                        &mut self.diagnostics,
                        &f.ty,
                    );
                    fields.push((f.name.clone(), ty));
                }
                variants.push(CheckedVariant {
                    name: v.name.clone(),
                    fields,
                });
            }
            let checked_choice = CheckedChoice {
                public: ch.public,
                is_linear: ch.is_linear,
                name: ch.name.clone(),
                type_params: ch.type_params.clone(),
                variants,
            };
            scope.choices.insert(ch.name.clone(), checked_choice.clone());
            exported_choices.insert(ch.name.clone(), (ch.public, checked_choice));
        }

        // 1f. Resolve external decorators & callables and validate cross-target signature agreement.
        for cext in &m.c_externs {
            for cfn in &cext.functions {
                let mut resolved_params = Vec::with_capacity(cfn.params.len());
                let mut c_params = Vec::with_capacity(cfn.params.len());
                for p in &cfn.params {
                    let ty = resolve_type_expr(&scope, &mut self.diagnostics, &p.ty);
                    if !is_valid_c_abi_type(&scope, &ty, false, true, 0) {
                        self.diagnostics.push(Diagnostic::error(
                            "E406",
                            format!(
                                "C FFI parameter '{}' of '{}' has unsupported C ABI type '{}'",
                                p.name, cfn.name, ty
                            ),
                            p.span,
                        ));
                    }
                    c_params.push(c_abi_type_from_expr(&scope, &p.ty, &ty, 0));
                    resolved_params.push((p.name.clone(), ty));
                }
                let ret_ty = resolve_type_expr(&scope, &mut self.diagnostics, &cfn.return_type);
                if !is_valid_c_abi_type(&scope, &ret_ty, true, false, 0) {
                    self.diagnostics.push(Diagnostic::error(
                        "E406",
                        format!(
                            "C FFI function '{}' has unsupported C ABI return type '{}'",
                            cfn.name, ret_ty
                        ),
                        cfn.span,
                    ));
                }
                let c_return_type = c_abi_type_from_expr(&scope, &cfn.return_type, &ret_ty, 0);
                scope.c_externs.insert(
                    cfn.name.clone(),
                    CExternSig {
                        library: cext.library.clone(),
                        symbol: cfn.symbol.clone(),
                        name: cfn.name.clone(),
                        params: resolved_params,
                        c_params,
                        is_variadic: cfn.is_variadic,
                        return_type: ret_ty,
                        c_return_type,
                    },
                );
            }
        }
        for ext in &m.externals {
            let resolved_pkg = loaded
                .resolved_native_imports
                .get(&ext.package)
                .map(|r| r.emitted_specifier.clone())
                .unwrap_or_else(|| ext.package.clone());
            for item in &ext.items {
                if let ExternalItem::Decorator {
                    name,
                    params,
                    target_symbol,
                    ..
                } = item
                {
                    let mut resolved_params = Vec::new();
                    for p in params {
                        resolved_params.push((
                            p.name.clone(),
                            resolve_type_expr(&scope, &mut self.diagnostics, &p.ty),
                        ));
                    }
                    let entry = scope
                        .external_decorators
                        .entry(name.clone())
                        .or_insert_with(|| CheckedExternalDecorator {
                            name: name.clone(),
                            params: resolved_params,
                            target_packages: HashMap::new(),
                        });
                    entry
                        .target_packages
                        .insert(ext.target, (resolved_pkg.clone(), target_symbol.clone()));
                }
                if let ExternalItem::Callable {
                    kind,
                    is_async,
                    name,
                    phrase_slots,
                    params,
                    return_type,
                    fallible_text,
                    target_symbol,
                    ts_import_style,
                    span,
                } = item
                {
                    if matches!(
                        kind,
                        ExternalCallableKind::Method | ExternalCallableKind::Property
                    ) && params.is_empty()
                    {
                        self.diagnostics.push(Diagnostic::error(
                            "E403",
                            format!(
                                "External {:?} '{}' must take a receiver parameter",
                                kind, name
                            ),
                            *span,
                        ));
                    }
                    let self_param_index = params
                        .iter()
                        .position(|p| p.name == "self")
                        .unwrap_or(0);
                    let mut resolved_params = Vec::new();
                    let mut borrowed_params = Vec::new();
                    let mut param_casts = Vec::new();
                    for p in params {
                        resolved_params.push((
                            p.name.clone(),
                            resolve_type_expr(&scope, &mut self.diagnostics, &p.ty),
                        ));
                        borrowed_params.push(p.borrowed);
                        param_casts.push(p.target_cast.clone());
                    }
                    let raw_return_type =
                        resolve_type_expr(&scope, &mut self.diagnostics, return_type);
                    let base_return_type = if *fallible_text {
                        Type::Result(Box::new(raw_return_type.clone()), Box::new(Type::Text))
                    } else {
                        raw_return_type.clone()
                    };
                    let exposed_return_type = if *is_async {
                        Type::Future(Box::new(base_return_type))
                    } else {
                        base_return_type
                    };

                    let binding = ExternalTargetBinding {
                        package: resolved_pkg.clone(),
                        ts_namespace: ext.ts_namespace.clone(),
                        kind: *kind,
                        target_symbol: target_symbol.clone(),
                        ts_import_style: *ts_import_style,
                        self_param_index,
                        borrowed_params,
                        param_casts,
                        fallible_text: *fallible_text,
                        raw_return_type,
                    };
                    scope
                        .external_phrase_slots
                        .entry(name.clone())
                        .or_insert_with(|| phrase_slots.clone());

                    if let Some(existing) = scope.external_callables.get_mut(name) {
                        let existing_param_tys: Vec<&Type> =
                            existing.params.iter().map(|(_, t)| t).collect();
                        let new_param_tys: Vec<&Type> =
                            resolved_params.iter().map(|(_, t)| t).collect();
                        if existing_param_tys != new_param_tys
                            || existing.return_type != exposed_return_type
                        {
                            self.diagnostics.push(Diagnostic::error(
                                "E402",
                                format!(
                                    "Target binding '{}' for '{}' has a conflicting signature with an earlier target binding",
                                    name,
                                    ext.target.as_str()
                                ),
                                *span,
                            ));
                        }
                        if let std::collections::hash_map::Entry::Vacant(slot) =
                            existing.bindings.entry(ext.target)
                        {
                            slot.insert(binding);
                        } else {
                            self.diagnostics.push(Diagnostic::error(
                                "E404",
                                format!(
                                    "Duplicate '{}' binding for external function '{}'",
                                    ext.target.as_str(),
                                    name
                                ),
                                *span,
                            ));
                        }
                    } else {
                        let mut bindings = HashMap::new();
                        bindings.insert(ext.target, binding);
                        scope.external_callables.insert(
                            name.clone(),
                            CheckedExternalCallable {
                                name: name.clone(),
                                is_async: *is_async,
                                params: resolved_params,
                                return_type: exposed_return_type,
                                bindings,
                            },
                        );
                    }
                }
            }
        }

        // 1f2. Resolve class signatures.
        let mut exported_classes = HashMap::new();
        for cls in &m.classes {
            let mut methods = HashMap::new();
            for meth in &cls.methods {
                let mut mparams = Vec::new();
                for p in &meth.params {
                    mparams.push((
                        p.name.clone(),
                        resolve_type_expr(&scope, &mut self.diagnostics, &p.ty),
                    ));
                }
                let mret = resolve_type_expr(&scope, &mut self.diagnostics, &meth.return_type);
                methods.insert(
                    meth.name.clone(),
                    ClassMethodSig {
                        is_async: meth.is_async,
                        is_generator: meth.is_generator,
                        phrase_slots: meth.phrase_slots.clone(),
                        params: mparams,
                        ret: mret,
                    },
                );
            }
            let sig = ClassSig {
                public: cls.public,
                name: cls.name.clone(),
                methods,
            };
            scope.classes.insert(cls.name.clone(), sig.clone());
            exported_classes.insert(cls.name.clone(), sig);
        }

        // 1f3. Resolve capability declarations.
        let mut exported_capabilities = HashMap::new();
        for cap in &m.capabilities {
            let mut methods = Vec::with_capacity(cap.methods.len());
            for meth in &cap.methods {
                let mut mparams = Vec::with_capacity(meth.params.len());
                for p in &meth.params {
                    mparams.push((
                        p.name.clone(),
                        resolve_type_expr(&scope, &mut self.diagnostics, &p.ty),
                    ));
                }
                let mret = resolve_type_expr(&scope, &mut self.diagnostics, &meth.return_type);
                methods.push(CheckedCapabilityMethod {
                    name: meth.name.clone(),
                    params: mparams,
                    return_type: mret,
                    span: meth.span,
                });
            }
            let checked_cap = CheckedCapability {
                public: cap.public,
                name: cap.name.clone(),
                methods,
                span: cap.span,
            };
            scope
                .capabilities
                .insert(cap.name.clone(), (mod_idx, checked_cap.clone()));
            exported_capabilities.insert(cap.name.clone(), checked_cap);
        }

        // 1g. Register module functions.
        let mut exported_functions = HashMap::new();
        for func in &m.functions {
            if scope.functions.contains_key(&func.name)
                || scope.external_callables.contains_key(&func.name)
            {
                self.diagnostics.push(Diagnostic::error(
                    "E206",
                    format!("Duplicate function name '{}'", func.name),
                    func.span,
                ));
            }
            let mut params = Vec::new();
            for p in &func.params {
                params.push((
                    p.name.clone(),
                    resolve_type_expr_with_params(
                        &scope,
                        &func.type_params,
                        &mut self.diagnostics,
                        &p.ty,
                    ),
                ));
            }
            let (ret, inferred_ret) = match &func.return_type {
                Some(rt) => (
                    resolve_type_expr_with_params(
                        &scope,
                        &func.type_params,
                        &mut self.diagnostics,
                        rt,
                    ),
                    false,
                ),
                None => (Type::Unknown, true),
            };
            let uses: Vec<String> = func.uses.iter().map(|(c, _)| c.clone()).collect();
            scope.functions.insert(
                func.name.clone(),
                ImportedFunctionRef {
                    module_id: mod_idx,
                    name: func.name.clone(),
                    is_pure: func.is_pure,
                    is_async: func.is_async,
                    is_generator: func.is_generator,
                    type_params: func.type_params.clone(),
                    phrase_slots: func.phrase_slots.clone(),
                    params: params.clone(),
                    ret: ret.clone(),
                    inferred_ret,
                    uses: uses.clone(),
                },
            );
            exported_functions.insert(
                func.name.clone(),
                ExportedFunctionSig {
                    public: func.public,
                    is_pure: func.is_pure,
                    is_async: func.is_async,
                    is_generator: func.is_generator,
                    type_params: func.type_params.clone(),
                    phrase_slots: func.phrase_slots.clone(),
                    params,
                    ret,
                    uses,
                },
            );
        }

        let exports = ModuleExports {
            aliases: exported_aliases,
            records: exported_records,
            choices: exported_choices,
            classes: exported_classes,
            capabilities: exported_capabilities,
            functions: exported_functions,
        };
        (scope, exports)
    }

    fn resolve_type_in_module(&mut self, mod_idx: usize, ty: &TypeExpr) -> Type {
        resolve_type_expr(&self.scopes[mod_idx], &mut self.diagnostics, ty)
    }

    fn check_module_bodies(&mut self, mod_idx: usize) -> CheckedModule {
        let m = &self.project.modules[mod_idx].module;
        let mut checked_classes = Vec::with_capacity(m.classes.len());
        let mut checked_functions = Vec::with_capacity(m.functions.len());

        // 0a. Check refinement clauses on type aliases so parameter/return refinements
        // and refinement-aware exhaustiveness are available throughout this module.
        for alias in &m.aliases {
            if let Some(ref_clause) = &alias.refinement {
                let target_ty = self.exports[mod_idx]
                    .aliases
                    .get(&alias.name)
                    .map(|(_, _, ty, _)| ty.clone())
                    .unwrap_or(Type::Unknown);
                let mut fc = FuncChecker::new(
                    self,
                    mod_idx,
                    Type::Flag,
                    false,
                    None,
                    self.active_targets.clone(),
                    0,
                    HashMap::new(),
                );
                fc.in_pure = true;
                fc.define_local(ref_clause.binder.clone(), target_ty.clone(), false);
                if ref_clause.binder != "value" {
                    fc.define_local("value".to_string(), target_ty.clone(), false);
                }
                if ref_clause.binder != "self" {
                    fc.define_local("self".to_string(), target_ty.clone(), false);
                }
                let pred = fc.check_expr(&ref_clause.predicate, Some(&Type::Flag));
                if pred.ty != Type::Flag && pred.ty != Type::Unknown {
                    fc.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!(
                            "Refinement predicate on '{}' must be 'Boolean', found '{}'",
                            alias.name, pred.ty
                        ),
                        ref_clause.span,
                    ));
                }
                let int_bounds = extract_refinement_int_bounds(&pred, &ref_clause.binder);
                let checked_ref = CheckedRefinement {
                    type_name: alias.name.clone(),
                    binder: ref_clause.binder.clone(),
                    predicate: pred,
                    int_bounds,
                    span: ref_clause.span,
                };
                self.scopes[mod_idx]
                    .refinements
                    .insert(alias.name.clone(), checked_ref.clone());
                if let Some(entry) = self.exports[mod_idx].aliases.get_mut(&alias.name) {
                    entry.3 = Some(checked_ref);
                }
            }
        }

        // 0b. Check record invariants so they are available during record construction verification.
        for rec in &m.records {
            if rec.invariants.is_empty() {
                continue;
            }
            let fields = self.scopes[mod_idx]
                .records
                .get(&rec.name)
                .map(|r| r.fields.clone())
                .unwrap_or_default();
            let mut checked_invariants = Vec::with_capacity(rec.invariants.len());
            for inv in &rec.invariants {
                let mut fc = FuncChecker::new(
                    self,
                    mod_idx,
                    Type::Flag,
                    false,
                    None,
                    self.active_targets.clone(),
                    0,
                    HashMap::new(),
                );
                fc.in_pure = true;
                for (fname, fty) in &fields {
                    fc.define_local(fname.clone(), fty.clone(), false);
                }
                let expr = fc.check_expr(&inv.expr, Some(&Type::Flag));
                if expr.ty != Type::Flag && expr.ty != Type::Unknown {
                    fc.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!(
                            "Invariant on record '{}' must be 'Boolean', found '{}'",
                            rec.name, expr.ty
                        ),
                        inv.span,
                    ));
                }
                checked_invariants.push(CheckedContract {
                    label: inv.label.clone(),
                    expr,
                    span: inv.span,
                });
            }
            if let Some(r) = self.scopes[mod_idx].records.get_mut(&rec.name) {
                r.invariants = checked_invariants.clone();
            }
            if let Some((_, r)) = self.exports[mod_idx].records.get_mut(&rec.name) {
                r.invariants = checked_invariants;
            }
        }

        // Check classes, decorators, injected fields, and methods.
        for cls in &m.classes {
            let targets = self.active_targets.clone();
            let checked_decs = self.check_decorators(mod_idx, &cls.decorators, &targets);
            let mut checked_fields = Vec::new();
            let mut class_field_map = HashMap::new();
            for f in &cls.injected_fields {
                let fty = self.resolve_type_in_module(mod_idx, &f.ty);
                let fdecs = self.check_decorators(mod_idx, &f.decorators, &targets);
                class_field_map.insert(f.name.clone(), fty.clone());
                checked_fields.push(CheckedClassField {
                    name: f.name.clone(),
                    ty: fty,
                    decorators: fdecs,
                    span: f.span,
                });
            }
            let mut checked_methods = Vec::new();
            for meth in &cls.methods {
                let mdecs = self.check_decorators(mod_idx, &meth.decorators, &targets);
                let mut mparams = Vec::new();
                for p in &meth.params {
                    let pty = self.resolve_type_in_module(mod_idx, &p.ty);
                    self.verify_type_available_for_targets(&pty, &targets, p.span);
                    let pdecs = self.check_decorators(mod_idx, &p.decorators, &targets);
                    mparams.push(CheckedParam {
                        name: p.name.clone(),
                        ty: pty,
                        decorators: pdecs,
                    });
                }
                let mret = self.resolve_type_in_module(mod_idx, &meth.return_type);
                self.verify_type_available_for_targets(&mret, &targets, meth.span);
                let m_yield_ty = if meth.is_generator {
                    match &mret {
                        Type::Stream(item) => Some(item.as_ref().clone()),
                        _ => Some(Type::Unknown),
                    }
                } else {
                    None
                };
                let mut fc = FuncChecker::new(
                    self,
                    mod_idx,
                    mret.clone(),
                    meth.is_async,
                    m_yield_ty,
                    targets.clone(),
                    0,
                    class_field_map.clone(),
                );
                for p in &mparams {
                    fc.define_local(p.name.clone(), p.ty.clone(), false);
                }
                let stmts = fc.check_block(&meth.body);
                if !meth.is_generator && mret != Type::Nothing && !block_always_returns(&stmts) {
                    fc.checker.diagnostics.push(Diagnostic::error(
                        "E312",
                        format!(
                            "Method '{}.{}' must return '{}' on all code paths",
                            cls.name, meth.name, mret
                        ),
                        meth.span,
                    ));
                }
                checked_methods.push(CheckedClassMethod {
                    public: meth.public,
                    is_async: meth.is_async,
                    is_generator: meth.is_generator,
                    name: meth.name.clone(),
                    params: mparams,
                    return_type: mret,
                    decorators: mdecs,
                    body: stmts,
                    span: meth.span,
                });
            }
            checked_classes.push(CheckedClass {
                public: cls.public,
                name: cls.name.clone(),
                type_params: cls.type_params.clone(),
                decorators: checked_decs,
                injected_fields: checked_fields,
                methods: checked_methods,
                span: cls.span,
            });
        }

        // Validate external types in function signatures against active targets when portable.
        for func in &m.functions {
            if func.is_pure && func.is_async {
                self.diagnostics.push(Diagnostic::error(
                    "E326",
                    format!("'pure' function '{}' cannot be 'async'", func.name),
                    func.span,
                ));
            }
            if func.is_pure && !func.uses.is_empty() {
                self.diagnostics.push(Diagnostic::error(
                    "E326",
                    format!(
                        "'pure' function '{}' cannot declare 'uses' capabilities",
                        func.name
                    ),
                    func.span,
                ));
            }
            if func.retryable
                && (!func.is_async
                    || func.is_generator
                    || !matches!(
                        self.scopes[mod_idx].functions[&func.name].ret,
                        Type::Result(..)
                    ))
            {
                self.diagnostics.push(Diagnostic::error(
                    "E319",
                    "'retryable' requires an async function with an explicit error type",
                    func.span,
                ));
            }
            let func_ref = self.scopes[mod_idx].functions[&func.name].clone();
            let param_refinements: Vec<Option<CheckedRefinement>> = func
                .params
                .iter()
                .map(|p| lookup_type_expr_refinement(&self.scopes[mod_idx], &p.ty))
                .collect();
            let return_refinement = func
                .return_type
                .as_ref()
                .and_then(|rt| lookup_type_expr_refinement(&self.scopes[mod_idx], rt));

            let mut checked_requires = Vec::with_capacity(func.requires.len());
            for req in &func.requires {
                let mut fc = FuncChecker::new(
                    self,
                    mod_idx,
                    Type::Flag,
                    false,
                    None,
                    self.active_targets.clone(),
                    0,
                    HashMap::new(),
                );
                fc.in_pure = true;
                for ((pname, pty), pref) in func_ref.params.iter().zip(&param_refinements) {
                    fc.define_local_with_bounds(
                        pname.clone(),
                        pty.clone(),
                        false,
                        pref.as_ref().and_then(|r| r.int_bounds),
                    );
                }
                let expr = fc.check_expr(&req.expr, Some(&Type::Flag));
                if expr.ty != Type::Flag && expr.ty != Type::Unknown {
                    fc.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!(
                            "'require' contract on '{}' must be 'Boolean', found '{}'",
                            func.name, expr.ty
                        ),
                        req.span,
                    ));
                }
                checked_requires.push(CheckedContract {
                    label: req.label.clone(),
                    expr,
                    span: req.span,
                });
            }

            let mut final_ret = func_ref.ret.clone();
            let func_uses: Vec<String> = func.uses.iter().map(|(c, _)| c.clone()).collect();
            let body = match &func.body {
                FunctionBody::Portable(block) => {
                    let targets = self.active_targets.clone();
                    for (_, pty) in &func_ref.params {
                        self.verify_type_available_for_targets(pty, &targets, func.span);
                    }
                    if !func_ref.inferred_ret {
                        self.verify_type_available_for_targets(
                            &func_ref.ret,
                            &targets,
                            func.span,
                        );
                    }
                    let f_yield_ty = if func.is_generator {
                        match &func_ref.ret {
                            Type::Stream(item) => Some(item.as_ref().clone()),
                            _ => Some(Type::Unknown),
                        }
                    } else {
                        None
                    };
                    let mut fc = FuncChecker::new(
                        self,
                        mod_idx,
                        func_ref.ret.clone(),
                        func.is_async,
                        f_yield_ty,
                        targets,
                        0,
                        HashMap::new(),
                    );
                    fc.in_pure = func.is_pure;
                    fc.available_caps = func_uses.iter().cloned().collect();
                    for ((pname, pty), pref) in func_ref.params.iter().zip(&param_refinements) {
                        fc.define_local_with_bounds(
                            pname.clone(),
                            pty.clone(),
                            false,
                            pref.as_ref().and_then(|r| r.int_bounds),
                        );
                    }
                    let mut stmts = fc.check_block(block);
                    if func_ref.inferred_ret {
                        final_ret = fc.inferred_return.clone().unwrap_or(Type::Nothing);
                        patch_block_return_type(&mut stmts, &final_ret);
                    }
                    if !func.is_generator
                        && final_ret != Type::Nothing
                        && !block_always_returns(&stmts)
                    {
                        fc.checker.diagnostics.push(Diagnostic::error(
                            "E312",
                            format!(
                                "Function '{}' must return a value of type '{}' on all code paths",
                                func.name, final_ret
                            ),
                            func.span,
                        ));
                    }
                    CheckedFunctionBody::Portable(stmts)
                }
                FunctionBody::TargetSpecific(tblocks) => {
                    let mut map = HashMap::new();
                    let mut covered = HashSet::new();
                    for tb in tblocks {
                        if !covered.insert(tb.target) {
                            self.diagnostics.push(Diagnostic::error(
                                "E404",
                                format!(
                                    "Duplicate 'for {}' block in function '{}'",
                                    tb.target.as_str(),
                                    func.name
                                ),
                                tb.span,
                            ));
                            continue;
                        }
                        let branch_targets = vec![tb.target];
                        let f_yield_ty = if func.is_generator {
                            match &func_ref.ret {
                                Type::Stream(item) => Some(item.as_ref().clone()),
                                _ => Some(Type::Unknown),
                            }
                        } else {
                            None
                        };
                        let mut fc = FuncChecker::new(
                            self,
                            mod_idx,
                            func_ref.ret.clone(),
                            func.is_async,
                            f_yield_ty,
                            branch_targets,
                            0,
                            HashMap::new(),
                        );
                        fc.in_pure = func.is_pure;
                        fc.available_caps = func_uses.iter().cloned().collect();
                        for ((pname, pty), pref) in func_ref.params.iter().zip(&param_refinements) {
                            fc.define_local_with_bounds(
                                pname.clone(),
                                pty.clone(),
                                false,
                                pref.as_ref().and_then(|r| r.int_bounds),
                            );
                        }
                        let mut stmts = fc.check_block(&tb.block);
                        if func_ref.inferred_ret {
                            let branch_ret = fc.inferred_return.clone().unwrap_or(Type::Nothing);
                            final_ret = unify_types(&final_ret, &branch_ret).unwrap_or(branch_ret);
                            patch_block_return_type(&mut stmts, &final_ret);
                        }
                        if !func.is_generator
                            && final_ret != Type::Nothing
                            && !block_always_returns(&stmts)
                        {
                            fc.checker.diagnostics.push(Diagnostic::error(
                                "E312",
                                format!(
                                    "Target block 'for {}' in function '{}' must return '{}'",
                                    tb.target.as_str(),
                                    func.name,
                                    final_ret
                                ),
                                tb.span,
                            ));
                        }
                        map.insert(tb.target, stmts);
                    }
                    for &req in &self.active_targets.clone() {
                        if !covered.contains(&req) {
                            self.diagnostics.push(Diagnostic::error(
                                "E401",
                                format!(
                                    "Function '{}' is missing a 'for {}' implementation block",
                                    func.name,
                                    req.as_str()
                                ),
                                func.span,
                            ));
                        }
                    }
                    CheckedFunctionBody::TargetSpecific(map)
                }
            };

            let mut checked_ensures = Vec::with_capacity(func.ensures.len());
            for ens in &func.ensures {
                let mut fc = FuncChecker::new(
                    self,
                    mod_idx,
                    Type::Flag,
                    false,
                    None,
                    self.active_targets.clone(),
                    0,
                    HashMap::new(),
                );
                fc.in_pure = true;
                for ((pname, pty), pref) in func_ref.params.iter().zip(&param_refinements) {
                    fc.define_local_with_bounds(
                        pname.clone(),
                        pty.clone(),
                        false,
                        pref.as_ref().and_then(|r| r.int_bounds),
                    );
                }
                let result_ty = match &final_ret {
                    Type::Result(ok_ty, _) => ok_ty.as_ref().clone(),
                    other => other.clone(),
                };
                fc.define_local_with_bounds(
                    "result".to_string(),
                    result_ty,
                    false,
                    return_refinement.as_ref().and_then(|r| r.int_bounds),
                );
                let expr = fc.check_expr(&ens.expr, Some(&Type::Flag));
                if expr.ty != Type::Flag && expr.ty != Type::Unknown {
                    fc.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!(
                            "'ensure' contract on '{}' must be 'Boolean', found '{}'",
                            func.name, expr.ty
                        ),
                        ens.span,
                    ));
                }
                checked_ensures.push(CheckedContract {
                    label: ens.label.clone(),
                    expr,
                    span: ens.span,
                });
            }

            if func_ref.inferred_ret
                && let Some(fslot) = self.scopes[mod_idx].functions.get_mut(&func.name)
            {
                fslot.ret = final_ret.clone();
                fslot.inferred_ret = false;
            }

            let runtime_caps: Vec<(String, usize)> = func_uses
                .iter()
                .filter_map(|cap_name| {
                    self.scopes[mod_idx]
                        .capabilities
                        .get(cap_name)
                        .filter(|(_, def)| !def.methods.is_empty())
                        .map(|(mid, def)| (def.name.clone(), *mid))
                })
                .collect();

            let checked_decreases = func.decreases.as_ref().map(|dec| {
                let mut fc = FuncChecker::new(
                    self,
                    mod_idx,
                    Type::Whole,
                    false,
                    None,
                    self.active_targets.clone(),
                    0,
                    HashMap::new(),
                );
                for (idx, (pname, pty)) in func_ref.params.iter().enumerate() {
                    let bounds = param_refinements
                        .get(idx)
                        .and_then(|r| r.as_ref())
                        .and_then(|r| r.int_bounds);
                    fc.define_local_with_bounds(pname.clone(), pty.clone(), false, bounds);
                }
                let expr = fc.check_expr(dec, Some(&Type::Whole));
                if expr.ty != Type::Whole && expr.ty != Type::Unknown {
                    fc.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!(
                            "'decreases' termination measure on '{}' must be 'Integer', found '{}'",
                            func.name, expr.ty
                        ),
                        dec.span,
                    ));
                }
                expr
            });

            checked_functions.push(CheckedFunction {
                public: func.public,
                is_pure: func.is_pure,
                is_async: func.is_async,
                is_generator: func.is_generator,
                name: func.name.clone(),
                type_params: func.type_params.clone(),
                params: func_ref.params,
                param_refinements,
                return_type: final_ret,
                return_refinement,
                inferred_return_type: func_ref.inferred_ret,
                uses: func_uses,
                runtime_caps,
                requires: checked_requires,
                ensures: checked_ensures,
                decreases: checked_decreases,
                budget: func.budget.clone(),
                body,
                span: func.span,
            });
        }

        // Check declarative state-machine models.
        let mut checked_models = Vec::with_capacity(m.models.len());
        for model in &m.models {
            let mut state_fields = Vec::with_capacity(model.state_fields.len());
            for sf in &model.state_fields {
                let ty = self.resolve_type_in_module(mod_idx, &sf.ty);
                let mut fc = FuncChecker::new(
                    self,
                    mod_idx,
                    ty.clone(),
                    false,
                    None,
                    self.active_targets.clone(),
                    0,
                    HashMap::new(),
                );
                let init_expr = fc.check_expr(&sf.initial, Some(&ty));
                if !types_compatible(&ty, &init_expr.ty) {
                    fc.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!(
                            "Initial value for model field '{}.{}' expects '{}', found '{}'",
                            model.name, sf.name, ty, init_expr.ty
                        ),
                        sf.span,
                    ));
                }
                state_fields.push(CheckedModelStateField {
                    name: sf.name.clone(),
                    ty,
                    initial: init_expr,
                    span: sf.span,
                });
            }

            let mut model_props = Vec::with_capacity(model.properties.len());
            for (idx, prop) in model.properties.iter().enumerate() {
                let mut fc = FuncChecker::new(
                    self,
                    mod_idx,
                    Type::Flag,
                    false,
                    None,
                    self.active_targets.clone(),
                    0,
                    HashMap::new(),
                );
                for sf in &state_fields {
                    fc.define_local(sf.name.clone(), sf.ty.clone(), false);
                }
                let (default_name, kind) = match &prop.kind {
                    ModelPropertyKind::Always(expr) => {
                        let c = fc.check_expr(expr, Some(&Type::Flag));
                        if c.ty != Type::Flag && c.ty != Type::Unknown {
                            fc.checker.diagnostics.push(Diagnostic::error(
                                "E303",
                                format!("Model 'always' property must be 'Boolean', found '{}'", c.ty),
                                prop.span,
                            ));
                        }
                        (format!("always #{}", idx + 1), CheckedModelPropertyKind::Always(c))
                    }
                    ModelPropertyKind::Eventually(expr) => {
                        let c = fc.check_expr(expr, Some(&Type::Flag));
                        if c.ty != Type::Flag && c.ty != Type::Unknown {
                            fc.checker.diagnostics.push(Diagnostic::error(
                                "E303",
                                format!("Model 'eventually' property must be 'Boolean', found '{}'", c.ty),
                                prop.span,
                            ));
                        }
                        (format!("eventually #{}", idx + 1), CheckedModelPropertyKind::Eventually(c))
                    }
                    ModelPropertyKind::AlwaysEventually(expr) => {
                        let c = fc.check_expr(expr, Some(&Type::Flag));
                        if c.ty != Type::Flag && c.ty != Type::Unknown {
                            fc.checker.diagnostics.push(Diagnostic::error(
                                "E303",
                                format!("Model 'always eventually' property must be 'Boolean', found '{}'", c.ty),
                                prop.span,
                            ));
                        }
                        (
                            format!("always eventually #{}", idx + 1),
                            CheckedModelPropertyKind::AlwaysEventually(c),
                        )
                    }
                    ModelPropertyKind::LeadsTo { trigger, target } => {
                        let ct = fc.check_expr(trigger, Some(&Type::Flag));
                        let cg = fc.check_expr(target, Some(&Type::Flag));
                        if ct.ty != Type::Flag && ct.ty != Type::Unknown {
                            fc.checker.diagnostics.push(Diagnostic::error(
                                "E303",
                                format!("Model 'when ... leads to' trigger must be 'Boolean', found '{}'", ct.ty),
                                trigger.span,
                            ));
                        }
                        if cg.ty != Type::Flag && cg.ty != Type::Unknown {
                            fc.checker.diagnostics.push(Diagnostic::error(
                                "E303",
                                format!("Model 'when ... leads to' target must be 'Boolean', found '{}'", cg.ty),
                                target.span,
                            ));
                        }
                        (
                            format!("leads to #{}", idx + 1),
                            CheckedModelPropertyKind::LeadsTo {
                                trigger: ct,
                                target: cg,
                            },
                        )
                    }
                    ModelPropertyKind::NoDeadlock => {
                        ("no deadlock".to_string(), CheckedModelPropertyKind::NoDeadlock)
                    }
                };
                model_props.push(CheckedModelProperty {
                    name: prop.name.clone().unwrap_or(default_name),
                    kind,
                    span: prop.span,
                });
            }

            let mut checked_transitions = Vec::with_capacity(model.transitions.len());
            for tr in &model.transitions {
                let mut fc = FuncChecker::new(
                    self,
                    mod_idx,
                    Type::Nothing,
                    false,
                    None,
                    self.active_targets.clone(),
                    0,
                    HashMap::new(),
                );
                for sf in &state_fields {
                    fc.define_local(sf.name.clone(), sf.ty.clone(), true);
                }
                let guard = tr.guard.as_ref().map(|g| {
                    let cg = fc.check_expr(g, Some(&Type::Flag));
                    if cg.ty != Type::Flag && cg.ty != Type::Unknown {
                        fc.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "Guard on transition '{}.{}' must be 'Boolean', found '{}'",
                                model.name, tr.name, cg.ty
                            ),
                            g.span,
                        ));
                    }
                    cg
                });
                let body = fc.check_block(&tr.body);
                checked_transitions.push(CheckedModelTransition {
                    name: tr.name.clone(),
                    guard,
                    body,
                    span: tr.span,
                });
            }

            let mut checked_symmetry_groups = Vec::with_capacity(model.symmetry_groups.len());
            let mut used_sym_fields: HashSet<String> = HashSet::new();
            for group in &model.symmetry_groups {
                if group.len() < 2 {
                    let span = group.first().map(|(_, s)| *s).unwrap_or(model.span);
                    self.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!(
                            "Model '{}' symmetry group must list at least 2 distinct state fields",
                            model.name
                        ),
                        span,
                    ));
                    continue;
                }
                let mut names = Vec::with_capacity(group.len());
                let mut expected_ty: Option<Type> = None;
                for (fname, fspan) in group {
                    let Some(sf) = state_fields.iter().find(|s| &s.name == fname) else {
                        self.diagnostics.push(Diagnostic::error(
                            "E304",
                            format!(
                                "Unknown state field '{}' in symmetry group of model '{}'",
                                fname, model.name
                            ),
                            *fspan,
                        ));
                        continue;
                    };
                    if !used_sym_fields.insert(fname.clone()) {
                        self.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "Duplicate state field '{}' in symmetry declarations of model '{}'",
                                fname, model.name
                            ),
                            *fspan,
                        ));
                        continue;
                    }
                    if let Some(ref exp) = expected_ty {
                        if *exp != sf.ty && sf.ty != Type::Unknown && *exp != Type::Unknown {
                            self.diagnostics.push(Diagnostic::error(
                                "E303",
                                format!(
                                    "Symmetric state field '{}' has type '{}', expected '{}' to match its symmetry group",
                                    fname, sf.ty, exp
                                ),
                                *fspan,
                            ));
                        }
                    } else {
                        expected_ty = Some(sf.ty.clone());
                    }
                    names.push(fname.clone());
                }
                if names.len() >= 2 {
                    checked_symmetry_groups.push(names);
                }
            }

            checked_models.push(CheckedModel {
                public: model.public,
                name: model.name.clone(),
                state_fields,
                symmetry_groups: checked_symmetry_groups,
                properties: model_props,
                transitions: checked_transitions,
                fairness: model.fairness,
                max_states: model.max_states,
                span: model.span,
            });
        }

        // Check property-based tests.
        let mut checked_properties = Vec::with_capacity(m.properties.len());
        for prop in &m.properties {
            let mut checked_params = Vec::with_capacity(prop.params.len());
            for p in &prop.params {
                let ty = self.resolve_type_in_module(mod_idx, &p.ty);
                let refinement = lookup_type_expr_refinement(&self.scopes[mod_idx], &p.ty);
                let range = p.range.as_ref().and_then(|(lo, hi, inclusive)| {
                    let lo_val = eval_const_int_expr(lo);
                    let hi_val = eval_const_int_expr(hi);
                    match (lo_val, hi_val) {
                        (Some(a), Some(b)) => Some((a, b, *inclusive)),
                        _ => {
                            self.diagnostics.push(Diagnostic::error(
                                "E303",
                                format!(
                                    "Property parameter '{}' range bounds must be integer literals",
                                    p.name
                                ),
                                p.span,
                            ));
                            None
                        }
                    }
                });
                checked_params.push(CheckedPropertyParam {
                    name: p.name.clone(),
                    ty,
                    refinement,
                    range,
                    span: p.span,
                });
            }
            let mut fc = FuncChecker::new(
                self,
                mod_idx,
                Type::Nothing,
                false,
                None,
                self.active_targets.clone(),
                0,
                HashMap::new(),
            );
            for p in &checked_params {
                fc.define_local_with_bounds(
                    p.name.clone(),
                    p.ty.clone(),
                    false,
                    p.refinement.as_ref().and_then(|r| r.int_bounds),
                );
            }
            let body = fc.check_block(&prop.body);
            checked_properties.push(CheckedProperty {
                name: prop.name.clone(),
                params: checked_params,
                trials: prop.trials,
                seed: prop.seed,
                body,
                span: prop.span,
            });
        }

        // Check first-class unit tests (`test "name" { ... }`).
        let mut checked_tests = Vec::with_capacity(m.tests.len());
        for t in &m.tests {
            let mut fc = FuncChecker::new(
                self,
                mod_idx,
                Type::Nothing,
                false,
                None,
                self.active_targets.clone(),
                0,
                HashMap::new(),
            );
            let body = fc.check_block(&t.body);
            checked_tests.push(CheckedTest {
                name: t.name.clone(),
                skip: t.skip,
                tags: t.tags.clone(),
                body,
                span: t.span,
            });
        }

        let loaded_ref = &self.project.modules[mod_idx];
        let external_packages = m
            .externals
            .iter()
            .map(|e| {
                let resolved = loaded_ref.resolved_native_imports.get(&e.package);
                CheckedExternalPackage {
                    target: e.target,
                    package: resolved
                        .map(|r| r.emitted_specifier.clone())
                        .unwrap_or_else(|| e.package.clone()),
                    is_local_native: resolved.is_some(),
                    go_module: e.go_module.clone(),
                    version: e.version.clone(),
                    ts_types_package: e.ts_types_package.clone(),
                    side_effect: e.side_effect,
                    features: e.features.clone(),
                    ts_namespace: e.ts_namespace.clone(),
                    rust_traits: e.rust_traits.clone(),
                }
            })
            .collect();

        let type_aliases = m
            .aliases
            .iter()
            .filter_map(|a| {
                self.exports[mod_idx]
                    .aliases
                    .get(&a.name)
                    .map(|(public, type_params, target, refinement)| CheckedTypeAlias {
                        public: *public,
                        name: a.name.clone(),
                        type_params: type_params.clone(),
                        target: target.clone(),
                        refinement: refinement.clone(),
                    })
            })
            .collect();
        let records = m
            .records
            .iter()
            .filter_map(|r| self.scopes[mod_idx].records.get(&r.name).cloned())
            .collect();
        let choices = m
            .choices
            .iter()
            .filter_map(|c| self.scopes[mod_idx].choices.get(&c.name).cloned())
            .collect();

        let in_place_native_paths: HashMap<String, PathBuf> = loaded_ref
            .resolved_native_imports
            .values()
            .map(|r| (r.emitted_specifier.clone(), r.source_path.clone()))
            .collect();

        let capabilities: Vec<CheckedCapability> = m
            .capabilities
            .iter()
            .filter_map(|c| {
                self.scopes[mod_idx]
                    .capabilities
                    .get(&c.name)
                    .map(|(_, def)| def.clone())
            })
            .collect();

        CheckedModule {
            id: mod_idx,
            name: m.name.clone(),
            source_path: loaded_ref.path.clone(),
            is_transpiled_source: loaded_ref.is_transpiled_source,
            wasm_artifact: None,
            native_bridge: None,
            node_builtin: None,
            local_imports: self.scopes[mod_idx].local_imports.clone(),
            external_packages,
            in_place_native_paths,
            inferred_imports: self.scopes[mod_idx].inferred_imports.clone(),
            external_types: self.scopes[mod_idx].external_types.clone(),
            external_decorators: self.scopes[mod_idx].external_decorators.clone(),
            external_callables: self.scopes[mod_idx].external_callables.clone(),
            type_aliases,
            records,
            choices,
            classes: checked_classes,
            capabilities,
            models: checked_models,
            properties: checked_properties,
            tests: checked_tests,
            functions: checked_functions,
        }
    }

    fn verify_type_available_for_targets(&mut self, ty: &Type, targets: &[Target], span: Span) {
        match ty {
            Type::External { module_id, name, type_args } => {
                for ta in type_args {
                    self.verify_type_available_for_targets(ta, targets, span);
                }
                if let Some(ext_ty) = self.scopes[*module_id].external_types.get(name) {
                    for &t in targets {
                        if !ext_ty.target_types.contains_key(&t) {
                            self.diagnostics.push(Diagnostic::error(
                                "E401",
                                format!(
                                    "External type '{}' is not bound for target '{}'",
                                    name,
                                    t.as_str()
                                ),
                                span,
                            ));
                        }
                    }
                }
            }
            Type::List(inner) | Type::Optional(inner) | Type::Future(inner) | Type::Stream(inner) => {
                self.verify_type_available_for_targets(inner, targets, span);
            }
            Type::Map(k, v) | Type::Result(k, v) => {
                self.verify_type_available_for_targets(k, targets, span);
                self.verify_type_available_for_targets(v, targets, span);
            }
            Type::Function { params, ret } => {
                for p in params {
                    self.verify_type_available_for_targets(p, targets, span);
                }
                self.verify_type_available_for_targets(ret, targets, span);
            }
            _ => {}
        }
    }

    fn check_decorators(
        &mut self,
        mod_idx: usize,
        decs: &[DecoratorCall],
        targets: &[Target],
    ) -> Vec<CheckedDecoratorCall> {
        let mut out = Vec::with_capacity(decs.len());
        for dec in decs {
            let Some(def) = self.scopes[mod_idx]
                .external_decorators
                .get(&dec.name)
                .cloned()
            else {
                self.diagnostics.push(Diagnostic::error(
                    "E304",
                    format!("Undefined decorator '{}'", dec.name),
                    dec.span,
                ));
                continue;
            };
            for &t in targets {
                if !def.target_packages.contains_key(&t) {
                    self.diagnostics.push(Diagnostic::error(
                        "E401",
                        format!(
                            "Decorator '{}' is not bound for target '{}'",
                            dec.name,
                            t.as_str()
                        ),
                        dec.span,
                    ));
                }
            }
            let mut fc = FuncChecker::new(
                self,
                mod_idx,
                Type::Nothing,
                false,
                None,
                targets.to_vec(),
                0,
                HashMap::new(),
            );
            let checked_args = if def.params.is_empty() && !dec.args.is_empty() {
                fc.reject_named_args(&format!("decorator '{}'", dec.name), &dec.args);
                dec.args
                    .iter()
                    .map(|a| fc.check_expr(&a.value, None))
                    .collect()
            } else {
                fc.check_arg_list(&dec.name, &def.params, &dec.args, dec.span)
            };
            out.push(CheckedDecoratorCall {
                name: dec.name.clone(),
                args: checked_args,
                span: dec.span,
            });
        }
        out
    }

    fn lookup_class(&self, module_id: usize, name: &str) -> Option<&ClassSig> {
        self.scopes.get(module_id)?.classes.get(name)
    }

    fn lookup_record(&self, module_id: usize, name: &str) -> Option<&CheckedRecord> {
        self.scopes.get(module_id)?.records.get(name)
    }

    fn lookup_choice(&self, module_id: usize, name: &str) -> Option<&CheckedChoice> {
        self.scopes.get(module_id)?.choices.get(name)
    }

    // --- Maranget usefulness matrix for deep pattern exhaustiveness & dead-arm detection ---

    fn pattern_is_useful(
        &self,
        matrix: &[Vec<CheckedPattern>],
        vector: &[CheckedPattern],
        types: &[Type],
    ) -> bool {
        if vector.is_empty() {
            return matrix.is_empty();
        }
        let first = &vector[0];
        let rest_vec = &vector[1..];
        let ty = &types[0];
        let rest_tys = &types[1..];

        // Expand Or-patterns in vector
        if let CheckedPattern::Or(alts) = first {
            return alts.iter().any(|alt| {
                let mut v = Vec::with_capacity(vector.len());
                v.push(alt.clone());
                v.extend_from_slice(rest_vec);
                self.pattern_is_useful(matrix, &v, types)
            });
        }

        // Expand Or-patterns in column 0 of matrix
        let expanded = expand_matrix_col0(matrix);

        if let Some((ctor, sub_pats, sub_tys)) = self.decompose_pattern(first, ty) {
            let spec_m = self.specialize_matrix(&expanded, &ctor, ty, sub_tys.len());
            let mut new_vec = sub_pats;
            new_vec.extend_from_slice(rest_vec);
            let mut new_tys = sub_tys;
            new_tys.extend_from_slice(rest_tys);
            return self.pattern_is_useful(&spec_m, &new_vec, &new_tys);
        }

        // `first` is Wildcard or Bind
        if let Some(all_ctors) = self.complete_constructors(ty) {
            let mut present = Vec::new();
            for row in &expanded {
                if let Some((c, _, _)) = self.decompose_pattern(&row[0], ty)
                    && !present.contains(&c)
                {
                    present.push(c);
                }
            }
            let is_complete = all_ctors.iter().all(|(c, _)| present.contains(c));
            if is_complete {
                for (ctor, sub_tys) in all_ctors {
                    let spec_m = self.specialize_matrix(&expanded, &ctor, ty, sub_tys.len());
                    let mut new_vec = vec![CheckedPattern::Wildcard; sub_tys.len()];
                    new_vec.extend_from_slice(rest_vec);
                    let mut new_tys = sub_tys;
                    new_tys.extend_from_slice(rest_tys);
                    if self.pattern_is_useful(&spec_m, &new_vec, &new_tys) {
                        return true;
                    }
                }
                return false;
            }
        }

        let def_m = default_matrix(&expanded);
        self.pattern_is_useful(&def_m, rest_vec, rest_tys)
    }

    fn find_missing_pattern(
        &self,
        matrix: &[Vec<CheckedPattern>],
        types: &[Type],
    ) -> Option<String> {
        let witness = self.find_missing_witness(matrix, types)?;
        witness.into_iter().next()
    }

    fn find_missing_witness(
        &self,
        matrix: &[Vec<CheckedPattern>],
        types: &[Type],
    ) -> Option<Vec<String>> {
        if types.is_empty() {
            return if matrix.is_empty() {
                Some(Vec::new())
            } else {
                None
            };
        }
        let expanded = expand_matrix_col0(matrix);
        let ty = &types[0];
        let rest_tys = &types[1..];

        if let Some(all_ctors) = self.complete_constructors(ty) {
            let mut present = Vec::new();
            for row in &expanded {
                if let Some((c, _, _)) = self.decompose_pattern(&row[0], ty)
                    && !present.contains(&c)
                {
                    present.push(c);
                }
            }
            let is_complete = all_ctors.iter().all(|(c, _)| present.contains(c));
            if is_complete {
                for (ctor, sub_tys) in all_ctors {
                    let spec_m = self.specialize_matrix(&expanded, &ctor, ty, sub_tys.len());
                    let mut new_tys = sub_tys.clone();
                    new_tys.extend_from_slice(rest_tys);
                    if let Some(mut sub_w) = self.find_missing_witness(&spec_m, &new_tys) {
                        let tail = sub_w.split_off(sub_tys.len());
                        let formatted = format_ctor_witness(&ctor, &sub_w);
                        let mut out = vec![formatted];
                        out.extend(tail);
                        return Some(out);
                    }
                }
                return None;
            }
            // At least one constructor is missing from col 0: check default matrix first
            let def_m = default_matrix(&expanded);
            if let Some(tail) = self.find_missing_witness(&def_m, rest_tys) {
                let head = if present.is_empty() {
                    "anything else".to_string()
                } else if let Some((missing_c, missing_tys)) =
                    all_ctors.iter().find(|(c, _)| !present.contains(c))
                {
                    let wilds = vec!["_".to_string(); missing_tys.len()];
                    format_ctor_witness(missing_c, &wilds)
                } else {
                    "anything else".to_string()
                };
                let mut out = vec![head];
                out.extend(tail);
                return Some(out);
            }
            return None;
        }

        // Open/infinite domain (`Whole`, `Decimal`, `Text`, `Host`): requires default row coverage
        let def_m = default_matrix(&expanded);
        let tail = self.find_missing_witness(&def_m, rest_tys)?;
        let mut out = vec!["anything else".to_string()];
        out.extend(tail);
        Some(out)
    }

    fn complete_constructors(&self, ty: &Type) -> Option<Vec<(PatCtor, Vec<Type>)>> {
        match ty {
            Type::Flag => Some(vec![
                (PatCtor::Bool(true), vec![]),
                (PatCtor::Bool(false), vec![]),
            ]),
            Type::Optional(inner) => Some(vec![
                (PatCtor::Some, vec![(**inner).clone()]),
                (PatCtor::None, vec![]),
            ]),
            Type::Result(ok, err) => Some(vec![
                (PatCtor::Ok, vec![(**ok).clone()]),
                (PatCtor::Error, vec![(**err).clone()]),
            ]),
            Type::Choice { module_id, name, type_args } => {
                let ch = self.lookup_choice(*module_id, name)?;
                let subst = build_type_bindings(&ch.type_params, type_args);
                Some(
                    ch.variants
                        .iter()
                        .map(|v| {
                            (
                                PatCtor::Variant(v.name.clone()),
                                v.fields
                                    .iter()
                                    .map(|(_, t)| substitute_type(t, &subst))
                                    .collect(),
                            )
                        })
                        .collect(),
                )
            }
            Type::Record { module_id, name, type_args } => {
                let rec = self.lookup_record(*module_id, name)?;
                let subst = build_type_bindings(&rec.type_params, type_args);
                Some(vec![(
                    PatCtor::Record(name.clone()),
                    rec.fields
                        .iter()
                        .map(|(_, t)| substitute_type(t, &subst))
                        .collect(),
                )])
            }
            Type::List(elem) => Some(vec![
                (PatCtor::ListNil, vec![]),
                (PatCtor::ListCons, vec![(**elem).clone(), ty.clone()]),
            ]),
            _ => None,
        }
    }

    fn decompose_pattern(
        &self,
        pat: &CheckedPattern,
        ty: &Type,
    ) -> Option<(PatCtor, Vec<CheckedPattern>, Vec<Type>)> {
        match pat {
            CheckedPattern::Wildcard | CheckedPattern::Bind { .. } => None,
            CheckedPattern::IntLit(v) => Some((PatCtor::Int(*v), vec![], vec![])),
            CheckedPattern::DecimalLit(v) => {
                Some((PatCtor::Decimal(v.to_bits()), vec![], vec![]))
            }
            CheckedPattern::BoolLit(b) => Some((PatCtor::Bool(*b), vec![], vec![])),
            CheckedPattern::StringLit(s) => Some((PatCtor::Str(s.clone()), vec![], vec![])),
            CheckedPattern::None => Some((PatCtor::None, vec![], vec![])),
            CheckedPattern::Some(inner) => {
                let inner_ty = match ty {
                    Type::Optional(t) => (**t).clone(),
                    _ => Type::Unknown,
                };
                Some((PatCtor::Some, vec![(**inner).clone()], vec![inner_ty]))
            }
            CheckedPattern::Ok(inner) => {
                let ok_ty = match ty {
                    Type::Result(o, _) => (**o).clone(),
                    _ => Type::Unknown,
                };
                Some((PatCtor::Ok, vec![(**inner).clone()], vec![ok_ty]))
            }
            CheckedPattern::Error(inner) => {
                let err_ty = match ty {
                    Type::Result(_, e) => (**e).clone(),
                    _ => Type::Unknown,
                };
                Some((PatCtor::Error, vec![(**inner).clone()], vec![err_ty]))
            }
            CheckedPattern::Variant {
                variant_name,
                fields,
                ..
            } => Some((
                PatCtor::Variant(variant_name.clone()),
                fields.iter().map(|(_, _, p)| p.clone()).collect(),
                fields.iter().map(|(_, t, _)| t.clone()).collect(),
            )),
            CheckedPattern::Record {
                module_id,
                record_name,
                fields,
            } => {
                let rec = self.lookup_record(*module_id, record_name)?;
                let mut sub_pats = Vec::with_capacity(rec.fields.len());
                let mut sub_tys = Vec::with_capacity(rec.fields.len());
                for (fname, fty) in &rec.fields {
                    let sub = fields
                        .iter()
                        .find(|(n, _, _)| n == fname)
                        .map(|(_, _, p)| p.clone())
                        .unwrap_or(CheckedPattern::Wildcard);
                    sub_pats.push(sub);
                    sub_tys.push(fty.clone());
                }
                Some((PatCtor::Record(record_name.clone()), sub_pats, sub_tys))
            }
            CheckedPattern::List {
                elem_ty,
                elements,
                rest,
            } => {
                if elements.is_empty() {
                    if rest.is_some() {
                        None // `[then rest]` matches any list
                    } else {
                        Some((PatCtor::ListNil, vec![], vec![]))
                    }
                } else {
                    let head = elements[0].clone();
                    let tail = if elements.len() == 1 && rest.is_some() {
                        CheckedPattern::Wildcard
                    } else {
                        CheckedPattern::List {
                            elem_ty: elem_ty.clone(),
                            elements: elements[1..].to_vec(),
                            rest: rest.clone(),
                        }
                    };
                    Some((
                        PatCtor::ListCons,
                        vec![head, tail],
                        vec![elem_ty.clone(), Type::List(Box::new(elem_ty.clone()))],
                    ))
                }
            }
            CheckedPattern::Or(_) => None,
        }
    }

    fn specialize_matrix(
        &self,
        matrix: &[Vec<CheckedPattern>],
        ctor: &PatCtor,
        ty: &Type,
        arity: usize,
    ) -> Vec<Vec<CheckedPattern>> {
        let mut out = Vec::new();
        for row in matrix {
            if let Some((c, sub_pats, _)) = self.decompose_pattern(&row[0], ty) {
                if &c == ctor {
                    let mut new_row = sub_pats;
                    new_row.extend_from_slice(&row[1..]);
                    out.push(new_row);
                }
            } else {
                // Wildcard or Bind matches every constructor
                let mut new_row = vec![CheckedPattern::Wildcard; arity];
                new_row.extend_from_slice(&row[1..]);
                out.push(new_row);
            }
        }
        out
    }
}

struct FuncChecker<'a, 'b> {
    checker: &'b mut ProjectChecker<'a>,
    mod_idx: usize,
    expected_return: Type,
    inferred_return: Option<Type>,
    in_async: bool,
    in_pure: bool,
    available_caps: HashSet<String>,
    /// Active `handle` handler continuation context: `(op_return_ty, handle_result_ty)`.
    resume_ctx: Option<(Type, Type)>,
    yield_type: Option<Type>,
    required_targets: Vec<Target>,
    self_fields: HashMap<String, Type>,
    scopes: Vec<HashMap<String, LocalBinding>>,
    loop_depth: usize,
    /// Scope depth at which the current innermost loop started (for affine move-in-loop checks).
    loop_scope_depths: Vec<usize>,
    /// Variables currently being iterated over (cannot be mutated inside the loop: E318).
    iterated_vars: Vec<String>,
    /// Affine external handles that have been consumed/moved (E317).
    moved_externals: HashMap<String, Span>,
    /// When inside a lambda, variables defined at depth < `capture_boundary_depth` are captured.
    capture_boundary_depth: usize,
    captures: BTreeMap<String, Type>,
}

impl<'a, 'b> FuncChecker<'a, 'b> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        checker: &'b mut ProjectChecker<'a>,
        mod_idx: usize,
        expected_return: Type,
        in_async: bool,
        yield_type: Option<Type>,
        required_targets: Vec<Target>,
        capture_boundary_depth: usize,
        self_fields: HashMap<String, Type>,
    ) -> Self {
        Self {
            checker,
            mod_idx,
            expected_return,
            inferred_return: None,
            in_async,
            in_pure: false,
            available_caps: HashSet::new(),
            resume_ctx: None,
            yield_type,
            required_targets,
            self_fields,
            scopes: vec![HashMap::new()],
            loop_depth: 0,
            loop_scope_depths: Vec::new(),
            iterated_vars: Vec::new(),
            moved_externals: HashMap::new(),
            capture_boundary_depth,
            captures: BTreeMap::new(),
        }
    }

    fn is_affine_type(&self, ty: &Type) -> bool {
        let mut visiting = HashSet::new();
        self.is_affine_type_inner(ty, &mut visiting)
    }

    fn is_affine_type_inner(&self, ty: &Type, visiting: &mut HashSet<(usize, String)>) -> bool {
        match ty {
            Type::External { .. } | Type::Stream(_) => true,
            Type::List(t) | Type::Optional(t) => self.is_affine_type_inner(t, visiting),
            Type::Map(k, v) | Type::Result(k, v) => {
                self.is_affine_type_inner(k, visiting) || self.is_affine_type_inner(v, visiting)
            }
            Type::Record { module_id, name, type_args } => {
                if !visiting.insert((*module_id, name.clone())) {
                    return false;
                }
                let res = type_args.iter().any(|t| self.is_affine_type_inner(t, visiting))
                    || self
                        .checker
                        .lookup_record(*module_id, name)
                        .is_some_and(|r| {
                            r.fields
                                .iter()
                                .any(|(_, ft)| self.is_affine_type_inner(ft, visiting))
                        });
                visiting.remove(&(*module_id, name.clone()));
                res
            }
            Type::Choice { module_id, name, type_args } => {
                if !visiting.insert((*module_id, name.clone())) {
                    return false;
                }
                let res = type_args.iter().any(|t| self.is_affine_type_inner(t, visiting))
                    || self
                        .checker
                        .lookup_choice(*module_id, name)
                        .is_some_and(|c| {
                            c.variants.iter().any(|v| {
                                v.fields
                                    .iter()
                                    .any(|(_, ft)| self.is_affine_type_inner(ft, visiting))
                            })
                        });
                visiting.remove(&(*module_id, name.clone()));
                res
            }
            _ => false,
        }
    }

    fn check_mutation_allowed(&mut self, name: &str, binding: &LocalBinding, span: Span) {
        if !binding.mutable {
            self.checker.diagnostics.push(
                Diagnostic::error(
                    "E305",
                    format!("Cannot mutate immutable variable '{}'", name),
                    span,
                )
                .with_hint(format!("Declare it with 'var {} = ...'", name)),
            );
        }
        if binding.depth < self.capture_boundary_depth {
            self.checker.diagnostics.push(
                Diagnostic::error(
                    "E316",
                    format!(
                        "Cannot mutate captured outer variable '{}' inside a lambda",
                        name
                    ),
                    span,
                )
                .with_hint("Return a new value from the lambda instead of mutating outer state"),
            );
        }
        if self.iterated_vars.iter().any(|v| v == name) {
            self.checker.diagnostics.push(
                Diagnostic::error(
                    "E318",
                    format!(
                        "Cannot mutate '{}' while iterating over it",
                        name
                    ),
                    span,
                )
                .with_hint("Collect updates into a separate 'var' collection and apply them after the loop"),
            );
        }
    }

    fn check_affine_use(&mut self, name: &str, binding: &LocalBinding, borrowed: bool, span: Span) {
        if !self.is_affine_type(&binding.ty) {
            return;
        }
        if self.moved_externals.contains_key(name) {
            self.checker.diagnostics.push(
                Diagnostic::error(
                    "E317",
                    format!(
                        "Single-use value '{}' was already moved and cannot be used again",
                        name
                    ),
                    span,
                )
                .with_hint("Use a 'borrowed' parameter binding if the external call only reads the handle"),
            );
            return;
        }
        if !borrowed {
            if let Some(&loop_start_depth) = self.loop_scope_depths.last()
                && binding.depth < loop_start_depth
            {
                self.checker.diagnostics.push(
                    Diagnostic::error(
                        "E317",
                        format!(
                            "Cannot consume outer single-use value '{}' inside a loop (would move on first iteration)",
                            name
                        ),
                        span,
                    )
                    .with_hint("Mark the external parameter as 'borrowed' or create the value inside the loop"),
                );
                return;
            }
            if binding.depth < self.capture_boundary_depth {
                self.checker.diagnostics.push(
                    Diagnostic::error(
                        "E317",
                        format!(
                            "Cannot consume captured single-use value '{}' inside a lambda",
                            name
                        ),
                        span,
                    )
                    .with_hint("Mark the external parameter as 'borrowed' or pass the value directly"),
                );
                return;
            }
            self.moved_externals.insert(name.to_string(), span);
        }
    }

    fn push_scope(&mut self) {
        self.scopes.push(HashMap::new());
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    fn define_local(&mut self, name: String, ty: Type, mutable: bool) {
        self.define_local_with_bounds(name, ty, mutable, None);
    }

    fn define_local_with_bounds(
        &mut self,
        name: String,
        ty: Type,
        mutable: bool,
        int_bounds: Option<(i64, i64)>,
    ) {
        let depth = self.scopes.len().saturating_sub(1);
        if let Some(top) = self.scopes.last_mut() {
            top.insert(
                name,
                LocalBinding {
                    ty,
                    mutable,
                    depth,
                    int_bounds,
                },
            );
        }
    }

    fn lookup_local(&mut self, name: &str) -> Option<LocalBinding> {
        for scope in self.scopes.iter().rev() {
            if let Some(b) = scope.get(name) {
                let binding = b.clone();
                if binding.depth < self.capture_boundary_depth {
                    self.captures.insert(name.to_string(), binding.ty.clone());
                }
                return Some(binding);
            }
        }
        None
    }

    fn check_block(&mut self, block: &Block) -> Vec<CheckedStmt> {
        self.push_scope();
        let out = self.check_stmts_in_current_scope(&block.stmts);
        self.pop_scope();
        out
    }

    fn check_stmts_in_current_scope(&mut self, stmts: &[Stmt]) -> Vec<CheckedStmt> {
        let mut out = Vec::with_capacity(stmts.len());
        let mut i = 0usize;
        while i < stmts.len() {
            let stmt = &stmts[i];
            let tail = &stmts[i + 1..];

            if let StmtKind::IfPattern {
                subject,
                kind,
                binding,
                binding_span,
                then_block,
                else_branch,
            } = &stmt.kind
            {
                let (checked, consumed_tail) = self.check_if_pattern_with_tail(
                    subject,
                    *kind,
                    binding,
                    *binding_span,
                    then_block,
                    else_branch.as_ref(),
                    tail,
                    stmt.span,
                );
                out.push(checked);
                if consumed_tail {
                    break;
                }
                i += 1;
                continue;
            }

            if let StmtKind::If {
                condition,
                then_block,
                else_branch,
            } = &stmt.kind
            {
                if let Some((checked, consumed_tail)) = self.try_check_narrowed_if_stmt(
                    condition,
                    then_block,
                    else_branch.as_ref(),
                    tail,
                    stmt.span,
                ) {
                    out.push(checked);
                    if consumed_tail {
                        break;
                    }
                    i += 1;
                    continue;
                }
            }

            if let Some(cs) = self.check_stmt(stmt) {
                out.push(cs);
            }
            i += 1;
        }
        out
    }

    fn check_else_branch_stmts(&mut self, else_branch: Option<&ElseBranch>) -> Vec<CheckedStmt> {
        match else_branch {
            Some(ElseBranch::Else(b)) => self.check_block(b),
            Some(ElseBranch::ElseIf(elif)) => self.check_stmts_in_current_scope(&[(**elif).clone()]),
            None => Vec::new(),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_if_pattern_with_tail(
        &mut self,
        subject: &Expr,
        kind: IfPatternKind,
        binding: &str,
        _binding_span: Span,
        then_block: &Block,
        else_branch: Option<&ElseBranch>,
        tail: &[Stmt],
        span: Span,
    ) -> (CheckedStmt, bool) {
        let checked_subj = self.check_expr(subject, None);
        let immutable_local_name = match &subject.kind {
            ExprKind::Ident(name) => self
                .lookup_local(name)
                .filter(|b| !b.mutable)
                .map(|_| name.clone()),
            _ => None,
        };

        match kind {
            IfPatternKind::HasValue => {
                let inner_ty = match checked_subj.ty.clone() {
                    Type::Optional(t) => *t,
                    Type::Unknown => Type::Unknown,
                    other => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "'if ... has value {}' requires an optional value, found '{}'",
                                binding, other
                            ),
                            subject.span,
                        ));
                        Type::Unknown
                    }
                };
                self.push_scope();
                self.define_local(binding.to_string(), inner_ty.clone(), false);
                let then_stmts = self.check_stmts_in_current_scope(&then_block.stmts);
                self.pop_scope();
                let else_stmts = self.check_else_branch_stmts(else_branch);
                let arms = vec![
                    CheckedMatchArm {
                        pattern: CheckedPattern::Some(Box::new(CheckedPattern::Bind {
                            name: binding.to_string(),
                            ty: inner_ty,
                        })),
                        guard: None,
                        body: then_stmts,
                    },
                    CheckedMatchArm {
                        pattern: CheckedPattern::None,
                        guard: None,
                        body: else_stmts,
                    },
                ];
                (
                    CheckedStmt {
                        kind: CheckedStmtKind::Match {
                            subject: checked_subj,
                            arms,
                        },
                        span,
                    },
                    false,
                )
            }
            IfPatternKind::SucceedsWith => {
                let ok_ty = match checked_subj.ty.clone() {
                    Type::Result(ok, _) => *ok,
                    Type::Unknown => Type::Unknown,
                    other => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "'if ... succeeds with {}' requires a fallible Result, found '{}'",
                                binding, other
                            ),
                            subject.span,
                        ));
                        Type::Unknown
                    }
                };
                self.push_scope();
                self.define_local(binding.to_string(), ok_ty.clone(), false);
                let then_stmts = self.check_stmts_in_current_scope(&then_block.stmts);
                self.pop_scope();
                let else_stmts = self.check_else_branch_stmts(else_branch);
                let arms = vec![
                    CheckedMatchArm {
                        pattern: CheckedPattern::Ok(Box::new(CheckedPattern::Bind {
                            name: binding.to_string(),
                            ty: ok_ty,
                        })),
                        guard: None,
                        body: then_stmts,
                    },
                    CheckedMatchArm {
                        pattern: CheckedPattern::Error(Box::new(CheckedPattern::Wildcard)),
                        guard: None,
                        body: else_stmts,
                    },
                ];
                (
                    CheckedStmt {
                        kind: CheckedStmtKind::Match {
                            subject: checked_subj,
                            arms,
                        },
                        span,
                    },
                    false,
                )
            }
            IfPatternKind::FailsWith => {
                let (ok_ty, err_ty) = match checked_subj.ty.clone() {
                    Type::Result(ok, err) => (*ok, *err),
                    Type::Unknown => (Type::Unknown, Type::Unknown),
                    other => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "'if ... fails with {}' requires a fallible Result, found '{}'",
                                binding, other
                            ),
                            subject.span,
                        ));
                        (Type::Unknown, Type::Unknown)
                    }
                };
                self.push_scope();
                self.define_local(binding.to_string(), err_ty.clone(), false);
                let then_stmts = self.check_stmts_in_current_scope(&then_block.stmts);
                self.pop_scope();

                if else_branch.is_some() {
                    if let Some(var_name) = immutable_local_name {
                        self.push_scope();
                        self.define_local(var_name.clone(), ok_ty.clone(), false);
                        let else_stmts = self.check_else_branch_stmts(else_branch);
                        self.pop_scope();
                        let arms = vec![
                            CheckedMatchArm {
                                pattern: CheckedPattern::Error(Box::new(CheckedPattern::Bind {
                                    name: binding.to_string(),
                                    ty: err_ty,
                                })),
                                guard: None,
                                body: then_stmts,
                            },
                            CheckedMatchArm {
                                pattern: CheckedPattern::Ok(Box::new(CheckedPattern::Bind {
                                    name: var_name,
                                    ty: ok_ty,
                                })),
                                guard: None,
                                body: else_stmts,
                            },
                        ];
                        return (
                            CheckedStmt {
                                kind: CheckedStmtKind::Match {
                                    subject: checked_subj,
                                    arms,
                                },
                                span,
                            },
                            false,
                        );
                    }
                    let else_stmts = self.check_else_branch_stmts(else_branch);
                    let arms = vec![
                        CheckedMatchArm {
                            pattern: CheckedPattern::Error(Box::new(CheckedPattern::Bind {
                                name: binding.to_string(),
                                ty: err_ty,
                            })),
                            guard: None,
                            body: then_stmts,
                        },
                        CheckedMatchArm {
                            pattern: CheckedPattern::Ok(Box::new(CheckedPattern::Wildcard)),
                            guard: None,
                            body: else_stmts,
                        },
                    ];
                    return (
                        CheckedStmt {
                            kind: CheckedStmtKind::Match {
                                subject: checked_subj,
                                arms,
                            },
                            span,
                        },
                        false,
                    );
                }

                // No `else` branch: if the error branch unconditionally exits and the subject
                // is an immutable local variable, narrow it to `ok_ty` for the remainder of the block!
                if stmts_always_exit(&then_stmts)
                    && !tail.is_empty()
                    && let Some(var_name) = immutable_local_name
                {
                    self.push_scope();
                    self.define_local(var_name.clone(), ok_ty.clone(), false);
                    let rest_stmts = self.check_stmts_in_current_scope(tail);
                    self.pop_scope();
                    let arms = vec![
                        CheckedMatchArm {
                            pattern: CheckedPattern::Error(Box::new(CheckedPattern::Bind {
                                name: binding.to_string(),
                                ty: err_ty,
                            })),
                            guard: None,
                            body: then_stmts,
                        },
                        CheckedMatchArm {
                            pattern: CheckedPattern::Ok(Box::new(CheckedPattern::Bind {
                                name: var_name,
                                ty: ok_ty,
                            })),
                            guard: None,
                            body: rest_stmts,
                        },
                    ];
                    return (
                        CheckedStmt {
                            kind: CheckedStmtKind::Match {
                                subject: checked_subj,
                                arms,
                            },
                            span,
                        },
                        true,
                    );
                }

                let arms = vec![
                    CheckedMatchArm {
                        pattern: CheckedPattern::Error(Box::new(CheckedPattern::Bind {
                            name: binding.to_string(),
                            ty: err_ty,
                        })),
                        guard: None,
                        body: then_stmts,
                    },
                    CheckedMatchArm {
                        pattern: CheckedPattern::Ok(Box::new(CheckedPattern::Wildcard)),
                        guard: None,
                        body: Vec::new(),
                    },
                ];
                (
                    CheckedStmt {
                        kind: CheckedStmtKind::Match {
                            subject: checked_subj,
                            arms,
                        },
                        span,
                    },
                    false,
                )
            }
        }
    }

    fn try_check_narrowed_if_stmt(
        &mut self,
        condition: &Expr,
        then_block: &Block,
        else_branch: Option<&ElseBranch>,
        tail: &[Stmt],
        span: Span,
    ) -> Option<(CheckedStmt, bool)> {
        let info = extract_opt_narrowing(condition)?;
        let binding = self.lookup_local(&info.var_name)?;
        if binding.mutable {
            return None;
        }
        let Type::Optional(inner_ty) = binding.ty.clone() else {
            return None;
        };
        let checked_subj = CheckedExpr {
            kind: CheckedExprKind::LocalVar(info.var_name.clone()),
            ty: binding.ty,
            span: info.var_span,
        };

        if info.positive {
            // `if x exists [and extra] { then } [otherwise { else }]`
            self.push_scope();
            self.define_local(info.var_name.clone(), (*inner_ty).clone(), false);
            let guard = info.extra_guard.map(|g_expr| {
                let g = self.check_expr(g_expr, Some(&Type::Flag));
                if g.ty != Type::Flag && g.ty != Type::Unknown {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("Logical operator requires 'Boolean', found '{}'", g.ty),
                        g_expr.span,
                    ));
                }
                g
            });
            let then_stmts = self.check_stmts_in_current_scope(&then_block.stmts);
            self.pop_scope();
            let else_stmts = self.check_else_branch_stmts(else_branch);
            let fallback_pat = if guard.is_some() {
                CheckedPattern::Wildcard
            } else {
                CheckedPattern::None
            };
            let arms = vec![
                CheckedMatchArm {
                    pattern: CheckedPattern::Some(Box::new(CheckedPattern::Bind {
                        name: info.var_name,
                        ty: *inner_ty,
                    })),
                    guard,
                    body: then_stmts,
                },
                CheckedMatchArm {
                    pattern: fallback_pat,
                    guard: None,
                    body: else_stmts,
                },
            ];
            return Some((
                CheckedStmt {
                    kind: CheckedStmtKind::Match {
                        subject: checked_subj,
                        arms,
                    },
                    span,
                },
                false,
            ));
        }

        // Negative narrowing: `if x is missing` / `if not (x exists)` / `require x exists, otherwise ...`
        if info.extra_guard.is_some() {
            return None;
        }
        let then_stmts = self.check_block(then_block);
        if else_branch.is_some() {
            self.push_scope();
            self.define_local(info.var_name.clone(), (*inner_ty).clone(), false);
            let else_stmts = self.check_else_branch_stmts(else_branch);
            self.pop_scope();
            let arms = vec![
                CheckedMatchArm {
                    pattern: CheckedPattern::None,
                    guard: None,
                    body: then_stmts,
                },
                CheckedMatchArm {
                    pattern: CheckedPattern::Some(Box::new(CheckedPattern::Bind {
                        name: info.var_name,
                        ty: *inner_ty,
                    })),
                    guard: None,
                    body: else_stmts,
                },
            ];
            return Some((
                CheckedStmt {
                    kind: CheckedStmtKind::Match {
                        subject: checked_subj,
                        arms,
                    },
                    span,
                },
                false,
            ));
        }
        if stmts_always_exit(&then_stmts) && !tail.is_empty() {
            self.push_scope();
            self.define_local(info.var_name.clone(), (*inner_ty).clone(), false);
            let rest_stmts = self.check_stmts_in_current_scope(tail);
            self.pop_scope();
            let arms = vec![
                CheckedMatchArm {
                    pattern: CheckedPattern::None,
                    guard: None,
                    body: then_stmts,
                },
                CheckedMatchArm {
                    pattern: CheckedPattern::Some(Box::new(CheckedPattern::Bind {
                        name: info.var_name,
                        ty: *inner_ty,
                    })),
                    guard: None,
                    body: rest_stmts,
                },
            ];
            return Some((
                CheckedStmt {
                    kind: CheckedStmtKind::Match {
                        subject: checked_subj,
                        arms,
                    },
                    span,
                },
                true,
            ));
        }
        None
    }

    fn check_stmt(&mut self, stmt: &Stmt) -> Option<CheckedStmt> {
        let kind = match &stmt.kind {
            StmtKind::Let {
                name,
                mutable,
                ty,
                value,
            } => {
                // Reassignment `x = expr` when `x` is an already-declared `var` (mutable) binding
                if !*mutable
                    && ty.is_none()
                    && let Some(existing) = self.lookup_local(name)
                    && existing.mutable
                {
                    self.check_mutation_allowed(name, &existing, stmt.span);
                    let mut val = self.check_expr(value, Some(&existing.ty));
                    if !types_compatible(&existing.ty, &val.ty) {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "Cannot assign value of type '{}' to '{}' of type '{}'",
                                val.ty, name, existing.ty
                            ),
                            value.span,
                        ));
                    } else {
                        patch_expr_type(&mut val, &existing.ty);
                    }
                    self.moved_externals.remove(name);
                    return Some(CheckedStmt {
                        kind: CheckedStmtKind::Set {
                            name: name.clone(),
                            value: val,
                        },
                        span: stmt.span,
                    });
                }
                let annotated = ty
                    .as_ref()
                    .map(|t| self.checker.resolve_type_in_module(self.mod_idx, t));
                if let Some(ref ann) = annotated {
                    self.checker.verify_type_available_for_targets(
                        ann,
                        &self.required_targets,
                        stmt.span,
                    );
                }
                let mut val = self.check_expr(value, annotated.as_ref());
                let final_ty = if let Some(ann) = annotated {
                    if !types_compatible(&ann, &val.ty) {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "Cannot assign value of type '{}' to '{}' of type '{}'",
                                val.ty, name, ann
                            ),
                            value.span,
                        ));
                    } else {
                        patch_expr_type(&mut val, &ann);
                    }
                    ann
                } else {
                    if val.ty.contains_unknown() {
                        self.checker.diagnostics.push(
                            Diagnostic::error(
                                "E315",
                                format!("Could not infer type of '{}'", name),
                                stmt.span,
                            )
                            .with_hint("Add an explicit type annotation, e.g. 'let items: List<Text> = []'"),
                        );
                    }
                    val.ty.clone()
                };
                self.define_local(name.clone(), final_ty.clone(), *mutable);
                CheckedStmtKind::Let {
                    name: name.clone(),
                    mutable: *mutable,
                    ty: final_ty,
                    value: val,
                }
            }
            StmtKind::LetMatch {
                name,
                mutable,
                ty,
                subject,
                arms,
            } => self.check_let_match_stmt(name, *mutable, ty.as_ref(), subject, arms, stmt.span)?,
            StmtKind::LetOrReturn {
                name,
                mutable,
                ty,
                value,
                fallback,
            } => self.check_let_or_return_stmt(
                name,
                *mutable,
                ty.as_ref(),
                value,
                fallback,
                stmt.span,
            )?,
            StmtKind::Always(expr) => {
                let call = self.check_expr(expr, None);
                let is_async = matches!(&call.ty,Type::Future(t) if **t==Type::Nothing);
                if self.scopes.len() != 2
                    || self.loop_depth != 0
                    || self.yield_type.is_some()
                    || !matches!(
                        call.kind,
                        CheckedExprKind::Call {
                            callee: CallTarget::ModuleFunc { .. },
                            ..
                        }
                    )
                    || !(call.ty == Type::Nothing || is_async && self.in_async)
                {
                    self.checker.diagnostics.push(Diagnostic::error("E303","'always' needs a direct cleanup function returning Nothing in the outer function body. Async cleanup requires an async function.",stmt.span));
                }
                CheckedStmtKind::Always(call)
            }
            StmtKind::Prove(expr) => {
                let checked = self.check_expr(expr, Some(&Type::Flag));
                if checked.ty != Type::Flag && checked.ty != Type::Unknown {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("'prove' / 'ensure' statement requires 'Boolean', found '{}'", checked.ty),
                        expr.span,
                    ));
                }
                CheckedStmtKind::Prove(checked)
            }
            StmtKind::Provide { bindings, body } => {
                if self.in_pure {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E326",
                        "Cannot use 'provide' inside a 'pure' function",
                        stmt.span,
                    ));
                }
                let mut caps = Vec::with_capacity(bindings.len());
                let mut checked_bindings = Vec::with_capacity(bindings.len());
                for binding in bindings {
                    caps.push(binding.capability.clone());
                    let declared = self.checker.scopes[self.mod_idx]
                        .capabilities
                        .get(&binding.capability)
                        .cloned();
                    if let Some((cap_mod_id, cap_def)) = declared {
                        if !cap_def.methods.is_empty() && binding.handlers.is_empty() {
                            self.checker.diagnostics.push(
                                Diagnostic::error(
                                    "E325",
                                    format!(
                                        "Capability '{}' defines {} method(s) and requires runtime handlers",
                                        cap_def.name,
                                        cap_def.methods.len()
                                    ),
                                    binding.span,
                                )
                                .with_hint(format!(
                                    "Provide handlers using 'provide {{ {}: {{ function ... }} }} {{ ... }}'",
                                    cap_def.name
                                )),
                            );
                        }
                        let mut checked_handlers = Vec::new();
                        let mut provided_names = HashSet::new();
                        for h in &binding.handlers {
                            provided_names.insert(h.name.clone());
                            let Some(spec) = cap_def.methods.iter().find(|m| m.name == h.name) else {
                                self.checker.diagnostics.push(Diagnostic::error(
                                    "E304",
                                    format!(
                                        "Capability '{}' has no method named '{}'",
                                        cap_def.name, h.name
                                    ),
                                    h.span,
                                ));
                                continue;
                            };
                            if h.params.len() != spec.params.len() {
                                self.checker.diagnostics.push(Diagnostic::error(
                                    "E303",
                                    format!(
                                        "Handler for '{}.{}' expects {} parameter(s), found {}",
                                        cap_def.name,
                                        spec.name,
                                        spec.params.len(),
                                        h.params.len()
                                    ),
                                    h.span,
                                ));
                            }
                            let mut resolved_params = Vec::with_capacity(h.params.len());
                            for (idx, hp) in h.params.iter().enumerate() {
                                let spec_ty = spec
                                    .params
                                    .get(idx)
                                    .map(|(_, t)| t.clone())
                                    .unwrap_or(Type::Unknown);
                                let pty = match &hp.ty.kind {
                                    TypeExprKind::Named(n) if n == "Unknown" => spec_ty.clone(),
                                    _ => {
                                        let explicit = self
                                            .checker
                                            .resolve_type_in_module(self.mod_idx, &hp.ty);
                                        if !types_compatible(&spec_ty, &explicit) {
                                            self.checker.diagnostics.push(Diagnostic::error(
                                                "E303",
                                                format!(
                                                    "Parameter '{}' of handler '{}.{}' expected '{}', found '{}'",
                                                    hp.name, cap_def.name, spec.name, spec_ty, explicit
                                                ),
                                                hp.span,
                                            ));
                                        }
                                        explicit
                                    }
                                };
                                resolved_params.push((hp.name.clone(), pty));
                            }
                            let ret_ty = if let Some(ref rt) = h.return_type {
                                let explicit = self.checker.resolve_type_in_module(self.mod_idx, rt);
                                if !types_compatible(&spec.return_type, &explicit) {
                                    self.checker.diagnostics.push(Diagnostic::error(
                                        "E303",
                                        format!(
                                            "Return type of handler '{}.{}' expected '{}', found '{}'",
                                            cap_def.name, spec.name, spec.return_type, explicit
                                        ),
                                        rt.span,
                                    ));
                                }
                                explicit
                            } else {
                                spec.return_type.clone()
                            };

                            let prev_expected_ret = self.expected_return.clone();
                            let prev_inferred_ret = self.inferred_return.take();
                            let prev_loop = self.loop_depth;
                            self.expected_return = ret_ty.clone();
                            self.loop_depth = 0;
                            self.push_scope();
                            for (pname, pty) in &resolved_params {
                                self.define_local(pname.clone(), pty.clone(), false);
                            }
                            let mut hbody = self.check_block_inner(&h.body);
                            patch_block_return_type(&mut hbody, &ret_ty);
                            if ret_ty != Type::Nothing && !block_always_returns(&hbody) {
                                self.checker.diagnostics.push(Diagnostic::error(
                                    "E312",
                                    format!(
                                        "Handler '{}.{}' must return '{}' on all paths",
                                        cap_def.name, spec.name, ret_ty
                                    ),
                                    h.body.span,
                                ));
                            }
                            self.pop_scope();
                            self.expected_return = prev_expected_ret;
                            self.inferred_return = prev_inferred_ret;
                            self.loop_depth = prev_loop;

                            checked_handlers.push(CheckedCapabilityHandlerMethod {
                                name: spec.name.clone(),
                                params: resolved_params,
                                return_type: ret_ty,
                                body: hbody,
                                span: h.span,
                            });
                        }
                        for spec in &cap_def.methods {
                            if !provided_names.contains(&spec.name) {
                                self.checker.diagnostics.push(Diagnostic::error(
                                    "E325",
                                    format!(
                                        "Missing handler for method '{}.{}' in 'provide'",
                                        cap_def.name, spec.name
                                    ),
                                    binding.span,
                                ));
                            }
                        }
                        checked_bindings.push(CheckedProvideBinding {
                            capability: cap_def.name.clone(),
                            module_id: Some(cap_mod_id),
                            handlers: checked_handlers,
                            span: binding.span,
                        });
                    } else {
                        if !binding.handlers.is_empty() {
                            self.checker.diagnostics.push(Diagnostic::error(
                                "E304",
                                format!(
                                    "Undeclared capability '{}' cannot accept method handlers; declare 'capability {} {{ ... }}' first",
                                    binding.capability, binding.capability
                                ),
                                binding.span,
                            ));
                        }
                        checked_bindings.push(CheckedProvideBinding {
                            capability: binding.capability.clone(),
                            module_id: None,
                            handlers: Vec::new(),
                            span: binding.span,
                        });
                    }
                }
                let prev_caps = self.available_caps.clone();
                for c in &caps {
                    self.available_caps.insert(c.clone());
                }
                let checked_body = self.check_block(body);
                self.available_caps = prev_caps;
                CheckedStmtKind::Provide {
                    capabilities: caps,
                    bindings: checked_bindings,
                    body: checked_body,
                }
            }
            StmtKind::Together(tasks) => {
                let mut names = HashSet::new();
                let mut checked = vec![];
                for (name, expr) in tasks {
                    if !names.insert(name) || self.lookup_local_depth(name).is_some() {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!("Duplicate binding '{name}' in 'together'"),
                            expr.span,
                        ));
                    }
                    let (call, ty) = self.check_task(expr);
                    checked.push((name.clone(), call, ty));
                }
                for (name, _, ty) in &checked {
                    self.define_local(name.clone(), ty.clone(), false);
                }
                CheckedStmtKind::Together(checked.into_iter().map(|(n, c, _)| (n, c)).collect())
            }
            StmtKind::Race {
                name,
                mutable,
                ty,
                branches,
            } => {
                if branches.is_empty() {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E319",
                        "'race' requires at least one branch",
                        stmt.span,
                    ));
                }
                let expected = ty
                    .as_ref()
                    .map(|t| self.checker.resolve_type_in_module(self.mod_idx, t));
                let mut unified = expected.clone().unwrap_or(Type::Unknown);
                let mut checked_branches = Vec::with_capacity(branches.len());
                for (label, expr) in branches {
                    let mut c = self.check_expr(expr, expected.as_ref());
                    let branch_ty = match &c.ty {
                        Type::Future(inner) if self.in_async => inner.as_ref().clone(),
                        other => other.clone(),
                    };
                    if unified == Type::Unknown {
                        unified = branch_ty;
                    } else if !types_compatible(&unified, &branch_ty) {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "Race branch has type '{}', expected '{}'",
                                branch_ty, unified
                            ),
                            expr.span,
                        ));
                    } else if !matches!(c.ty, Type::Future(_)) {
                        patch_expr_type(&mut c, &unified);
                    }
                    checked_branches.push((label.clone(), c));
                }
                self.define_local(name.clone(), unified.clone(), *mutable);
                CheckedStmtKind::Race {
                    name: name.clone(),
                    mutable: *mutable,
                    ty: unified,
                    branches: checked_branches,
                }
            }
            StmtKind::Discard(expr) => {
                let checked = self.check_expr(expr, None);
                CheckedStmtKind::Discard(checked)
            }
            StmtKind::Consume(expr) => {
                let checked = self.check_expr(expr, None);
                CheckedStmtKind::Consume(checked)
            }
            StmtKind::Set { name, value } => {
                let Some(binding) = self.lookup_local(name) else {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E304",
                        format!("Unknown variable '{}'", name),
                        stmt.span,
                    ));
                    return None;
                };
                self.check_mutation_allowed(name, &binding, stmt.span);
                let mut val = self.check_expr(value, Some(&binding.ty));
                if !types_compatible(&binding.ty, &val.ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!(
                            "Cannot set '{}' (type '{}') to value of type '{}'",
                            name, binding.ty, val.ty
                        ),
                        value.span,
                    ));
                } else {
                    patch_expr_type(&mut val, &binding.ty);
                }
                self.moved_externals.remove(name);
                CheckedStmtKind::Set {
                    name: name.clone(),
                    value: val,
                }
            }
            StmtKind::Append { value, target } => {
                let Some(binding) = self.lookup_local(target) else {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E304",
                        format!("Unknown list variable '{}'", target),
                        stmt.span,
                    ));
                    return None;
                };
                self.check_mutation_allowed(target, &binding, stmt.span);
                let elem_ty = match binding.ty {
                    Type::List(inner) => *inner,
                    other => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!("Cannot append to '{}' of type '{}' (expected List)", target, other),
                            stmt.span,
                        ));
                        Type::Unknown
                    }
                };
                let mut val = self.check_expr(value, Some(&elem_ty));
                if !types_compatible(&elem_ty, &val.ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!(
                            "Cannot append value of type '{}' to list of '{}'",
                            val.ty, elem_ty
                        ),
                        value.span,
                    ));
                } else {
                    patch_expr_type(&mut val, &elem_ty);
                }
                CheckedStmtKind::Append {
                    value: val,
                    target: target.clone(),
                    elem_ty,
                }
            }
            StmtKind::Put { value, key, target } => {
                let Some(binding) = self.lookup_local(target) else {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E304",
                        format!("Unknown collection variable '{}'", target),
                        stmt.span,
                    ));
                    return None;
                };
                self.check_mutation_allowed(target, &binding, stmt.span);
                let (key_ty, val_ty, is_list) = match binding.ty {
                    Type::Map(k, v) => (*k, *v, false),
                    Type::List(elem) => (Type::Whole, *elem, true),
                    other => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "Cannot index-assign into '{}' of type '{}' (expected Map or List)",
                                target, other
                            ),
                            stmt.span,
                        ));
                        (Type::Unknown, Type::Unknown, false)
                    }
                };
                let mut checked_key = self.check_expr(key, Some(&key_ty));
                let mut checked_val = self.check_expr(value, Some(&val_ty));
                if !types_compatible(&key_ty, &checked_key.ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!(
                            "{} '{}' expects {} of type '{}', found '{}'",
                            if is_list { "List" } else { "Map" },
                            target,
                            if is_list { "index" } else { "key" },
                            key_ty,
                            checked_key.ty
                        ),
                        key.span,
                    ));
                } else {
                    patch_expr_type(&mut checked_key, &key_ty);
                }
                if !types_compatible(&val_ty, &checked_val.ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!(
                            "{} '{}' expects value of type '{}', found '{}'",
                            if is_list { "List" } else { "Map" },
                            target,
                            val_ty,
                            checked_val.ty
                        ),
                        value.span,
                    ));
                } else {
                    patch_expr_type(&mut checked_val, &val_ty);
                }
                CheckedStmtKind::Put {
                    value: checked_val,
                    key: checked_key,
                    target: target.clone(),
                    key_ty,
                    val_ty,
                    is_list,
                }
            }
            StmtKind::Remove { key, target } => {
                let Some(binding) = self.lookup_local(target) else {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E304",
                        format!("Unknown map variable '{}'", target),
                        stmt.span,
                    ));
                    return None;
                };
                self.check_mutation_allowed(target, &binding, stmt.span);
                let key_ty = match binding.ty {
                    Type::Map(k, _) => *k,
                    other => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "Cannot remove from '{}' of type '{}' (expected Map)",
                                target, other
                            ),
                            stmt.span,
                        ));
                        Type::Unknown
                    }
                };
                let mut checked_key = self.check_expr(key, Some(&key_ty));
                if !types_compatible(&key_ty, &checked_key.ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!(
                            "Map '{}' expects key of type '{}', found '{}'",
                            target, key_ty, checked_key.ty
                        ),
                        key.span,
                    ));
                } else {
                    patch_expr_type(&mut checked_key, &key_ty);
                }
                CheckedStmtKind::Remove {
                    key: checked_key,
                    target: target.clone(),
                    key_ty,
                }
            }
            StmtKind::If {
                condition,
                then_block,
                else_branch,
            } => {
                let cond = self.check_expr(condition, Some(&Type::Flag));
                if cond.ty != Type::Flag && cond.ty != Type::Unknown {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("Condition in 'if' must be 'Boolean', found '{}'", cond.ty),
                        condition.span,
                    ));
                }
                let saved_moved = self.moved_externals.clone();
                let then_stmts = self.check_block(then_block);
                let then_moved = self.moved_externals.clone();
                let then_returns = block_always_returns(&then_stmts);

                self.moved_externals = saved_moved.clone();
                let else_stmts = match else_branch {
                    Some(ElseBranch::Else(b)) => Some(self.check_block(b)),
                    Some(ElseBranch::ElseIf(elif)) => self.check_stmt(elif).map(|s| vec![s]),
                    None => None,
                };
                let else_moved = self.moved_externals.clone();
                let else_returns = else_stmts.as_deref().is_some_and(block_always_returns);

                let mut merged = saved_moved;
                if !then_returns {
                    merged.extend(then_moved);
                }
                if !else_returns {
                    merged.extend(else_moved);
                }
                self.moved_externals = merged;

                CheckedStmtKind::If {
                    condition: cond,
                    then_stmts,
                    else_stmts,
                }
            }
            StmtKind::IfPattern {
                subject,
                kind,
                binding,
                binding_span,
                then_block,
                else_branch,
            } => {
                let (checked, _) = self.check_if_pattern_with_tail(
                    subject,
                    *kind,
                    binding,
                    *binding_span,
                    then_block,
                    else_branch.as_ref(),
                    &[],
                    stmt.span,
                );
                return Some(checked);
            }
            StmtKind::Repeat { count, body } => {
                let c = self.check_expr(count, Some(&Type::Whole));
                if c.ty != Type::Whole && c.ty != Type::Unknown {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("'repeat ... times' requires an 'Integer', found '{}'", c.ty),
                        count.span,
                    ));
                }
                self.push_scope();
                self.loop_depth += 1;
                self.loop_scope_depths.push(self.scopes.len());
                let checked_body = self.check_block(body);
                self.loop_depth -= 1;
                self.loop_scope_depths.pop();
                self.pop_scope();
                CheckedStmtKind::ForRange {
                    var: "__clarity_repeat_i".to_string(),
                    start: CheckedExpr {
                        kind: CheckedExprKind::IntLit(0),
                        ty: Type::Whole,
                        span: count.span,
                    },
                    end: c,
                    inclusive: false,
                    invariants: Vec::new(),
                    body: checked_body,
                }
            }
            StmtKind::ForEach {
                var,
                value_var,
                iterable,
                invariants,
                body,
            } => match iterable {
                Iterable::Range {
                    start,
                    end,
                    inclusive,
                } => {
                    if value_var.is_some() {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E306",
                            "Range loop cannot bind two loop variables",
                            stmt.span,
                        ));
                    }
                    let s = self.check_expr(start, Some(&Type::Whole));
                    let e = self.check_expr(end, Some(&Type::Whole));
                    if s.ty != Type::Whole && s.ty != Type::Unknown {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!("Range start must be 'Integer', found '{}'", s.ty),
                            start.span,
                        ));
                    }
                    if e.ty != Type::Whole && e.ty != Type::Unknown {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!("Range end must be 'Integer', found '{}'", e.ty),
                            end.span,
                        ));
                    }
                    self.push_scope();
                    self.loop_scope_depths.push(self.scopes.len() - 1);
                    self.define_local(var.clone(), Type::Whole, false);
                    let mut checked_invariants = Vec::with_capacity(invariants.len());
                    for inv in invariants {
                        let expr = self.check_expr(&inv.expr, Some(&Type::Flag));
                        if expr.ty != Type::Flag && expr.ty != Type::Unknown {
                            self.checker.diagnostics.push(Diagnostic::error(
                                "E303",
                                format!("Loop invariant must be 'Boolean', found '{}'", expr.ty),
                                inv.span,
                            ));
                        }
                        checked_invariants.push(CheckedContract {
                            label: inv.label.clone(),
                            expr,
                            span: inv.span,
                        });
                    }
                    self.loop_depth += 1;
                    let checked_body = self.check_block_inner(body);
                    self.loop_depth -= 1;
                    self.loop_scope_depths.pop();
                    self.pop_scope();
                    CheckedStmtKind::ForRange {
                        var: var.clone(),
                        start: s,
                        end: e,
                        inclusive: *inclusive,
                        invariants: checked_invariants,
                        body: checked_body,
                    }
                }
                Iterable::Expr(expr) => {
                    let iter = self.check_expr(expr, None);
                    let iter_var_name = match &iter.kind {
                        CheckedExprKind::LocalVar(v) => Some(v.clone()),
                        _ => None,
                    };
                    match iter.ty.clone() {
                        Type::List(elem_ty) => {
                            if value_var.is_some() {
                                self.checker.diagnostics.push(Diagnostic::error(
                                    "E306",
                                    "List loop expects one loop variable",
                                    stmt.span,
                                ));
                            }
                            self.push_scope();
                            self.loop_scope_depths.push(self.scopes.len() - 1);
                            if let Some(ref iv) = iter_var_name {
                                self.iterated_vars.push(iv.clone());
                            }
                            self.define_local(var.clone(), (*elem_ty).clone(), false);
                            let mut checked_invariants = Vec::with_capacity(invariants.len());
                            for inv in invariants {
                                let expr = self.check_expr(&inv.expr, Some(&Type::Flag));
                                if expr.ty != Type::Flag && expr.ty != Type::Unknown {
                                    self.checker.diagnostics.push(Diagnostic::error(
                                        "E303",
                                        format!(
                                            "Loop invariant must be 'Boolean', found '{}'",
                                            expr.ty
                                        ),
                                        inv.span,
                                    ));
                                }
                                checked_invariants.push(CheckedContract {
                                    label: inv.label.clone(),
                                    expr,
                                    span: inv.span,
                                });
                            }
                            self.loop_depth += 1;
                            let checked_body = self.check_block_inner(body);
                            self.loop_depth -= 1;
                            if iter_var_name.is_some() {
                                self.iterated_vars.pop();
                            }
                            self.loop_scope_depths.pop();
                            self.pop_scope();
                            CheckedStmtKind::ForEachList {
                                var: var.clone(),
                                elem_ty: *elem_ty,
                                list: iter,
                                invariants: checked_invariants,
                                body: checked_body,
                            }
                        }
                        Type::Map(k_ty, v_ty) => {
                            let Some(v_var) = value_var else {
                                self.checker.diagnostics.push(
                                    Diagnostic::error(
                                        "E306",
                                        "Map loop requires both key and value variables",
                                        stmt.span,
                                    )
                                    .with_hint("Write 'for each key, value in my_map { ... }'"),
                                );
                                return None;
                            };
                            self.push_scope();
                            self.loop_scope_depths.push(self.scopes.len() - 1);
                            if let Some(ref iv) = iter_var_name {
                                self.iterated_vars.push(iv.clone());
                            }
                            self.define_local(var.clone(), (*k_ty).clone(), false);
                            self.define_local(v_var.clone(), (*v_ty).clone(), false);
                            self.loop_depth += 1;
                            let checked_body = self.check_block_inner(body);
                            self.loop_depth -= 1;
                            if iter_var_name.is_some() {
                                self.iterated_vars.pop();
                            }
                            self.loop_scope_depths.pop();
                            self.pop_scope();
                            CheckedStmtKind::ForEachMap {
                                key_var: var.clone(),
                                val_var: v_var.clone(),
                                key_ty: *k_ty,
                                val_ty: *v_ty,
                                map: iter,
                                body: checked_body,
                            }
                        }
                        Type::Stream(_) => {
                            self.checker.diagnostics.push(
                                Diagnostic::error(
                                    "E303",
                                    "Cannot iterate over a Stream with synchronous 'for'",
                                    expr.span,
                                )
                                .with_hint("Use 'for await item in stream { ... }' inside an 'async fn' or 'stream fn'"),
                            );
                            return None;
                        }
                        other => {
                            self.checker.diagnostics.push(Diagnostic::error(
                                "E303",
                                format!("Cannot iterate over type '{}'", other),
                                expr.span,
                            ));
                            return None;
                        }
                    }
                }
            },
            StmtKind::ForEachAwait { var, stream, body } => {
                if !self.in_async {
                    self.checker.diagnostics.push(
                        Diagnostic::error(
                            "E319",
                            "'for await' can only be used inside an 'async fn' or 'stream fn'",
                            stmt.span,
                        )
                        .with_hint("Mark the enclosing function with 'async fn' or 'stream fn'"),
                    );
                }
                let checked_stream = self.check_expr(stream, None);
                let item_ty = match checked_stream.ty.clone() {
                    Type::Stream(t) => *t,
                    Type::Host { target, .. } => Type::Host {
                        target,
                        go_type: None,
                    },
                    Type::Unknown => Type::Unknown,
                    other => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!("'for await' expects a Stream, found '{}'", other),
                            stream.span,
                        ));
                        Type::Unknown
                    }
                };
                self.push_scope();
                self.loop_scope_depths.push(self.scopes.len());
                self.define_local(var.clone(), item_ty.clone(), false);
                self.loop_depth += 1;
                let checked_body = self.check_block_inner(body);
                self.loop_depth -= 1;
                self.loop_scope_depths.pop();
                self.pop_scope();
                CheckedStmtKind::ForEachAwait {
                    var: var.clone(),
                    item_ty,
                    stream: checked_stream,
                    body: checked_body,
                }
            }
            StmtKind::While {
                condition,
                invariants,
                decreases,
                body,
            } => {
                let cond = self.check_expr(condition, Some(&Type::Flag));
                if cond.ty != Type::Flag && cond.ty != Type::Unknown {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("Condition in 'while' must be 'Boolean', found '{}'", cond.ty),
                        condition.span,
                    ));
                }
                let mut checked_invariants = Vec::with_capacity(invariants.len());
                for inv in invariants {
                    let expr = self.check_expr(&inv.expr, Some(&Type::Flag));
                    if expr.ty != Type::Flag && expr.ty != Type::Unknown {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!("Loop invariant must be 'Boolean', found '{}'", expr.ty),
                            inv.span,
                        ));
                    }
                    checked_invariants.push(CheckedContract {
                        label: inv.label.clone(),
                        expr,
                        span: inv.span,
                    });
                }
                let checked_decreases = decreases.as_ref().map(|dec| {
                    let expr = self.check_expr(dec, Some(&Type::Whole));
                    if expr.ty != Type::Whole && expr.ty != Type::Unknown {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!("Loop 'decreases' measure must be 'Integer', found '{}'", expr.ty),
                            dec.span,
                        ));
                    }
                    expr
                });
                self.loop_scope_depths.push(self.scopes.len());
                self.loop_depth += 1;
                let checked_body = self.check_block(body);
                self.loop_depth -= 1;
                self.loop_scope_depths.pop();
                CheckedStmtKind::While {
                    condition: cond,
                    invariants: checked_invariants,
                    decreases: checked_decreases,
                    body: checked_body,
                }
            }
            StmtKind::Match { subject, arms } => self.check_match_stmt(subject, arms, stmt.span)?,
            StmtKind::MatchTarget { arms } => self.check_match_target_stmt(arms, stmt.span)?,
            StmtKind::Return(expr_opt) => {
                if self.yield_type.is_some() {
                    if let Some(expr) = expr_opt {
                        self.checker.diagnostics.push(
                            Diagnostic::error(
                                "E321",
                                "Cannot return a value from a generator",
                                expr.span,
                            )
                            .with_hint("Use 'yield <value>' to emit items, or bare 'return' to end the stream early"),
                        );
                        let _ = self.check_expr(expr, None);
                    }
                    CheckedStmtKind::Return(None)
                } else {
                    let expected = self.expected_return.clone();
                    match expr_opt {
                        None => {
                            if expected != Type::Nothing && expected != Type::Unknown {
                                self.checker.diagnostics.push(Diagnostic::error(
                                    "E303",
                                    format!("Expected return value of type '{}'", expected),
                                    stmt.span,
                                ));
                            }
                            self.record_inferred_return(&Type::Nothing, stmt.span);
                            CheckedStmtKind::Return(None)
                        }
                        Some(expr) => {
                            // Safe plain-English `return` auto-wrapping inside fallible functions
                            // (`returning T or error E`):
                            // - Explicit `ok(...)` / `error(...)` (including `succeed`/`fail`) pass through untouched.
                            // - Returning an already-`Result<T, E>` expression forwards it untouched.
                            // - Returning a plain `T` wraps it in `ok(...)` (unless `T` itself is a `Result`,
                            //   which requires explicit `ok(...)` to prevent nested-Result ambiguity).
                            let is_explicit_result_ctor = matches!(
                                &expr.kind,
                                ExprKind::Call { callee, .. }
                                    if matches!(&callee.kind, ExprKind::Ident(n) if n == "ok" || n == "error")
                            );
                            if !is_explicit_result_ctor
                                && let Type::Result(ok_ty, _) = &expected
                            {
                                if matches!(ok_ty.as_ref(), Type::Result(_, _)) {
                                    let mut val = self.check_expr(expr, Some(&expected));
                                    if !types_compatible(&expected, &val.ty) {
                                        let mut diag = Diagnostic::error(
                                            "E303",
                                            format!(
                                                "Return type mismatch: expected '{}', found '{}'",
                                                expected, val.ty
                                            ),
                                            expr.span,
                                        );
                                        if types_compatible(ok_ty, &val.ty) {
                                            diag = diag.with_hint(
                                                "Use explicit 'ok(...)' when returning a Result inside a nested Result",
                                            );
                                        }
                                        self.checker.diagnostics.push(diag);
                                    } else {
                                        patch_expr_type(&mut val, &expected);
                                    }
                                    return Some(CheckedStmt {
                                        kind: CheckedStmtKind::Return(Some(val)),
                                        span: stmt.span,
                                    });
                                }
                                let mut val = self.check_expr(expr, Some(ok_ty.as_ref()));
                                if types_compatible(&expected, &val.ty) {
                                    patch_expr_type(&mut val, &expected);
                                    return Some(CheckedStmt {
                                        kind: CheckedStmtKind::Return(Some(val)),
                                        span: stmt.span,
                                    });
                                }
                                if types_compatible(ok_ty, &val.ty) {
                                    patch_expr_type(&mut val, ok_ty);
                                    let wrapped = CheckedExpr {
                                        kind: CheckedExprKind::Call {
                                            callee: CallTarget::Builtin(BuiltinFunc::Ok),
                                            args: vec![val],
                                        },
                                        ty: expected.clone(),
                                        span: expr.span,
                                    };
                                    return Some(CheckedStmt {
                                        kind: CheckedStmtKind::Return(Some(wrapped)),
                                        span: stmt.span,
                                    });
                                }
                                self.checker.diagnostics.push(Diagnostic::error(
                                    "E303",
                                    format!(
                                        "Return type mismatch: expected '{}' (or success value '{}'), found '{}'",
                                        expected, ok_ty, val.ty
                                    ),
                                    expr.span,
                                ));
                                return Some(CheckedStmt {
                                    kind: CheckedStmtKind::Return(Some(val)),
                                    span: stmt.span,
                                });
                            }

                            let exp_opt = if expected == Type::Unknown {
                                self.inferred_return.clone()
                            } else {
                                Some(expected.clone())
                            };
                            let mut val = self.check_expr(expr, exp_opt.as_ref());
                            if expected != Type::Unknown {
                                if !types_compatible(&expected, &val.ty) {
                                    self.checker.diagnostics.push(Diagnostic::error(
                                        "E303",
                                        format!(
                                            "Return type mismatch: expected '{}', found '{}'",
                                            expected, val.ty
                                        ),
                                        expr.span,
                                    ));
                                } else {
                                    patch_expr_type(&mut val, &expected);
                                }
                            } else {
                                self.record_inferred_return(&val.ty, expr.span);
                            }
                            CheckedStmtKind::Return(Some(val))
                        }
                    }
                }
            }
            StmtKind::Throw(expr) => {
                let ce = self.check_expr(expr, None);
                CheckedStmtKind::Throw(ce)
            }
            StmtKind::Yield(expr) => {
                let Some(expected_item) = self.yield_type.clone() else {
                    self.checker.diagnostics.push(
                        Diagnostic::error(
                            "E320",
                            "'yield' can only be used inside a 'stream fn'",
                            stmt.span,
                        )
                        .with_hint("Declare a stream with 'stream fn name(...) -> Stream<T>'"),
                    );
                    let ce = self.check_expr(expr, None);
                    return Some(CheckedStmt {
                        kind: CheckedStmtKind::Yield(ce),
                        span: stmt.span,
                    });
                };
                let mut ce = self.check_expr(expr, Some(&expected_item));
                if !types_compatible(&expected_item, &ce.ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!(
                            "Yielded item type mismatch: expected '{}', found '{}'",
                            expected_item, ce.ty
                        ),
                        expr.span,
                    ));
                } else {
                    patch_expr_type(&mut ce, &expected_item);
                }
                CheckedStmtKind::Yield(ce)
            }
            StmtKind::YieldAll(expr) => {
                let Some(expected_item) = self.yield_type.clone() else {
                    self.checker.diagnostics.push(
                        Diagnostic::error(
                            "E320",
                            "'yield all' can only be used inside a 'stream fn'",
                            stmt.span,
                        )
                        .with_hint("Declare a stream with 'stream fn name(...) -> Stream<T>'"),
                    );
                    let ce = self.check_expr(expr, None);
                    return Some(CheckedStmt {
                        kind: CheckedStmtKind::YieldAll(ce),
                        span: stmt.span,
                    });
                };
                let expected_stream = Type::Stream(Box::new(expected_item.clone()));
                let ce = self.check_expr(expr, Some(&expected_stream));
                match &ce.ty {
                    Type::Stream(actual_item) => {
                        if !types_compatible(&expected_item, actual_item) {
                            self.checker.diagnostics.push(Diagnostic::error(
                                "E303",
                                format!(
                                    "'yield all' stream item type mismatch: expected 'Stream<{}>', found 'Stream<{}>'",
                                    expected_item, actual_item
                                ),
                                expr.span,
                            ));
                        }
                    }
                    Type::Host { .. } | Type::Unknown => {}
                    other => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "'yield all' expects 'Stream<{}>', found '{}'",
                                expected_item, other
                            ),
                            expr.span,
                        ));
                    }
                }
                CheckedStmtKind::YieldAll(ce)
            }
            StmtKind::Stop => {
                if self.loop_depth == 0 {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E307",
                        "'break' can only be used inside a loop",
                        stmt.span,
                    ));
                }
                CheckedStmtKind::Stop
            }
            StmtKind::Skip => {
                if self.loop_depth == 0 {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E307",
                        "'continue' can only be used inside a loop",
                        stmt.span,
                    ));
                }
                CheckedStmtKind::Skip
            }
            StmtKind::Expr(expr) => {
                if let ExprKind::MethodCall {
                    receiver,
                    method,
                    args,
                    ..
                } = &expr.kind
                    && let ExprKind::Ident(var_name) = &receiver.kind
                    && let Some(binding) = self.lookup_local(var_name)
                {
                    if method == "push"
                        && matches!(binding.ty, Type::List(_))
                        && args.len() == 1
                        && args[0].name.is_none()
                    {
                        self.check_mutation_allowed(var_name, &binding, stmt.span);
                        let Type::List(inner) = binding.ty else {
                            unreachable!();
                        };
                        let elem_ty = *inner;
                        let mut val = self.check_expr(&args[0].value, Some(&elem_ty));
                        if !types_compatible(&elem_ty, &val.ty) {
                            self.checker.diagnostics.push(Diagnostic::error(
                                "E303",
                                format!(
                                    "Cannot push value of type '{}' to 'List<{}>'",
                                    val.ty, elem_ty
                                ),
                                args[0].span,
                            ));
                        } else {
                            patch_expr_type(&mut val, &elem_ty);
                        }
                        return Some(CheckedStmt {
                            kind: CheckedStmtKind::Append {
                                value: val,
                                target: var_name.clone(),
                                elem_ty,
                            },
                            span: stmt.span,
                        });
                    }
                    if method == "remove"
                        && matches!(binding.ty, Type::Map(_, _))
                        && args.len() == 1
                        && args[0].name.is_none()
                    {
                        self.check_mutation_allowed(var_name, &binding, stmt.span);
                        let Type::Map(k_ty, _) = binding.ty else {
                            unreachable!();
                        };
                        let key_ty = *k_ty;
                        let mut checked_key = self.check_expr(&args[0].value, Some(&key_ty));
                        if !types_compatible(&key_ty, &checked_key.ty) {
                            self.checker.diagnostics.push(Diagnostic::error(
                                "E303",
                                format!(
                                    "Map '{}' expects key of type '{}', found '{}'",
                                    var_name, key_ty, checked_key.ty
                                ),
                                args[0].span,
                            ));
                        } else {
                            patch_expr_type(&mut checked_key, &key_ty);
                        }
                        return Some(CheckedStmt {
                            kind: CheckedStmtKind::Remove {
                                key: checked_key,
                                target: var_name.clone(),
                                key_ty,
                            },
                            span: stmt.span,
                        });
                    }
                }
                let checked = self.check_expr(expr, None);
                CheckedStmtKind::Expr(checked)
            }
        };

        Some(CheckedStmt {
            kind,
            span: stmt.span,
        })
    }

    fn check_block_inner(&mut self, block: &Block) -> Vec<CheckedStmt> {
        let mut out = Vec::with_capacity(block.stmts.len());
        for stmt in &block.stmts {
            if let Some(cs) = self.check_stmt(stmt) {
                out.push(cs);
            }
        }
        out
    }

    fn record_inferred_return(&mut self, ty: &Type, span: Span) {
        if let Some(existing) = self.inferred_return.clone() {
            match unify_types(&existing, ty) {
                Some(unified) => self.inferred_return = Some(unified),
                None => {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!(
                            "Conflicting return types in block: '{}' vs '{}'",
                            existing, ty
                        ),
                        span,
                    ));
                }
            }
        } else {
            self.inferred_return = Some(ty.clone());
        }
    }

    fn check_match_target_stmt(
        &mut self,
        arms: &[TargetMatchArm],
        span: Span,
    ) -> Option<CheckedStmtKind> {
        let mut map: HashMap<Target, Vec<CheckedStmt>> = HashMap::new();
        let mut covered: HashSet<Target> = HashSet::new();
        let saved_targets = self.required_targets.clone();
        let saved_moved = self.moved_externals.clone();
        let mut merged_moved = saved_moved.clone();

        for arm in arms {
            let mut active_in_arm = Vec::new();
            for &t in &arm.targets {
                if !covered.insert(t) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E404",
                        format!("Duplicate target '{}' in 'match target'", t.as_str()),
                        arm.span,
                    ));
                    continue;
                }
                if saved_targets.contains(&t) {
                    active_in_arm.push(t);
                }
            }
            if active_in_arm.is_empty() {
                continue;
            }
            self.required_targets = active_in_arm.clone();
            self.moved_externals = saved_moved.clone();
            let checked_body = self.check_block(&arm.body);
            if !block_always_returns(&checked_body) {
                merged_moved.extend(self.moved_externals.clone());
            }
            for t in active_in_arm {
                map.insert(t, checked_body.clone());
            }
        }
        self.required_targets = saved_targets.clone();
        self.moved_externals = merged_moved;

        for req in &saved_targets {
            if !covered.contains(req) {
                self.checker.diagnostics.push(Diagnostic::error(
                    "E401",
                    format!(
                        "'match target' is missing an arm for target '{}'",
                        req.as_str()
                    ),
                    span,
                ));
            }
        }

        Some(CheckedStmtKind::TargetBlock(map))
    }

    fn check_let_or_return_stmt(
        &mut self,
        name: &str,
        mutable: bool,
        ty: Option<&TypeExpr>,
        value: &Expr,
        fallback: &Expr,
        span: Span,
    ) -> Option<CheckedStmtKind> {
        if self.yield_type.is_some() {
            self.checker.diagnostics.push(
                Diagnostic::error(
                    "E321",
                    "'or return <value>' cannot return a value inside a 'stream to' action",
                    span,
                )
                .with_hint("Use 'or fail' or handle the missing case with 'check' and bare 'return'"),
            );
        }
        let annotated = ty.map(|t| self.checker.resolve_type_in_module(self.mod_idx, t));
        if let Some(ref ann) = annotated {
            self.checker
                .verify_type_available_for_targets(ann, &self.required_targets, span);
        }
        let checked_val = self.check_expr(value, None);
        let (inner_ty, is_option) = match checked_val.ty.clone() {
            Type::Optional(t) => (*t, true),
            Type::Result(t, _) => (*t, false),
            Type::Host { target, .. } => (
                Type::Host {
                    target,
                    go_type: None,
                },
                false,
            ),
            other => {
                self.checker.diagnostics.push(Diagnostic::error(
                    "E303",
                    format!(
                        "'or return' requires an optional or fallible value, found '{}'",
                        other
                    ),
                    value.span,
                ));
                (Type::Unknown, true)
            }
        };

        let exp_ret = if self.expected_return != Type::Unknown {
            Some(self.expected_return.clone())
        } else {
            self.inferred_return.clone()
        };
        let mut checked_fb = self.check_expr(fallback, exp_ret.as_ref());
        if self.expected_return == Type::Unknown {
            self.record_inferred_return(&checked_fb.ty, fallback.span);
        } else if !types_compatible(&self.expected_return, &checked_fb.ty) {
            self.checker.diagnostics.push(Diagnostic::error(
                "E303",
                format!(
                    "Return type mismatch in 'or return': expected '{}', found '{}'",
                    self.expected_return, checked_fb.ty
                ),
                fallback.span,
            ));
        } else {
            let er = self.expected_return.clone();
            patch_expr_type(&mut checked_fb, &er);
        }

        let final_ty = if let Some(ann) = annotated {
            if !types_compatible(&ann, &inner_ty) {
                self.checker.diagnostics.push(Diagnostic::error(
                    "E303",
                    format!(
                        "Cannot bind unwrapped value of type '{}' to '{}' of type '{}'",
                        inner_ty, name, ann
                    ),
                    value.span,
                ));
            }
            ann
        } else {
            inner_ty
        };

        self.define_local(name.to_string(), final_ty.clone(), mutable);
        Some(CheckedStmtKind::LetOrReturn {
            name: name.to_string(),
            mutable,
            ty: final_ty,
            expr: checked_val,
            fallback: checked_fb,
            is_option,
        })
    }

    fn check_let_match_stmt(
        &mut self,
        name: &str,
        mutable: bool,
        ty: Option<&TypeExpr>,
        subject: &Expr,
        arms: &[MatchArm],
        span: Span,
    ) -> Option<CheckedStmtKind> {
        let annotated = ty.map(|t| self.checker.resolve_type_in_module(self.mod_idx, t));
        if let Some(ref ann) = annotated {
            self.checker
                .verify_type_available_for_targets(ann, &self.required_targets, span);
        }
        let mut inferred_ty: Option<Type> = annotated.clone();
        let mut match_kind = self.check_deep_match(
            subject,
            arms,
            span,
            Some((name, &mut inferred_ty)),
        )?;

        let final_ty = annotated.unwrap_or_else(|| inferred_ty.unwrap_or(Type::Unknown));
        if final_ty.contains_unknown() {
            self.checker.diagnostics.push(
                Diagnostic::error(
                    "E315",
                    format!("Could not infer type of '{}'", name.replace('_', " ")),
                    span,
                )
                .with_hint(format!(
                    "Add an explicit type annotation: '{}: My Type = check ...'",
                    name.replace('_', " ")
                )),
            );
        } else {
            patch_let_match_arms(&mut match_kind, &final_ty);
        }
        self.define_local(name.to_string(), final_ty.clone(), mutable);
        Some(CheckedStmtKind::LetMatch {
            name: name.to_string(),
            mutable,
            ty: final_ty,
            match_stmt: Box::new(CheckedStmt {
                kind: match_kind,
                span,
            }),
        })
    }

    fn check_match_stmt(
        &mut self,
        subject: &Expr,
        arms: &[MatchArm],
        span: Span,
    ) -> Option<CheckedStmtKind> {
        self.check_deep_match(subject, arms, span, None)
    }

    fn check_deep_match(
        &mut self,
        subject: &Expr,
        arms: &[MatchArm],
        span: Span,
        mut assign_to: Option<(&str, &mut Option<Type>)>,
    ) -> Option<CheckedStmtKind> {
        let checked_subject = self.check_expr(subject, None);
        let subj_ty = checked_subject.ty.clone();

        let saved_moved = self.moved_externals.clone();
        let mut merged_moved = saved_moved.clone();
        let mut checked_arms: Vec<CheckedMatchArm> = Vec::with_capacity(arms.len());
        let mut covered_rows: Vec<Vec<CheckedPattern>> = Vec::new();

        for arm in arms {
            self.moved_externals = saved_moved.clone();
            let mut bindings: BTreeMap<String, (Type, Span)> = BTreeMap::new();
            let checked_pat = self.check_pattern(&arm.pattern, &subj_ty, &mut bindings);

            // Dead/unreachable arm check against prior unguarded arms
            if subj_ty != Type::Unknown
                && !self
                    .checker
                    .pattern_is_useful(&covered_rows, std::slice::from_ref(&checked_pat), std::slice::from_ref(&subj_ty))
            {
                let mut diag = Diagnostic::error(
                    "E311",
                    "Unreachable 'when' arm (already covered by earlier arms)",
                    arm.pattern.span,
                );
                if matches!(subj_ty, Type::Choice { .. }) {
                    diag = diag.with_hint(
                        "Check whether an earlier 'when' arm misspelled a variant name or already matched all remaining cases",
                    );
                }
                self.checker.diagnostics.push(diag);
            }

            self.push_scope();
            for (b_name, (b_ty, _)) in &bindings {
                if b_name != "_" {
                    self.define_local(b_name.clone(), b_ty.clone(), false);
                }
            }

            let checked_guard = if let Some(guard_expr) = &arm.guard {
                let g = self.check_expr(guard_expr, Some(&Type::Flag));
                if g.ty != Type::Flag && g.ty != Type::Unknown {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!(
                            "Condition in 'where' guard must be 'Boolean', found '{}'",
                            g.ty
                        ),
                        guard_expr.span,
                    ));
                }
                Some(g)
            } else {
                None
            };

            let body = if let Some((target_name, inferred_ty)) = assign_to.as_mut() {
                self.check_let_match_arm_body(&arm.body, target_name, inferred_ty)
            } else {
                self.check_block_inner(&arm.body)
            };
            self.pop_scope();

            if !block_always_returns(&body) {
                merged_moved.extend(self.moved_externals.clone());
            }

            if checked_guard.is_none() {
                covered_rows.push(vec![checked_pat.clone()]);
            }

            checked_arms.push(CheckedMatchArm {
                pattern: checked_pat,
                guard: checked_guard,
                body,
            });
        }
        self.moved_externals = merged_moved;

        // Exhaustiveness check using Maranget usefulness matrix on unguarded arms,
        // enhanced with refinement-bounded integer coverage (e.g. Month in 1..=12).
        let refined_bounds = if subj_ty == Type::Whole {
            if let CheckedExprKind::LocalVar(ref vname) = checked_subject.kind {
                self.lookup_local(vname).and_then(|b| b.int_bounds)
            } else {
                None
            }
        } else {
            None
        };

        if let Some((lo, hi)) = refined_bounds
            && hi >= lo
            && hi.saturating_sub(lo) <= 256
        {
            if let Some(missing) = find_missing_refined_int(&covered_rows, lo, hi) {
                self.checker.diagnostics.push(Diagnostic::error(
                    "E310",
                    format!(
                        "Non-exhaustive 'check' on refined Integer ({}..={}): missing case '{}'",
                        lo, hi, missing
                    ),
                    span,
                ));
            }
        } else if subj_ty != Type::Unknown
            && let Some(witness) = self
                .checker
                .find_missing_pattern(&covered_rows, std::slice::from_ref(&subj_ty))
        {
            self.checker.diagnostics.push(Diagnostic::error(
                "E310",
                format!(
                    "Non-exhaustive 'check' on '{}': missing case '{}'",
                    subj_ty, witness
                ),
                span,
            ));
        }

        Some(CheckedStmtKind::Match {
            subject: checked_subject,
            arms: checked_arms,
        })
    }

    fn check_let_match_arm_body(
        &mut self,
        body: &Block,
        target_name: &str,
        inferred_ty: &mut Option<Type>,
    ) -> Vec<CheckedStmt> {
        let Some((last, prefix)) = body.stmts.split_last() else {
            return vec![];
        };
        let mut out = Vec::new();
        for stmt in prefix {
            if let Some(cs) = self.check_stmt(stmt) {
                out.push(cs);
            }
        }
        if let StmtKind::Expr(expr) = &last.kind {
            let mut val = self.check_expr(expr, inferred_ty.as_ref());
            if let Some(expected) = inferred_ty.as_ref() {
                if !types_compatible(expected, &val.ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!(
                            "'when' arm type mismatch: expected '{}', found '{}'",
                            expected, val.ty
                        ),
                        expr.span,
                    ));
                } else if let Some(u) = unify_types(expected, &val.ty) {
                    patch_expr_type(&mut val, &u);
                    *inferred_ty = Some(u);
                }
            } else {
                *inferred_ty = Some(val.ty.clone());
            }
            out.push(CheckedStmt {
                kind: CheckedStmtKind::Set {
                    name: target_name.to_string(),
                    value: val,
                },
                span: expr.span,
            });
        } else if let Some(cs) = self.check_stmt(last) {
            out.push(cs);
        }
        out
    }

    fn check_pattern(
        &mut self,
        pat: &Pattern,
        subject_ty: &Type,
        bindings: &mut BTreeMap<String, (Type, Span)>,
    ) -> CheckedPattern {
        match &pat.kind {
            PatternKind::Wildcard => CheckedPattern::Wildcard,
            PatternKind::IntLit(v) => {
                if !types_compatible(&Type::Whole, subject_ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E309",
                        format!("Integer literal '{}' cannot match type '{}'", v, subject_ty),
                        pat.span,
                    ));
                }
                CheckedPattern::IntLit(*v)
            }
            PatternKind::DecimalLit(v) => {
                if !types_compatible(&Type::Decimal, subject_ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E309",
                        format!("Float literal '{}' cannot match type '{}'", v, subject_ty),
                        pat.span,
                    ));
                }
                CheckedPattern::DecimalLit(*v)
            }
            PatternKind::BoolLit(b) => {
                if !types_compatible(&Type::Flag, subject_ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E309",
                        format!("Boolean literal '{}' cannot match type '{}'", b, subject_ty),
                        pat.span,
                    ));
                }
                CheckedPattern::BoolLit(*b)
            }
            PatternKind::StringLit(s) => {
                if !types_compatible(&Type::Text, subject_ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E309",
                        format!("Text literal '{}' cannot match type '{}'", s, subject_ty),
                        pat.span,
                    ));
                }
                CheckedPattern::StringLit(s.clone())
            }
            PatternKind::None => match subject_ty {
                Type::Optional(_) | Type::Unknown => CheckedPattern::None,
                Type::Choice { module_id, name, .. } => {
                    if let Some(choice) = self.checker.lookup_choice(*module_id, name).cloned()
                        && let Some(variant) = choice.variants.iter().find(|v| v.name == "none")
                    {
                        let fields = variant
                            .fields
                            .iter()
                            .map(|(fn_, ft)| (fn_.clone(), ft.clone(), CheckedPattern::Wildcard))
                            .collect();
                        CheckedPattern::Variant {
                            module_id: *module_id,
                            choice_name: name.clone(),
                            variant_name: "none".to_string(),
                            fields,
                        }
                    } else {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E309",
                            format!("Choice '{}' has no variant named 'none'", name.replace('_', " ")),
                            pat.span,
                        ));
                        CheckedPattern::Wildcard
                    }
                }
                other => {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E309",
                        format!("Pattern 'none' cannot match type '{}'", other),
                        pat.span,
                    ));
                    CheckedPattern::Wildcard
                }
            },
            PatternKind::Ok(inner_opt) => match subject_ty {
                Type::Result(ok_ty, _) => {
                    let inner = match inner_opt {
                        Some(p) => self.check_pattern(p, ok_ty, bindings),
                        None => CheckedPattern::Wildcard,
                    };
                    CheckedPattern::Ok(Box::new(inner))
                }
                Type::Unknown => CheckedPattern::Ok(Box::new(CheckedPattern::Wildcard)),
                other => {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E309",
                        format!("Pattern 'ok' requires a fallible Result type, found '{}'", other),
                        pat.span,
                    ));
                    CheckedPattern::Wildcard
                }
            },
            PatternKind::Error(inner_opt) => match subject_ty {
                Type::Result(_, err_ty) => {
                    let inner = match inner_opt {
                        Some(p) => self.check_pattern(p, err_ty, bindings),
                        None => CheckedPattern::Wildcard,
                    };
                    CheckedPattern::Error(Box::new(inner))
                }
                Type::Unknown => CheckedPattern::Error(Box::new(CheckedPattern::Wildcard)),
                other => {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E309",
                        format!("Pattern 'error' requires a fallible Result type, found '{}'", other),
                        pat.span,
                    ));
                    CheckedPattern::Wildcard
                }
            },
            PatternKind::Some(inner_opt) => match subject_ty {
                Type::Optional(inner_ty) => {
                    let inner = match inner_opt {
                        Some(p) => self.check_pattern(p, inner_ty, bindings),
                        None => CheckedPattern::Wildcard,
                    };
                    CheckedPattern::Some(Box::new(inner))
                }
                Type::Unknown => CheckedPattern::Some(Box::new(CheckedPattern::Wildcard)),
                other => {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E309",
                        format!("Pattern 'some' requires an optional type, found '{}'", other),
                        pat.span,
                    ));
                    CheckedPattern::Wildcard
                }
            },
            PatternKind::NameOrVariant(name) => {
                if name == "_" {
                    return CheckedPattern::Wildcard;
                }
                if let Type::Choice {
                    module_id,
                    name: choice_name,
                    type_args,
                } = subject_ty
                    && let Some(choice) = self.checker.lookup_choice(*module_id, choice_name).cloned()
                    && let Some(variant) = choice.variants.iter().find(|v| &v.name == name)
                {
                    let subst = build_type_bindings(&choice.type_params, type_args);
                    let fields = variant
                        .fields
                        .iter()
                        .map(|(fn_, ft)| {
                            (fn_.clone(), substitute_type(ft, &subst), CheckedPattern::Wildcard)
                        })
                        .collect();
                    return CheckedPattern::Variant {
                        module_id: *module_id,
                        choice_name: choice_name.clone(),
                        variant_name: variant.name.clone(),
                        fields,
                    };
                }
                if bindings.contains_key(name) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E309",
                        format!("Duplicate pattern binding '{}'", name.replace('_', " ")),
                        pat.span,
                    ));
                } else {
                    bindings.insert(name.clone(), (subject_ty.clone(), pat.span));
                }
                CheckedPattern::Bind {
                    name: name.clone(),
                    ty: subject_ty.clone(),
                }
            }
            PatternKind::Variant {
                choice_name,
                name: vname,
                args,
            } => {
                let Type::Choice {
                    module_id,
                    name: subj_choice,
                    type_args,
                } = subject_ty
                else {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E309",
                        format!(
                            "Variant pattern '{}' cannot match non-choice type '{}'",
                            vname.replace('_', " "),
                            subject_ty
                        ),
                        pat.span,
                    ));
                    return CheckedPattern::Wildcard;
                };
                if let Some(explicit_choice) = choice_name
                    && explicit_choice != subj_choice
                {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E309",
                        format!(
                            "Pattern for choice '{}' does not match subject type '{}'",
                            explicit_choice.replace('_', " "),
                            subj_choice.replace('_', " ")
                        ),
                        pat.span,
                    ));
                    return CheckedPattern::Wildcard;
                }
                let Some(choice) = self.checker.lookup_choice(*module_id, subj_choice).cloned() else {
                    return CheckedPattern::Wildcard;
                };
                let Some(variant) = choice.variants.iter().find(|v| &v.name == vname) else {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E309",
                        format!(
                            "Choice '{}' has no variant named '{}'",
                            subj_choice.replace('_', " "),
                            vname.replace('_', " ")
                        ),
                        pat.span,
                    ));
                    return CheckedPattern::Wildcard;
                };
                let checked_fields = if args.is_empty() && !variant.fields.is_empty() {
                    variant
                        .fields
                        .iter()
                        .map(|(fn_, ft)| (fn_.clone(), ft.clone(), CheckedPattern::Wildcard))
                        .collect()
                } else {
                    if args.len() != variant.fields.len() {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E309",
                            format!(
                                "Variant '{}.{}' has {} field(s), found {} sub-pattern(s)",
                                subj_choice.replace('_', " "),
                                vname.replace('_', " "),
                                variant.fields.len(),
                                args.len()
                            ),
                            pat.span,
                        ));
                    }
                    let subst = build_type_bindings(&choice.type_params, type_args);
                    variant
                        .fields
                        .iter()
                        .enumerate()
                        .map(|(i, (fn_, ft))| {
                            let concrete_ft = substitute_type(ft, &subst);
                            let sub = args
                                .get(i)
                                .map(|a| self.check_payload_pattern(a, &concrete_ft, bindings))
                                .unwrap_or(CheckedPattern::Wildcard);
                            (fn_.clone(), concrete_ft, sub)
                        })
                        .collect()
                };
                CheckedPattern::Variant {
                    module_id: *module_id,
                    choice_name: subj_choice.clone(),
                    variant_name: vname.clone(),
                    fields: checked_fields,
                }
            }
            PatternKind::Record { name: rec_name, fields } => {
                let Type::Record {
                    module_id,
                    name: subj_rec,
                    ..
                } = subject_ty
                else {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E309",
                        format!(
                            "Record pattern '{}' cannot match type '{}'",
                            rec_name.replace('_', " "),
                            subject_ty
                        ),
                        pat.span,
                    ));
                    return CheckedPattern::Wildcard;
                };
                if rec_name != subj_rec {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E309",
                        format!(
                            "Record pattern '{}' does not match subject type '{}'",
                            rec_name.replace('_', " "),
                            subj_rec.replace('_', " ")
                        ),
                        pat.span,
                    ));
                    return CheckedPattern::Wildcard;
                }
                let Some(record) = self.checker.lookup_record(*module_id, subj_rec).cloned() else {
                    return CheckedPattern::Wildcard;
                };
                let mut seen = HashSet::new();
                let mut checked_fields = Vec::new();
                for (fname, fpat, fspan) in fields {
                    if !seen.insert(fname.clone()) {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E309",
                            format!(
                                "Duplicate field '{}' in record pattern '{}'",
                                fname.replace('_', " "),
                                subj_rec.replace('_', " ")
                            ),
                            *fspan,
                        ));
                        continue;
                    }
                    let Some((_, fty)) = record.fields.iter().find(|(n, _)| n == fname) else {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E309",
                            format!(
                                "Record '{}' has no field named '{}'",
                                subj_rec.replace('_', " "),
                                fname.replace('_', " ")
                            ),
                            *fspan,
                        ));
                        continue;
                    };
                    let sub = self.check_pattern(fpat, fty, bindings);
                    checked_fields.push((fname.clone(), fty.clone(), sub));
                }
                CheckedPattern::Record {
                    module_id: *module_id,
                    record_name: subj_rec.clone(),
                    fields: checked_fields,
                }
            }
            PatternKind::List { elements, rest } => {
                let Type::List(elem_ty) = subject_ty else {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E309",
                        format!("List pattern cannot match non-list type '{}'", subject_ty),
                        pat.span,
                    ));
                    return CheckedPattern::Wildcard;
                };
                let checked_elems: Vec<CheckedPattern> = elements
                    .iter()
                    .map(|e| self.check_pattern(e, elem_ty, bindings))
                    .collect();
                if let Some(rname) = rest
                    && rname != "_"
                {
                    if bindings.contains_key(rname) {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E309",
                            format!("Duplicate pattern binding '{}'", rname.replace('_', " ")),
                            pat.span,
                        ));
                    } else {
                        bindings.insert(
                            rname.clone(),
                            (Type::List(elem_ty.clone()), pat.span),
                        );
                    }
                }
                CheckedPattern::List {
                    elem_ty: (**elem_ty).clone(),
                    elements: checked_elems,
                    rest: rest.clone(),
                }
            }
            PatternKind::Or(alts) => {
                let mut checked_alts = Vec::with_capacity(alts.len());
                let mut first_bindings: Option<BTreeMap<String, (Type, Span)>> = None;
                for alt in alts {
                    let mut alt_b = BTreeMap::new();
                    let cp = self.check_pattern(alt, subject_ty, &mut alt_b);
                    if let Some(expected_b) = &first_bindings {
                        let same_keys = expected_b.len() == alt_b.len()
                            && expected_b.iter().all(|(k, (t1, _))| {
                                alt_b
                                    .get(k)
                                    .is_some_and(|(t2, _)| types_compatible(t1, t2))
                            });
                        if !same_keys {
                            self.checker.diagnostics.push(Diagnostic::error(
                                "E309",
                                "Every branch of an 'or' pattern must bind the same variables with the same types",
                                alt.span,
                            ));
                        }
                    } else {
                        first_bindings = Some(alt_b);
                    }
                    checked_alts.push(cp);
                }
                if let Some(fb) = first_bindings {
                    for (k, v) in fb {
                        match bindings.entry(k) {
                            std::collections::btree_map::Entry::Occupied(occ) => {
                                self.checker.diagnostics.push(Diagnostic::error(
                                    "E309",
                                    format!(
                                        "Duplicate pattern binding '{}'",
                                        occ.key().replace('_', " ")
                                    ),
                                    v.1,
                                ));
                            }
                            std::collections::btree_map::Entry::Vacant(vac) => {
                                vac.insert(v);
                            }
                        }
                    }
                }
                CheckedPattern::Or(checked_alts)
            }
        }
    }

    // In a choice payload such as errorResponse(status, error), a bare
    // constructor name can bind a field when its type rules out the constructor.
    fn check_payload_pattern(
        &mut self,
        pat: &Pattern,
        ty: &Type,
        bindings: &mut BTreeMap<String, (Type, Span)>,
    ) -> CheckedPattern {
        let name = match &pat.kind {
            PatternKind::Error(None) if !matches!(ty, Type::Result(..)) => "error",
            PatternKind::Ok(None) if !matches!(ty, Type::Result(..)) => "ok",
            PatternKind::Some(None) if !matches!(ty, Type::Optional(_)) => "some",
            _ => return self.check_pattern(pat, ty, bindings),
        };
        let binding = Pattern {
            kind: PatternKind::NameOrVariant(name.into()),
            span: pat.span,
        };
        self.check_pattern(&binding, ty, bindings)
    }

    fn check_task(&mut self, expr: &Expr) -> (CheckedExpr, Type) {
        let call = self.check_expr(expr, None);
        if self.in_async
            && let Type::Future(t) = &call.ty
            && **t != Type::Nothing
            && matches!(
                call.kind,
                CheckedExprKind::Call {
                    callee: CallTarget::ModuleFunc { .. },
                    ..
                }
            )
        {
            let ty = t.as_ref().clone();
            return (call, ty);
        }
        self.checker.diagnostics.push(Diagnostic::error(
            "E319",
            "Use a direct async function call that returns a value inside an async function",
            expr.span,
        ));
        (call, Type::Unknown)
    }

    fn record_field(&self, ty: &Type, field: &str) -> Option<Type> {
        let Type::Record {
            module_id,
            name,
            type_args,
        } = ty
        else {
            return None;
        };
        let rec = self.checker.lookup_record(*module_id, name)?;
        let (_, ty) = rec.fields.iter().find(|(n, _)| n == field)?;
        Some(substitute_type(
            ty,
            &build_type_bindings(&rec.type_params, type_args),
        ))
    }

    fn require_operand(&mut self, value: &CheckedExpr, ty: &Type, phrase: &str) {
        if !types_compatible(ty, &value.ty) {
            self.checker.diagnostics.push(Diagnostic::error(
                "E303",
                format!("'{phrase}' expects {ty}, found {}", value.ty),
                value.span,
            ));
        }
    }

    fn check_expr(&mut self, expr: &Expr, expected: Option<&Type>) -> CheckedExpr {
        let span = expr.span;
        if self.lookup_local_depth(QUERY_ROW).is_some()
            && matches!(
                expr.kind,
                ExprKind::OrFail(_)
                    | ExprKind::OrFailWith { .. }
                    | ExprKind::OrFailVia { .. }
                    | ExprKind::Await(_)
                    | ExprKind::Batch { .. }
                    | ExprKind::Retry { .. }
            )
        {
            self.checker.diagnostics.push(Diagnostic::error("E303","Query clauses cannot leave the function or wait for tasks. Use a for each loop for this operation.",span));
        }
        if let Some(Type::Choice {
            module_id, name, ..
        }) = expected
        {
            let variant = match &expr.kind {
                ExprKind::Ident(v) => Some((v, None)),
                ExprKind::Call {
                    callee,
                    args,
                    phrase_slots: None,
                } => match &callee.kind {
                    ExprKind::Ident(v) => Some((v, Some(args))),
                    _ => None,
                },
                _ => None,
            };
            if let Some((v,args))=variant
                && self.lookup_local_depth(v).is_none()
                && !self.checker.scopes[self.mod_idx].functions.contains_key(v)
                && self.checker.lookup_choice(*module_id,name).is_some_and(|c| c.variants.iter().any(|a| a.name==*v))
                && let Some((alias,_)) = self.checker.scopes[self.mod_idx].types.iter().find(|(_,r)| matches!(r,ResolvedTypeRef::Choice{module_id:m,name:n} if m==module_id && n==name)) {
                let target=Box::new(Expr{kind:ExprKind::Ident(alias.clone()),span});
                let kind=match args {
                    None=>ExprKind::FieldAccess{target,field:v.clone()},
                    Some(args)=>ExprKind::MethodCall{receiver:target,method:v.clone(),args:args.clone(),phrase_slots:None},
                };
                return self.check_expr(&Expr{span,kind},expected);
            }
        }
        match &expr.kind {
            ExprKind::IntLit(v)
                if matches!(expected, Some(Type::Decimal)) && v.unsigned_abs() <= 1 << 53 =>
            {
                CheckedExpr {
                    kind: CheckedExprKind::DecimalLit(*v as f64),
                    ty: Type::Decimal,
                    span,
                }
            }
            ExprKind::IntLit(v) => CheckedExpr {
                kind: CheckedExprKind::IntLit(*v),
                ty: Type::Whole,
                span,
            },
            ExprKind::DecimalLit(v) => CheckedExpr {
                kind: CheckedExprKind::DecimalLit(*v),
                ty: Type::Decimal,
                span,
            },
            ExprKind::BoolLit(v) => CheckedExpr {
                kind: CheckedExprKind::BoolLit(*v),
                ty: Type::Flag,
                span,
            },
            ExprKind::StringLit(s) => CheckedExpr {
                kind: CheckedExprKind::StringLit(s.clone()),
                ty: Type::Text,
                span,
            },
            ExprKind::InterpolatedString(parts) => {
                let mut checked_parts = Vec::with_capacity(parts.len());
                for part in parts {
                    match part {
                        StringPart::Literal(s) => {
                            checked_parts.push(CheckedStringPart::Literal(s.clone()));
                        }
                        StringPart::Expr(e) => {
                            let ce = self.check_expr(e, None);
                            if !ce.ty.is_printable_scalar() && ce.ty != Type::Unknown {
                                self.checker.diagnostics.push(Diagnostic::error(
                                    "E303",
                                    format!(
                                        "Cannot interpolate value of type '{}' into Text (expected Text, Integer, Float, or Boolean)",
                                        ce.ty
                                    ),
                                    e.span,
                                ));
                            }
                            checked_parts.push(CheckedStringPart::Expr(ce));
                        }
                    }
                }
                CheckedExpr {
                    kind: CheckedExprKind::InterpolatedString(checked_parts),
                    ty: Type::Text,
                    span,
                }
            }
            ExprKind::NoneLit => {
                let ty = match expected {
                    Some(Type::Optional(inner)) => Type::Optional(inner.clone()),
                    _ => Type::Optional(Box::new(Type::Unknown)),
                };
                CheckedExpr {
                    kind: CheckedExprKind::NoneLit,
                    ty,
                    span,
                }
            }
            ExprKind::Ident(name) => {
                if name != QUERY_ROW
                    && let Some(row) = self.lookup_local(QUERY_ROW)
                    && let Some(ty) = self.record_field(&row.ty, name)
                {
                    let target = CheckedExpr {
                        kind: CheckedExprKind::LocalVar(QUERY_ROW.into()),
                        ty: row.ty,
                        span,
                    };
                    return CheckedExpr {
                        kind: CheckedExprKind::FieldAccess {
                            target: Box::new(target),
                            field: name.clone(),
                        },
                        ty,
                        span,
                    };
                }
                if let Some(binding) = self.lookup_local(name) {
                    self.check_affine_use(name, &binding, false, span);
                    return CheckedExpr {
                        kind: CheckedExprKind::LocalVar(name.clone()),
                        ty: binding.ty,
                        span,
                    };
                }
                if let Some(fty) = self.self_fields.get(name).cloned() {
                    return CheckedExpr {
                        kind: CheckedExprKind::SelfField(name.clone()),
                        ty: fty,
                        span,
                    };
                }
                if let Some(ResolvedTypeRef::Class { module_id, name: cname }) =
                    self.checker.scopes[self.mod_idx].types.get(name).cloned()
                {
                    return CheckedExpr {
                        kind: CheckedExprKind::ClassRef {
                            module_id,
                            name: cname,
                        },
                        ty: Type::ClassRef,
                        span,
                    };
                }
                if let Some(fref) = self.checker.scopes[self.mod_idx].functions.get(name).cloned()
                {
                    let params = fref.params.iter().map(|(_, t)| t.clone()).collect();
                    let ret = if fref.is_async {
                        Type::Future(Box::new(fref.ret))
                    } else {
                        fref.ret
                    };
                    return CheckedExpr {
                        kind: CheckedExprKind::FuncRef {
                            module_id: fref.module_id,
                            name: fref.name,
                        },
                        ty: Type::Function {
                            params,
                            ret: Box::new(ret),
                        },
                        span,
                    };
                }
                if let Some(ext) = self.checker.scopes[self.mod_idx]
                    .external_callables
                    .get(name)
                    .cloned()
                {
                    self.verify_external_callable_targets(&ext, span);
                    let params = ext.params.iter().map(|(_, t)| t.clone()).collect();
                    return CheckedExpr {
                        kind: CheckedExprKind::ExternalFuncRef {
                            module_id: self.mod_idx,
                            name: ext.name,
                        },
                        ty: Type::Function {
                            params,
                            ret: Box::new(ext.return_type),
                        },
                        span,
                    };
                }
                if let Some(inf) = self.checker.scopes[self.mod_idx]
                    .inferred_symbols
                    .get(name)
                    .cloned()
                {
                    self.verify_host_target(inf.target, name, span);
                    return CheckedExpr {
                        kind: CheckedExprKind::HostSymbol {
                            target: inf.target,
                            package: inf.package,
                            local_name: inf.local_name,
                            original_name: inf.original_name,
                            is_namespace: inf.is_namespace,
                        },
                        ty: Type::Host {
                            target: inf.target,
                            go_type: None,
                        },
                        span,
                    };
                }
                self.checker.diagnostics.push(Diagnostic::error(
                    "E304",
                    format!("Undefined identifier '{}'", name),
                    span,
                ));
                CheckedExpr {
                    kind: CheckedExprKind::LocalVar(name.clone()),
                    ty: Type::Unknown,
                    span,
                }
            }
            ExprKind::ObjectLit(fields) => {
                let checked_fields = fields
                    .iter()
                    .map(|(k, v)| (k.clone(), self.check_expr(v, None)))
                    .collect();
                let target = self
                    .required_targets
                    .first()
                    .copied()
                    .unwrap_or(Target::TypeScript);
                CheckedExpr {
                    kind: CheckedExprKind::ObjectLit(checked_fields),
                    ty: Type::Host {
                        target,
                        go_type: None,
                    },
                    span,
                }
            }
            ExprKind::TargetCast {
                expr: inner,
                target_type,
            } => {
                let ce = self.check_expr(inner, None);
                let target = self
                    .required_targets
                    .first()
                    .copied()
                    .unwrap_or(Target::TypeScript);
                CheckedExpr {
                    kind: CheckedExprKind::TargetCast {
                        expr: Box::new(ce),
                        target_type: target_type.clone(),
                    },
                    ty: Type::Host {
                        target,
                        go_type: None,
                    },
                    span,
                }
            }
            ExprKind::New { callee, args } => {
                let cc = self.check_expr(callee, None);
                let host_target = match cc.ty {
                    Type::Host { target, .. } => target,
                    _ => self
                        .required_targets
                        .first()
                        .copied()
                        .unwrap_or(Target::TypeScript),
                };
                self.verify_host_target(host_target, "new", span);
                self.reject_named_args("constructor 'new'", args);
                let cargs = args.iter().map(|a| self.check_expr(&a.value, None)).collect();
                CheckedExpr {
                    kind: CheckedExprKind::HostNew {
                        callee: Box::new(cc),
                        args: cargs,
                        host_target,
                    },
                    ty: Type::Host {
                        target: host_target,
                        go_type: None,
                    },
                    span,
                }
            }
            ExprKind::TypedEmpty { expr: inner, ty } => {
                let resolved = self.checker.resolve_type_in_module(self.mod_idx, ty);
                self.checker.verify_type_available_for_targets(
                    &resolved,
                    &self.required_targets,
                    ty.span,
                );
                let mut checked = self.check_expr(inner, Some(&resolved));
                if !types_compatible(&resolved, &checked.ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("Cannot type '{}' expression as '{}'", checked.ty, resolved),
                        span,
                    ));
                } else {
                    patch_expr_type(&mut checked, &resolved);
                }
                checked
            }
            ExprKind::ListLit(items) => {
                let exp_elem = match expected {
                    Some(Type::List(t)) => Some(t.as_ref()),
                    _ => None,
                };
                let mut elem_ty = exp_elem.cloned().unwrap_or(Type::Unknown);
                let mut checked_items = Vec::with_capacity(items.len());
                for item in items {
                    let hint = if elem_ty == Type::Unknown {
                        None
                    } else {
                        Some(&elem_ty)
                    };
                    let mut ci = self.check_expr(item, hint);
                    if let Some(unified) = unify_types(&elem_ty, &ci.ty) {
                        elem_ty = unified;
                    } else {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "List element type mismatch: expected '{}', found '{}'",
                                elem_ty, ci.ty
                            ),
                            item.span,
                        ));
                    }
                    if elem_ty != Type::Unknown {
                        patch_expr_type(&mut ci, &elem_ty);
                    }
                    checked_items.push(ci);
                }
                if elem_ty != Type::Unknown {
                    for ci in &mut checked_items {
                        patch_expr_type(ci, &elem_ty);
                    }
                }
                CheckedExpr {
                    kind: CheckedExprKind::ListLit(checked_items),
                    ty: Type::List(Box::new(elem_ty)),
                    span,
                }
            }
            ExprKind::MapLit(entries) => {
                let (mut k_ty, mut v_ty) = match expected {
                    Some(Type::Map(k, v)) => (k.as_ref().clone(), v.as_ref().clone()),
                    _ => (Type::Unknown, Type::Unknown),
                };
                let mut checked_entries = Vec::with_capacity(entries.len());
                for (k, v) in entries {
                    let kh = if k_ty == Type::Unknown {
                        None
                    } else {
                        Some(&k_ty)
                    };
                    let vh = if v_ty == Type::Unknown {
                        None
                    } else {
                        Some(&v_ty)
                    };
                    let mut ck = self.check_expr(k, kh);
                    let mut cv = self.check_expr(v, vh);
                    if ck.ty != Type::Unknown && !ck.ty.is_valid_map_key() {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E302",
                            format!("Type '{}' cannot be used as a Map key", ck.ty),
                            k.span,
                        ));
                    }
                    if let Some(uk) = unify_types(&k_ty, &ck.ty) {
                        k_ty = uk;
                    } else {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!("Map key type mismatch: expected '{}', found '{}'", k_ty, ck.ty),
                            k.span,
                        ));
                    }
                    if let Some(uv) = unify_types(&v_ty, &cv.ty) {
                        v_ty = uv;
                    } else {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "Map value type mismatch: expected '{}', found '{}'",
                                v_ty, cv.ty
                            ),
                            v.span,
                        ));
                    }
                    if k_ty != Type::Unknown {
                        patch_expr_type(&mut ck, &k_ty);
                    }
                    if v_ty != Type::Unknown {
                        patch_expr_type(&mut cv, &v_ty);
                    }
                    checked_entries.push((ck, cv));
                }
                CheckedExpr {
                    kind: CheckedExprKind::MapLit(checked_entries),
                    ty: Type::Map(Box::new(k_ty), Box::new(v_ty)),
                    span,
                }
            }
            ExprKind::RecordLit { name, fields } => {
                let Some(ResolvedTypeRef::Record {
                    module_id,
                    name: rec_name,
                }) = self.checker.scopes[self.mod_idx].types.get(name).cloned()
                else {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E301",
                        format!("Unknown record type '{}'", name),
                        span,
                    ));
                    return CheckedExpr {
                        kind: CheckedExprKind::ListLit(vec![]),
                        ty: Type::Unknown,
                        span,
                    };
                };
                let rec = self
                    .checker
                    .lookup_record(module_id, &rec_name)
                    .expect("record exists")
                    .clone();
                let mut type_bindings: HashMap<String, Type> = match expected {
                    Some(Type::Record {
                        module_id: em,
                        name: en,
                        type_args,
                    }) if *em == module_id && en == &rec_name => {
                        build_type_bindings(&rec.type_params, type_args)
                    }
                    _ => HashMap::new(),
                };
                let mut provided = HashMap::new();
                for (fname, fexpr, fspan) in fields {
                    if provided.contains_key(fname) {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E308",
                            format!("Duplicate field '{}' in '{}' literal", fname, rec_name),
                            *fspan,
                        ));
                        continue;
                    }
                    let Some((_, raw_fty)) = rec.fields.iter().find(|(n, _)| n == fname)
                    else {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E308",
                            format!("Type '{}' has no field named '{}'", rec_name, fname),
                            *fspan,
                        ));
                        continue;
                    };
                    let substituted_fty = substitute_type(raw_fty, &type_bindings);
                    let exp_hint = if type_contains_param(&substituted_fty) {
                        None
                    } else {
                        Some(&substituted_fty)
                    };
                    let mut cexpr = self.check_expr(fexpr, exp_hint);
                    if !rec.type_params.is_empty() {
                        bind_type_params(raw_fty, &cexpr.ty, &mut type_bindings);
                    }
                    let expected_fty = substitute_type(raw_fty, &type_bindings);
                    if !types_compatible(&expected_fty, &cexpr.ty) {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "Field '{}.{}' expects '{}', found '{}'",
                                rec_name, fname, expected_fty, cexpr.ty
                            ),
                            fexpr.span,
                        ));
                    } else {
                        patch_expr_type(&mut cexpr, &expected_fty);
                    }
                    provided.insert(fname.clone(), cexpr);
                }
                let mut ordered_fields = Vec::new();
                for (fname, _) in &rec.fields {
                    if let Some(cexpr) = provided.remove(fname) {
                        ordered_fields.push((fname.clone(), cexpr));
                    } else {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E308",
                            format!("Missing field '{}' in '{}' literal", fname, rec_name),
                            span,
                        ));
                    }
                }
                let resolved_type_args: Vec<Type> = rec
                    .type_params
                    .iter()
                    .map(|tp| type_bindings.get(tp).cloned().unwrap_or(Type::Unknown))
                    .collect();
                CheckedExpr {
                    kind: CheckedExprKind::RecordLit {
                        module_id,
                        name: rec_name.clone(),
                        fields: ordered_fields,
                    },
                    ty: Type::Record {
                        module_id,
                        name: rec_name,
                        type_args: resolved_type_args,
                    },
                    span,
                }
            }
            ExprKind::RecordUpdate { base, updates } => {
                let checked_base = self.check_expr(base, expected);
                let Type::Record { module_id, name, type_args } = checked_base.ty.clone() else {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("'with {{ ... }}' requires a record type, found '{}'", checked_base.ty),
                        base.span,
                    ));
                    return checked_base;
                };
                let rec = self
                    .checker
                    .lookup_record(module_id, &name)
                    .expect("record exists")
                    .clone();
                let subst = build_type_bindings(&rec.type_params, &type_args);
                let mut checked_updates = Vec::new();
                for (fname, fexpr, fspan) in updates {
                    let Some((_, raw_fty)) = rec.fields.iter().find(|(n, _)| n == fname)
                    else {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E308",
                            format!("Type '{}' has no field named '{}'", name, fname),
                            *fspan,
                        ));
                        continue;
                    };
                    let expected_fty = substitute_type(raw_fty, &subst);
                    let mut cexpr = self.check_expr(fexpr, Some(&expected_fty));
                    if !types_compatible(&expected_fty, &cexpr.ty) {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "Field '{}.{}' expects '{}', found '{}'",
                                name, fname, expected_fty, cexpr.ty
                            ),
                            fexpr.span,
                        ));
                    } else {
                        patch_expr_type(&mut cexpr, &expected_fty);
                    }
                    checked_updates.push((fname.clone(), cexpr));
                }
                CheckedExpr {
                    kind: CheckedExprKind::RecordUpdate {
                        module_id,
                        name: name.clone(),
                        base: Box::new(checked_base),
                        updates: checked_updates,
                    },
                    ty: Type::Record { module_id, name, type_args },
                    span,
                }
            }
            ExprKind::FieldAccess { target, field } => {
                // Check for unit choice variant construction: ChoiceName.variant
                if let ExprKind::Ident(type_name) = &target.kind
                    && let Some(ResolvedTypeRef::Choice { module_id, name }) =
                        self.checker.scopes[self.mod_idx].types.get(type_name).cloned()
                {
                    let choice = self
                        .checker
                        .lookup_choice(module_id, &name)
                        .expect("choice exists")
                        .clone();
                    let Some(variant) = choice.variants.iter().find(|v| &v.name == field) else {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E309",
                            format!("Choice '{}' has no variant named '{}'", name, field),
                            span,
                        ));
                        return CheckedExpr {
                            kind: CheckedExprKind::ChoiceUnit {
                                module_id,
                                choice_name: name.clone(),
                                variant_name: field.clone(),
                            },
                            ty: Type::Choice { module_id, name, type_args: vec![] },
                            span,
                        };
                    };
                    if !variant.fields.is_empty() {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E309",
                            format!(
                                "Variant '{}.{}' requires {} argument(s)",
                                name,
                                field,
                                variant.fields.len()
                            ),
                            span,
                        ));
                    }
                    let inferred_args = match expected {
                        Some(Type::Choice { module_id: em, name: en, type_args })
                            if *em == module_id && en == &name =>
                        {
                            type_args.clone()
                        }
                        _ => vec![Type::Unknown; choice.type_params.len()],
                    };
                    return CheckedExpr {
                        kind: CheckedExprKind::ChoiceUnit {
                            module_id,
                            choice_name: name.clone(),
                            variant_name: field.clone(),
                        },
                        ty: Type::Choice { module_id, name, type_args: inferred_args },
                        span,
                    };
                }

                // Explicit `this.<injected_field>` inside class methods.
                if let ExprKind::Ident(ident) = &target.kind
                    && ident == "this"
                    && !self.self_fields.is_empty()
                {
                    if let Some(fty) = self.self_fields.get(field).cloned() {
                        return CheckedExpr {
                            kind: CheckedExprKind::SelfField(field.clone()),
                            ty: fty,
                            span,
                        };
                    }
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E308",
                        format!("Class has no injected field named '{}'", field),
                        span,
                    ));
                    return CheckedExpr {
                        kind: CheckedExprKind::SelfField(field.clone()),
                        ty: Type::Unknown,
                        span,
                    };
                }

                let checked_target = self.check_expr(target, None);
                match checked_target.ty.clone() {
                    Type::Record { module_id, name, type_args } => {
                        let rec = self
                            .checker
                            .lookup_record(module_id, &name)
                            .expect("record exists")
                            .clone();
                        let subst = build_type_bindings(&rec.type_params, &type_args);
                        let fty = if let Some((_, ty)) = rec.fields.iter().find(|(n, _)| n == field)
                        {
                            substitute_type(ty, &subst)
                        } else {
                            self.checker.diagnostics.push(Diagnostic::error(
                                "E308",
                                format!("Type '{}' has no field named '{}'", name, field),
                                span,
                            ));
                            Type::Unknown
                        };
                        CheckedExpr {
                            kind: CheckedExprKind::FieldAccess {
                                target: Box::new(checked_target),
                                field: field.clone(),
                            },
                            ty: fty,
                            span,
                        }
                    }
                    Type::Host { target: host_target, .. } => CheckedExpr {
                        kind: CheckedExprKind::HostMember {
                            target_expr: Box::new(checked_target),
                            member: field.clone(),
                            host_target,
                        },
                        ty: Type::Host {
                            target: host_target,
                            go_type: None,
                        },
                        span,
                    },
                    Type::External { module_id, name, .. } => {
                        let host_target = self
                            .checker
                            .scopes
                            .get(module_id)
                            .and_then(|s| s.external_types.get(&name))
                            .and_then(|d| d.target_types.keys().next().copied())
                            .unwrap_or(Target::TypeScript);
                        CheckedExpr {
                            kind: CheckedExprKind::HostMember {
                                target_expr: Box::new(checked_target),
                                member: field.clone(),
                                host_target,
                            },
                            ty: Type::Host {
                                target: host_target,
                                go_type: None,
                            },
                            span,
                        }
                    }
                    Type::List(_) | Type::Map(_, _) | Type::Text
                        if matches!(field.as_str(), "len" | "length") =>
                    {
                        CheckedExpr {
                            kind: CheckedExprKind::LengthOf(Box::new(checked_target)),
                            ty: Type::Whole,
                            span,
                        }
                    }
                    other => {
                        let mut diag = Diagnostic::error(
                            "E308",
                            format!("Cannot access field '{}' on type '{}'", field, other),
                            span,
                        );
                        match &other {
                            Type::Optional(_) => {
                                diag = diag.with_hint(
                                    "Check 'if value exists { ... }' (or 'if value has value x { ... }') before accessing fields",
                                );
                            }
                            Type::Result(_, _) => {
                                diag = diag.with_hint(
                                    "Handle failure first with 'if value fails with err { ... }' or 'or fail'",
                                );
                            }
                            _ => {}
                        }
                        self.checker.diagnostics.push(diag);
                        CheckedExpr {
                            kind: CheckedExprKind::FieldAccess {
                                target: Box::new(checked_target),
                                field: field.clone(),
                            },
                            ty: Type::Unknown,
                            span,
                        }
                    }
                }
            }
            ExprKind::Index { target, index } => {
                let checked_target = self.check_expr(target, None);
                match checked_target.ty.clone() {
                    Type::List(elem_ty) => {
                        let idx = self.check_expr(index, Some(&Type::Whole));
                        if idx.ty != Type::Whole && idx.ty != Type::Unknown {
                            self.checker.diagnostics.push(Diagnostic::error(
                                "E303",
                                format!("List index must be 'Int', found '{}'", idx.ty),
                                index.span,
                            ));
                        }
                        CheckedExpr {
                            kind: CheckedExprKind::ItemAt {
                                index: Box::new(idx),
                                list: Box::new(checked_target),
                            },
                            ty: Type::Optional(elem_ty),
                            span,
                        }
                    }
                    Type::Map(k_ty, v_ty) => {
                        let mut k = self.check_expr(index, Some(&k_ty));
                        if !types_compatible(&k_ty, &k.ty) {
                            self.checker.diagnostics.push(Diagnostic::error(
                                "E303",
                                format!("Map lookup expects key of type '{}', found '{}'", k_ty, k.ty),
                                index.span,
                            ));
                        } else {
                            patch_expr_type(&mut k, &k_ty);
                        }
                        CheckedExpr {
                            kind: CheckedExprKind::ValueAt {
                                key: Box::new(k),
                                map: Box::new(checked_target),
                            },
                            ty: Type::Optional(v_ty),
                            span,
                        }
                    }
                    other => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "Cannot index into type '{}' (only List and Map support '[]')",
                                other
                            ),
                            target.span,
                        ));
                        CheckedExpr {
                            kind: CheckedExprKind::NoneLit,
                            ty: Type::Optional(Box::new(Type::Unknown)),
                            span,
                        }
                    }
                }
            }
            ExprKind::MethodCall {
                receiver,
                method,
                args,
                phrase_slots,
            } => {
                // Typed capability method call: CapabilityName.method(arg1, ...)
                if let ExprKind::Ident(cap_name) = &receiver.kind
                    && self.lookup_local_depth(cap_name).is_none()
                    && let Some(cap_res) =
                        self.try_check_capability_call(cap_name, method, args, receiver.span, span)
                {
                    return cap_res;
                }
                // Choice variant construction with payload: ChoiceName.variant(arg1, ...)
                if let ExprKind::Ident(type_name) = &receiver.kind
                    && let Some(ResolvedTypeRef::Choice { module_id, name }) =
                        self.checker.scopes[self.mod_idx].types.get(type_name).cloned()
                {
                    let choice = self
                        .checker
                        .lookup_choice(module_id, &name)
                        .expect("choice exists")
                        .clone();
                    let Some(variant) = choice.variants.iter().find(|v| &v.name == method) else {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E309",
                            format!("Choice '{}' has no variant named '{}'", name, method),
                            span,
                        ));
                        return CheckedExpr {
                            kind: CheckedExprKind::ChoiceConstruct {
                                module_id,
                                choice_name: name.clone(),
                                variant_name: method.clone(),
                                args: vec![],
                            },
                            ty: Type::Choice { module_id, name, type_args: vec![] },
                            span,
                        };
                    };
                    let mut type_bindings: HashMap<String, Type> = match expected {
                        Some(Type::Choice { module_id: em, name: en, type_args })
                            if *em == module_id && en == &name =>
                        {
                            build_type_bindings(&choice.type_params, type_args)
                        }
                        _ => HashMap::new(),
                    };
                    let checked_vals = if choice.type_params.is_empty() {
                        self.check_arg_list(
                            &format!("{}.{}", name, method),
                            &variant.fields,
                            args,
                            span,
                        )
                    } else {
                        self.check_generic_arg_list(
                            &format!("{}.{}", name, method),
                            &variant.fields,
                            args,
                            &mut type_bindings,
                            span,
                        )
                    };
                    let checked_args: Vec<(String, CheckedExpr)> = variant
                        .fields
                        .iter()
                        .zip(checked_vals)
                        .map(|((fname, _), val)| (fname.clone(), val))
                        .collect();
                    let resolved_type_args: Vec<Type> = choice
                        .type_params
                        .iter()
                        .map(|tp| type_bindings.get(tp).cloned().unwrap_or(Type::Unknown))
                        .collect();
                    return CheckedExpr {
                        kind: CheckedExprKind::ChoiceConstruct {
                            module_id,
                            choice_name: name.clone(),
                            variant_name: method.clone(),
                            args: checked_args,
                        },
                        ty: Type::Choice { module_id, name, type_args: resolved_type_args },
                        span,
                    };
                }

                self.check_method_or_combinator_call(
                    receiver,
                    method,
                    args,
                    phrase_slots.as_deref(),
                    expected,
                    span,
                )
            }
            ExprKind::Handle { bindings, body } => {
                if self.in_pure {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E326",
                        "Cannot use 'handle' inside a 'pure' function",
                        span,
                    ));
                }
                let mut caps = Vec::with_capacity(bindings.len());
                let mut resolved_caps = Vec::with_capacity(bindings.len());
                for binding in bindings {
                    caps.push(binding.capability.clone());
                    let declared = self.checker.scopes[self.mod_idx]
                        .capabilities
                        .get(&binding.capability)
                        .cloned();
                    if declared.is_none() {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E304",
                            format!(
                                "Undeclared capability '{}' in 'handle'; declare 'capability {} {{ ... }}' first",
                                binding.capability, binding.capability
                            ),
                            binding.span,
                        ));
                    }
                    resolved_caps.push(declared);
                }

                // Check the handled body first to infer the handle result type R.
                let prev_caps = self.available_caps.clone();
                for c in &caps {
                    self.available_caps.insert(c.clone());
                }
                let prev_expected_ret = self.expected_return.clone();
                let prev_inferred_ret = self.inferred_return.take();
                let prev_loop = self.loop_depth;
                self.expected_return = expected.cloned().unwrap_or(Type::Unknown);
                self.loop_depth = 0;
                let mut checked_body = self.check_block(body);
                let result_ty = if let Some(inf) = self.inferred_return.clone() {
                    inf
                } else if let Some(CheckedStmt {
                    kind: CheckedStmtKind::Expr(last_e),
                    ..
                }) = checked_body.last()
                {
                    last_e.ty.clone()
                } else {
                    expected.cloned().unwrap_or(Type::Nothing)
                };
                patch_block_return_type(&mut checked_body, &result_ty);
                self.available_caps = prev_caps;
                self.expected_return = prev_expected_ret;
                self.inferred_return = prev_inferred_ret;
                self.loop_depth = prev_loop;

                // Now check each handler method with `resume(arg: OpRet) -> R` and return type `R`.
                let mut checked_bindings = Vec::with_capacity(bindings.len());
                for (binding, declared) in bindings.iter().zip(resolved_caps.into_iter()) {
                    if let Some((cap_mod_id, cap_def)) = declared {
                        if !cap_def.methods.is_empty() && binding.handlers.is_empty() {
                            self.checker.diagnostics.push(Diagnostic::error(
                                "E325",
                                format!(
                                    "Capability '{}' defines {} method(s) and requires handlers in 'handle'",
                                    cap_def.name,
                                    cap_def.methods.len()
                                ),
                                binding.span,
                            ));
                        }
                        let mut checked_handlers = Vec::new();
                        let mut provided_names = HashSet::new();
                        for h in &binding.handlers {
                            provided_names.insert(h.name.clone());
                            let Some(spec) = cap_def.methods.iter().find(|m| m.name == h.name) else {
                                self.checker.diagnostics.push(Diagnostic::error(
                                    "E304",
                                    format!(
                                        "Capability '{}' has no method named '{}'",
                                        cap_def.name, h.name
                                    ),
                                    h.span,
                                ));
                                continue;
                            };
                            if h.params.len() != spec.params.len() {
                                self.checker.diagnostics.push(Diagnostic::error(
                                    "E303",
                                    format!(
                                        "Handler for '{}.{}' expects {} parameter(s), found {}",
                                        cap_def.name,
                                        spec.name,
                                        spec.params.len(),
                                        h.params.len()
                                    ),
                                    h.span,
                                ));
                            }
                            let mut resolved_params = Vec::with_capacity(h.params.len());
                            for (idx, hp) in h.params.iter().enumerate() {
                                let spec_ty = spec
                                    .params
                                    .get(idx)
                                    .map(|(_, t)| t.clone())
                                    .unwrap_or(Type::Unknown);
                                let pty = match &hp.ty.kind {
                                    TypeExprKind::Named(n) if n == "Unknown" => spec_ty.clone(),
                                    _ => {
                                        let explicit = self
                                            .checker
                                            .resolve_type_in_module(self.mod_idx, &hp.ty);
                                        if !types_compatible(&spec_ty, &explicit) {
                                            self.checker.diagnostics.push(Diagnostic::error(
                                                "E303",
                                                format!(
                                                    "Parameter '{}' of handler '{}.{}' expected '{}', found '{}'",
                                                    hp.name, cap_def.name, spec.name, spec_ty, explicit
                                                ),
                                                hp.span,
                                            ));
                                        }
                                        explicit
                                    }
                                };
                                resolved_params.push((hp.name.clone(), pty));
                            }
                            let h_ret_ty = if let Some(ref rt) = h.return_type {
                                let explicit = self.checker.resolve_type_in_module(self.mod_idx, rt);
                                if result_ty != Type::Unknown && !types_compatible(&result_ty, &explicit) {
                                    self.checker.diagnostics.push(Diagnostic::error(
                                        "E303",
                                        format!(
                                            "Return type of effect handler '{}.{}' expected '{}', found '{}'",
                                            cap_def.name, spec.name, result_ty, explicit
                                        ),
                                        rt.span,
                                    ));
                                }
                                explicit
                            } else {
                                result_ty.clone()
                            };

                            let prev_expected = self.expected_return.clone();
                            let prev_inferred = self.inferred_return.take();
                            let prev_lp = self.loop_depth;
                            let prev_resume = self.resume_ctx.replace((spec.return_type.clone(), h_ret_ty.clone()));
                            self.expected_return = h_ret_ty.clone();
                            self.loop_depth = 0;
                            self.push_scope();
                            for (pname, pty) in &resolved_params {
                                self.define_local(pname.clone(), pty.clone(), false);
                            }
                            let mut hbody = self.check_block_inner(&h.body);
                            patch_block_return_type(&mut hbody, &h_ret_ty);
                            if h_ret_ty != Type::Nothing && !block_always_returns(&hbody) {
                                self.checker.diagnostics.push(Diagnostic::error(
                                    "E312",
                                    format!(
                                        "Effect handler '{}.{}' must return '{}' on all paths",
                                        cap_def.name, spec.name, h_ret_ty
                                    ),
                                    h.body.span,
                                ));
                            }
                            self.pop_scope();
                            self.expected_return = prev_expected;
                            self.inferred_return = prev_inferred;
                            self.loop_depth = prev_lp;
                            self.resume_ctx = prev_resume;

                            checked_handlers.push(CheckedCapabilityHandlerMethod {
                                name: spec.name.clone(),
                                params: resolved_params,
                                return_type: h_ret_ty,
                                body: hbody,
                                span: h.span,
                            });
                        }
                        for spec in &cap_def.methods {
                            if !provided_names.contains(&spec.name) {
                                self.checker.diagnostics.push(Diagnostic::error(
                                    "E325",
                                    format!(
                                        "Missing handler for method '{}.{}' in 'handle'",
                                        cap_def.name, spec.name
                                    ),
                                    binding.span,
                                ));
                            }
                        }
                        checked_bindings.push(CheckedProvideBinding {
                            capability: cap_def.name.clone(),
                            module_id: Some(cap_mod_id),
                            handlers: checked_handlers,
                            span: binding.span,
                        });
                    } else {
                        checked_bindings.push(CheckedProvideBinding {
                            capability: binding.capability.clone(),
                            module_id: None,
                            handlers: Vec::new(),
                            span: binding.span,
                        });
                    }
                }

                CheckedExpr {
                    kind: CheckedExprKind::Handle {
                        capabilities: caps,
                        bindings: checked_bindings,
                        body: checked_body,
                    },
                    ty: result_ty,
                    span,
                }
            }
            ExprKind::Resume(arg) => {
                let Some((op_ret_ty, handler_res_ty)) = self.resume_ctx.clone() else {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E327",
                        "'resume' can only be used inside a 'handle' effect handler",
                        span,
                    ));
                    let carg = self.check_expr(arg, None);
                    return CheckedExpr {
                        kind: CheckedExprKind::Resume(Box::new(carg)),
                        ty: Type::Unknown,
                        span,
                    };
                };
                let carg = self.check_expr(arg, Some(&op_ret_ty));
                if !types_compatible(&op_ret_ty, &carg.ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!(
                            "'resume' expected '{}' (the capability operation's return type), found '{}'",
                            op_ret_ty, carg.ty
                        ),
                        arg.span,
                    ));
                }
                CheckedExpr {
                    kind: CheckedExprKind::Resume(Box::new(carg)),
                    ty: handler_res_ty,
                    span,
                }
            }
            ExprKind::Await(inner) => {
                if !self.in_async {
                    self.checker.diagnostics.push(
                        Diagnostic::error(
                            "E319",
                            "'wait for' can only be used inside an 'async' or 'stream' action",
                            span,
                        )
                        .with_hint("Mark the enclosing action with 'async to' or 'stream to'"),
                    );
                }
                let exp_future = expected.map(|t| Type::Future(Box::new(t.clone())));
                let ce = self.check_expr(inner, exp_future.as_ref());
                let res_ty = match ce.ty.clone() {
                    Type::Future(t) => *t,
                    Type::Host { target, go_type } => Type::Host { target, go_type },
                    Type::Unknown => Type::Unknown,
                    other => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!("'wait for' expects a Future from an async action, found '{}'", other),
                            inner.span,
                        ));
                        Type::Unknown
                    }
                };
                CheckedExpr {
                    kind: CheckedExprKind::Await(Box::new(ce)),
                    ty: res_ty,
                    span,
                }
            }
            ExprKind::Call {
                callee,
                args,
                phrase_slots,
            } => self.check_call_expr(callee, args, phrase_slots.as_deref(), expected, span),
            ExprKind::Lambda { params, body } => {
                self.check_lambda(params, body, expected, span)
            }
            ExprKind::Unary { op, expr: inner } => {
                let checked = match op {
                    UnaryOp::Not => {
                        let c = self.check_expr(inner, Some(&Type::Flag));
                        if c.ty != Type::Flag && c.ty != Type::Unknown {
                            self.checker.diagnostics.push(Diagnostic::error(
                                "E303",
                                format!("'not' requires 'Boolean', found '{}'", c.ty),
                                inner.span,
                            ));
                        }
                        c
                    }
                    UnaryOp::Neg => {
                        let c = self.check_expr(inner, expected);
                        if !matches!(c.ty, Type::Whole | Type::Decimal | Type::Unknown) {
                            self.checker.diagnostics.push(Diagnostic::error(
                                "E303",
                                format!("Unary '-' requires 'Integer' or 'Float', found '{}'", c.ty),
                                inner.span,
                            ));
                        }
                        c
                    }
                };
                let ty = match op {
                    UnaryOp::Not => Type::Flag,
                    UnaryOp::Neg => checked.ty.clone(),
                };
                CheckedExpr {
                    kind: CheckedExprKind::Unary {
                        op: *op,
                        expr: Box::new(checked),
                    },
                    ty,
                    span,
                }
            }
            ExprKind::Binary { op, left, right } => self.check_binary(*op, left, right, span),
            ExprKind::Between {
                value,
                low,
                high,
                negated,
            } => {
                let v = self.check_expr(value, None);
                let num_hint = if matches!(v.ty, Type::Whole | Type::Decimal) {
                    Some(&v.ty)
                } else {
                    None
                };
                let l = self.check_expr(low, num_hint);
                let h = self.check_expr(high, num_hint);
                if !matches!(v.ty, Type::Whole | Type::Decimal | Type::Unknown) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("'between' requires an Integer or Float subject, found '{}'", v.ty),
                        value.span,
                    ));
                }
                if !types_compatible(&v.ty, &l.ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!(
                            "Lower bound of 'between' must match subject type '{}', found '{}'",
                            v.ty, l.ty
                        ),
                        low.span,
                    ));
                }
                if !types_compatible(&v.ty, &h.ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!(
                            "Upper bound of 'between' must match subject type '{}', found '{}'",
                            v.ty, h.ty
                        ),
                        high.span,
                    ));
                }
                CheckedExpr {
                    kind: CheckedExprKind::Between {
                        value: Box::new(v),
                        low: Box::new(l),
                        high: Box::new(h),
                        negated: *negated,
                    },
                    ty: Type::Flag,
                    span,
                }
            }
            ExprKind::StateCheck { expr: inner, check } => {
                let checked = self.check_expr(inner, None);
                match (check, &checked.ty) {
                    (StateCheckKind::IsOk | StateCheckKind::IsError, Type::Result(_, _))
                    | (StateCheckKind::IsSome | StateCheckKind::IsNone, Type::Optional(_))
                    | (_, Type::Unknown) => {}
                    (StateCheckKind::IsOk | StateCheckKind::IsError, other) => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!("'is ok'/'is error' requires a Result type, found '{}'", other),
                            inner.span,
                        ));
                    }
                    (StateCheckKind::IsSome | StateCheckKind::IsNone, other) => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "'is some'/'is none' requires an Optional type, found '{}'",
                                other
                            ),
                            inner.span,
                        ));
                    }
                }
                CheckedExpr {
                    kind: CheckedExprKind::StateCheck {
                        expr: Box::new(checked),
                        check: *check,
                    },
                    ty: Type::Flag,
                    span,
                }
            }
            ExprKind::IsEmpty { expr: inner, negated } => {
                let checked = self.check_expr(inner, None);
                if !matches!(
                    checked.ty,
                    Type::Text | Type::List(_) | Type::Map(_, _) | Type::Unknown
                ) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!(
                            "'is empty' requires Text, List, or Map, found '{}'",
                            checked.ty
                        ),
                        inner.span,
                    ));
                }
                let len_expr = CheckedExpr {
                    kind: CheckedExprKind::LengthOf(Box::new(checked)),
                    ty: Type::Whole,
                    span: inner.span,
                };
                let zero = CheckedExpr {
                    kind: CheckedExprKind::IntLit(0),
                    ty: Type::Whole,
                    span,
                };
                CheckedExpr {
                    kind: CheckedExprKind::Binary {
                        op: if *negated { BinaryOp::Neq } else { BinaryOp::Eq },
                        left: Box::new(len_expr),
                        right: Box::new(zero),
                    },
                    ty: Type::Flag,
                    span,
                }
            }
            ExprKind::OrFail(inner) => {
                let checked = self.check_expr(inner, None);
                self.wrap_checked_or_fail(checked, inner.span, span)
            }
            ExprKind::OrFailWith { expr: inner, error_expr } => {
                let checked = self.check_expr(inner, None);
                let result_expr = match checked.ty.clone() {
                    Type::Optional(ok_ty) => {
                        let expected_err = self.enclosing_result_err_type();
                        let mut err_ce = self.check_expr(error_expr, expected_err.as_ref());
                        if let Some(ref ee) = expected_err
                            && types_compatible(ee, &err_ce.ty)
                        {
                            patch_expr_type(&mut err_ce, ee);
                        }
                        let err_ty = err_ce.ty.clone();
                        CheckedExpr {
                            kind: CheckedExprKind::Combinator {
                                receiver: Box::new(checked),
                                kind: CombinatorKind::OptionOkOr,
                                arg: Box::new(err_ce),
                            },
                            ty: Type::Result(ok_ty, Box::new(err_ty)),
                            span,
                        }
                    }
                    Type::Result(ok_ty, orig_err_ty) => {
                        let expected_err = self.enclosing_result_err_type();
                        let mut err_ce = self.check_expr(error_expr, expected_err.as_ref());
                        if let Some(ref ee) = expected_err
                            && types_compatible(ee, &err_ce.ty)
                        {
                            patch_expr_type(&mut err_ce, ee);
                        }
                        let new_err_ty = err_ce.ty.clone();
                        let mut captures = HashSet::new();
                        collect_checked_expr_free_vars(&err_ce, &HashSet::new(), &mut captures);
                        let cap_list: Vec<(String, Type)> = captures
                            .into_iter()
                            .filter_map(|v| self.lookup_local(&v).map(|b| (v, b.ty)))
                            .collect();
                        let lam = CheckedExpr {
                            kind: CheckedExprKind::Lambda {
                                params: vec![("_ignored_err".to_string(), (*orig_err_ty).clone())],
                                ret_ty: new_err_ty.clone(),
                                captures: cap_list,
                                body: CheckedLambdaBody::Expr(Box::new(err_ce)),
                            },
                            ty: Type::Function {
                                params: vec![*orig_err_ty],
                                ret: Box::new(new_err_ty.clone()),
                            },
                            span: error_expr.span,
                        };
                        CheckedExpr {
                            kind: CheckedExprKind::Combinator {
                                receiver: Box::new(checked),
                                kind: CombinatorKind::ResultMapError,
                                arg: Box::new(lam),
                            },
                            ty: Type::Result(ok_ty, Box::new(new_err_ty)),
                            span,
                        }
                    }
                    Type::Host { .. } => checked,
                    other => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "'or fail with' requires an optional or fallible value, found '{}'",
                                other
                            ),
                            inner.span,
                        ));
                        checked
                    }
                };
                self.wrap_checked_or_fail(result_expr, inner.span, span)
            }
            ExprKind::OrFailVia { expr: inner, mapper } => {
                let checked = self.check_expr(inner, None);
                let mapped = self.check_combinator_call_with_recv(
                    checked,
                    "mapError",
                    &[CallArg::positional((**mapper).clone())],
                    None,
                    span,
                );
                self.wrap_checked_or_fail(mapped, inner.span, span)
            }
            ExprKind::OrError { expr: inner, error_expr } => {
                let checked = self.check_expr(inner, None);
                self.check_combinator_call_with_recv(
                    checked,
                    "orError",
                    &[CallArg::positional((**error_expr).clone())],
                    expected,
                    span,
                )
            }
            ExprKind::Transform { expr: inner, mapper } => {
                let checked = self.check_expr(inner, None);
                self.check_combinator_call_with_recv(
                    checked,
                    "map",
                    &[CallArg::positional((**mapper).clone())],
                    expected,
                    span,
                )
            }
            ExprKind::TryChain { expr: inner, mapper } => {
                let checked = self.check_expr(inner, None);
                self.check_combinator_call_with_recv(
                    checked,
                    "andThen",
                    &[CallArg::positional((**mapper).clone())],
                    expected,
                    span,
                )
            }
            ExprKind::Recover { expr: inner, handler } => {
                let checked = self.check_expr(inner, None);
                self.check_combinator_call_with_recv(
                    checked,
                    "recover",
                    &[CallArg::positional((**handler).clone())],
                    expected,
                    span,
                )
            }
            ExprKind::ChangeError { expr: inner, mapper } => {
                let checked = self.check_expr(inner, None);
                self.check_combinator_call_with_recv(
                    checked,
                    "mapError",
                    &[CallArg::positional((**mapper).clone())],
                    expected,
                    span,
                )
            }
            ExprKind::OrDefault {
                expr: inner,
                fallback,
            } => {
                let checked = self.check_expr(inner, None);
                let (inner_ty, is_result) = match checked.ty.clone() {
                    Type::Optional(t) => (*t, false),
                    Type::Result(t, _) => (*t, true),
                    Type::Host { .. } => (Type::Unknown, true),
                    other => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "'or default' requires Optional or Result, found '{}'",
                                other
                            ),
                            inner.span,
                        ));
                        (Type::Unknown, false)
                    }
                };
                let hint = if inner_ty == Type::Unknown {
                    expected
                } else {
                    Some(&inner_ty)
                };
                let mut fb = self.check_expr(fallback, hint);
                let final_ty = unify_types(&inner_ty, &fb.ty).unwrap_or_else(|| {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!(
                            "Fallback in 'or default' expects '{}', found '{}'",
                            inner_ty, fb.ty
                        ),
                        fallback.span,
                    ));
                    inner_ty.clone()
                });
                patch_expr_type(&mut fb, &final_ty);
                CheckedExpr {
                    kind: CheckedExprKind::OrDefault {
                        expr: Box::new(checked),
                        fallback: Box::new(fb),
                        is_result,
                    },
                    ty: final_ty,
                    span,
                }
            }
            ExprKind::LengthOf(inner) => {
                let checked = self.check_expr(inner, None);
                if !matches!(
                    checked.ty,
                    Type::Text | Type::List(_) | Type::Map(_, _) | Type::Unknown
                ) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!(
                            "'size of' / 'length of' requires Text, List, or Map, found '{}'",
                            checked.ty
                        ),
                        inner.span,
                    ));
                }
                CheckedExpr {
                    kind: CheckedExprKind::LengthOf(Box::new(checked)),
                    ty: Type::Whole,
                    span,
                }
            }
            ExprKind::Retry { call, policy } => {
                let (call, ty) = self.check_task(call);
                if policy.retries > 0
                    && let CheckedExprKind::Call {
                        callee: CallTarget::ModuleFunc { module_id, name },
                        args,
                    } = &call.kind
                {
                    let safe = self.checker.project.modules[*module_id]
                        .module
                        .functions
                        .iter()
                        .any(|f| f.name == *name && f.retryable);
                    if !safe || args.iter().any(|a| self.is_affine_type(&a.ty)) {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E319",
                            "Retries need a 'retryable async function' and reusable arguments",
                            span,
                        ));
                    }
                }
                let timeout = if let Type::Result(_, err) = &ty {
                    policy.timeout.and_then(|ms|{
                        let kind=match err.as_ref() {
                            Type::Text=>CheckedExprKind::StringLit("timeout".into()),
                            Type::Choice{module_id,name,type_args} if type_args.is_empty() && self.checker.lookup_choice(*module_id,name).is_some_and(|c|c.variants.iter().any(|v|v.name=="timeout" && v.fields.is_empty()))=>{
                                CheckedExprKind::ChoiceUnit{module_id:*module_id,choice_name:name.clone(),variant_name:"timeout".into()}
                            }
                            _=>{
                                self.checker.diagnostics.push(Diagnostic::error("E303","A deadline needs a Text error or a choice with a 'timeout' case",span));
                                return None
                            }
                        };
                        let value=CheckedExpr{kind,ty:err.as_ref().clone(),span};
                        let failure=CheckedExprKind::Call{callee:CallTarget::Builtin(BuiltinFunc::Error),args:vec![value]};
                        Some((ms,Box::new(CheckedExpr{kind:failure,ty:ty.clone(),span})))
                    })
                } else {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        "Retries and timeouts require a fallible call",
                        span,
                    ));
                    None
                };
                let policy = RetryPolicy {
                    retries: policy.retries,
                    wait_ms: policy.wait_ms,
                    timeout,
                };
                CheckedExpr {
                    ty,
                    kind: CheckedExprKind::Retry {
                        call: Box::new(call),
                        policy,
                    },
                    span,
                }
            }
            ExprKind::Batch {
                item,
                list,
                limit,
                call,
            } => {
                let list = Box::new(self.check_expr(list, None));
                let elem = match &list.ty {
                    Type::List(t) => t.as_ref().clone(),
                    _ => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            "Concurrent collection requires a list",
                            span,
                        ));
                        Type::Unknown
                    }
                };
                self.push_scope();
                self.define_local(item.clone(), elem, false);
                let (call, out) = self.check_task(call);
                self.pop_scope();
                CheckedExpr {
                    ty: Type::List(Box::new(out)),
                    kind: CheckedExprKind::Batch {
                        item: item.clone(),
                        list,
                        limit: *limit,
                        call: Box::new(call),
                    },
                    span,
                }
            }
            ExprKind::Rows {
                list,
                filters,
                order,
                take,
            } => {
                let list = Box::new(self.check_expr(list, None));
                let elem = match &list.ty {
                    Type::List(t) => t.as_ref().clone(),
                    _ => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            "'from' requires a list",
                            span,
                        ));
                        Type::Unknown
                    }
                };
                self.push_scope();
                self.define_local(QUERY_ROW.into(), elem.clone(), false);
                let filters: Vec<_> = filters
                    .iter()
                    .map(|f| {
                        let c = self.check_expr(f, Some(&Type::Flag));
                        self.require_operand(&c, &Type::Flag, "where");
                        c
                    })
                    .collect();
                self.pop_scope();
                if let Some((field, _)) = order
                    && !matches!(
                        self.record_field(&elem, field),
                        Some(Type::Whole | Type::Text | Type::Decimal)
                    )
                {
                    self.checker.diagnostics.push(Diagnostic::error("E308",format!("'order by' requires an Integer, Float or Text field of {elem}, found '{field}'"),span));
                }
                let take = take.as_ref().map(|n| {
                    let c = self.check_expr(n, Some(&Type::Whole));
                    self.require_operand(&c, &Type::Whole, "take");
                    Box::new(c)
                });
                if filters.is_empty() && order.is_none() && take.is_none() {
                    return *list;
                }
                CheckedExpr {
                    ty: list.ty.clone(),
                    kind: CheckedExprKind::Rows {
                        list,
                        filters,
                        order: order.clone(),
                        take,
                    },
                    span,
                }
            }
            ExprKind::Distinct(list) => {
                let list = Box::new(self.check_expr(list, expected));
                if !matches!(&list.ty,Type::List(t) if matches!(**t,Type::Whole|Type::Text|Type::Flag))
                {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        "'distinct' requires Integer, Text or Boolean values",
                        span,
                    ));
                }
                CheckedExpr {
                    ty: list.ty.clone(),
                    kind: CheckedExprKind::Distinct(list),
                    span,
                }
            }
            ExprKind::OptionalField { target, field } => {
                let target = Box::new(self.check_expr(target, None));
                let ty = if let Type::Optional(t) = &target.ty
                    && let Some(ty) = self.record_field(t, field)
                {
                    ty
                } else {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E308",
                        format!(
                            "'?.{field}' needs an optional record with field '{field}', found {}",
                            target.ty
                        ),
                        span,
                    ));
                    Type::Unknown
                };
                let flatten = matches!(ty, Type::Optional(_));
                CheckedExpr {
                    ty: if flatten {
                        ty
                    } else {
                        Type::Optional(Box::new(ty))
                    },
                    kind: CheckedExprKind::OptionalField {
                        target,
                        field: field.clone(),
                        flatten,
                    },
                    span,
                }
            }
            ExprKind::Clamp { value, low, high } => {
                let value = Box::new(self.check_expr(value, None));
                let low = Box::new(self.check_expr(low, Some(&value.ty)));
                let high = Box::new(self.check_expr(high, Some(&value.ty)));
                if !matches!(value.ty, Type::Whole | Type::Decimal) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        "'clamp' requires an Integer or Float",
                        span,
                    ));
                }
                self.require_operand(&low, &value.ty, "clamp");
                self.require_operand(&high, &value.ty, "clamp");
                CheckedExpr {
                    ty: value.ty.clone(),
                    kind: CheckedExprKind::Clamp { value, low, high },
                    span,
                }
            }
            ExprKind::Round(value) => {
                let value = Box::new(self.check_expr(value, Some(&Type::Decimal)));
                self.require_operand(&value, &Type::Decimal, "round");
                CheckedExpr {
                    ty: Type::Decimal,
                    kind: CheckedExprKind::Round(value),
                    span,
                }
            }
            ExprKind::Percent {
                value,
                rate,
                subtract,
            } => {
                let value = Box::new(self.check_expr(value, Some(&Type::Whole)));
                let rate = Box::new(self.check_expr(rate, Some(&Type::Whole)));
                self.require_operand(&value, &Type::Whole, "percent");
                self.require_operand(&rate, &Type::Whole, "percent");
                CheckedExpr {
                    ty: Type::Whole,
                    kind: CheckedExprKind::Percent {
                        value,
                        rate,
                        subtract: *subtract,
                    },
                    span,
                }
            }
            ExprKind::LastOf(list) => {
                let lst = self.check_expr(list, None);
                let elem_ty = match lst.ty.clone() {
                    Type::List(t) => *t,
                    Type::Unknown => Type::Unknown,
                    other => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!("'last of' requires a List, found '{}'", other),
                            list.span,
                        ));
                        Type::Unknown
                    }
                };
                CheckedExpr {
                    kind: CheckedExprKind::LastOf(Box::new(lst)),
                    ty: Type::Optional(Box::new(elem_ty)),
                    span,
                }
            }
            ExprKind::FilterList {
                item_var,
                list,
                predicate,
            } => {
                let lst = self.check_expr(list, None);
                let elem_ty = match lst.ty.clone() {
                    Type::List(t) => *t,
                    Type::Unknown => Type::Unknown,
                    other => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!("'keep ... in ...' requires a List, found '{}'", other),
                            list.span,
                        ));
                        Type::Unknown
                    }
                };
                self.push_scope();
                self.define_local(item_var.clone(), elem_ty.clone(), false);
                let pred = self.check_expr(predicate, Some(&Type::Flag));
                if pred.ty != Type::Flag && pred.ty != Type::Unknown {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("Condition in 'keep ... where ...' must be 'Boolean', found '{}'", pred.ty),
                        predicate.span,
                    ));
                }
                self.pop_scope();
                CheckedExpr {
                    kind: CheckedExprKind::FilterList {
                        item_var: item_var.clone(),
                        item_ty: elem_ty.clone(),
                        list: Box::new(lst),
                        predicate: Box::new(pred),
                    },
                    ty: Type::List(Box::new(elem_ty)),
                    span,
                }
            }
            ExprKind::MapList {
                item_var,
                list,
                transform,
            } => {
                let lst = self.check_expr(list, None);
                let elem_ty = match lst.ty.clone() {
                    Type::List(t) => *t,
                    Type::Unknown => Type::Unknown,
                    other => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!("'collect ... for each ...' requires a List, found '{}'", other),
                            list.span,
                        ));
                        Type::Unknown
                    }
                };
                let exp_elem = match expected {
                    Some(Type::List(inner)) => Some(inner.as_ref()),
                    _ => None,
                };
                self.push_scope();
                self.define_local(item_var.clone(), elem_ty.clone(), false);
                let tr = self.check_expr(transform, exp_elem);
                if item_var == QUERY_ROW && matches!(tr.ty, Type::Future(_) | Type::Nothing) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        "'select' requires a value. Use 'run up to' for async calls.",
                        transform.span,
                    ));
                }
                let out_ty = tr.ty.clone();
                self.pop_scope();
                CheckedExpr {
                    kind: CheckedExprKind::MapList {
                        item_var: item_var.clone(),
                        item_ty: elem_ty,
                        list: Box::new(lst),
                        transform: Box::new(tr),
                        out_ty: out_ty.clone(),
                    },
                    ty: Type::List(Box::new(out_ty)),
                    span,
                }
            }
            ExprKind::SumOf(list) | ExprKind::FastSumOf(list) => {
                let associative = matches!(expr.kind, ExprKind::FastSumOf(_));
                let lst = self.check_expr(list, None);
                let (is_float, out_ty) = match lst.ty.clone() {
                    Type::List(t) if *t == Type::Whole => (false, Type::Whole),
                    Type::List(t) if *t == Type::Decimal => (true, Type::Decimal),
                    Type::Unknown => (false, Type::Whole),
                    other => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "'sum of' requires a List of Integer or Float, found '{}'",
                                other
                            ),
                            list.span,
                        ));
                        (false, Type::Whole)
                    }
                };
                CheckedExpr {
                    kind: CheckedExprKind::SumOf {
                        list: Box::new(lst),
                        is_float,
                        associative,
                    },
                    ty: out_ty,
                    span,
                }
            }
            ExprKind::JoinText { list, sep } => {
                let lst = self.check_expr(list, Some(&Type::List(Box::new(Type::Text))));
                let s = self.check_expr(sep, Some(&Type::Text));
                if !matches!(&lst.ty, Type::List(t) if **t == Type::Text) && lst.ty != Type::Unknown
                {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("'join ... with ...' requires a List of Text, found '{}'", lst.ty),
                        list.span,
                    ));
                }
                if s.ty != Type::Text && s.ty != Type::Unknown {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("Separator in 'join ... with ...' must be 'Text', found '{}'", s.ty),
                        sep.span,
                    ));
                }
                CheckedExpr {
                    kind: CheckedExprKind::JoinText {
                        list: Box::new(lst),
                        sep: Box::new(s),
                    },
                    ty: Type::Text,
                    span,
                }
            }
            ExprKind::ItemAt { index, list } => {
                let idx = self.check_expr(index, Some(&Type::Whole));
                if idx.ty != Type::Whole && idx.ty != Type::Unknown {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("List index must be 'Integer', found '{}'", idx.ty),
                        index.span,
                    ));
                }
                let lst = self.check_expr(list, None);
                let elem_ty = match lst.ty.clone() {
                    Type::List(t) => *t,
                    other => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!("'item at ... in ...' requires a List, found '{}'", other),
                            list.span,
                        ));
                        Type::Unknown
                    }
                };
                CheckedExpr {
                    kind: CheckedExprKind::ItemAt {
                        index: Box::new(idx),
                        list: Box::new(lst),
                    },
                    ty: Type::Optional(Box::new(elem_ty)),
                    span,
                }
            }
            ExprKind::ValueAt { key, map } => {
                let m = self.check_expr(map, None);
                let (k_ty, v_ty) = match m.ty.clone() {
                    Type::Map(k, v) => (*k, *v),
                    other => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!("'value at ... in ...' requires a Map, found '{}'", other),
                            map.span,
                        ));
                        (Type::Unknown, Type::Unknown)
                    }
                };
                let mut k = self.check_expr(key, Some(&k_ty));
                if !types_compatible(&k_ty, &k.ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("Map lookup expects key of type '{}', found '{}'", k_ty, k.ty),
                        key.span,
                    ));
                } else {
                    patch_expr_type(&mut k, &k_ty);
                }
                CheckedExpr {
                    kind: CheckedExprKind::ValueAt {
                        key: Box::new(k),
                        map: Box::new(m),
                    },
                    ty: Type::Optional(Box::new(v_ty)),
                    span,
                }
            }
            ExprKind::IfExpr {
                condition,
                then_expr,
                else_expr,
            } => {
                // Flow-sensitive narrowing in `if` expressions:
                // - `if firstItem exists [and guard] then firstItem.title otherwise "Unknown"`
                // - `if firstItem is missing then "Unknown" otherwise firstItem.title`
                if let Some(info) = extract_opt_narrowing(condition)
                    && let Some(binding) = self.lookup_local(&info.var_name)
                    && !binding.mutable
                    && let Type::Optional(inner_ty) = binding.ty.clone()
                    && (info.positive || info.extra_guard.is_none())
                {
                    let checked_subj = CheckedExpr {
                        kind: CheckedExprKind::LocalVar(info.var_name.clone()),
                        ty: binding.ty,
                        span: info.var_span,
                    };
                    let (narrow_branch, fallback_branch) = if info.positive {
                        (then_expr, else_expr)
                    } else {
                        (else_expr, then_expr)
                    };
                    self.push_scope();
                    self.define_local(info.var_name.clone(), *inner_ty, false);
                    let guard = info.extra_guard.map(|g_expr| {
                        let g = self.check_expr(g_expr, Some(&Type::Flag));
                        if g.ty != Type::Flag && g.ty != Type::Unknown {
                            self.checker.diagnostics.push(Diagnostic::error(
                                "E303",
                                format!("Logical operator requires 'Boolean', found '{}'", g.ty),
                                g_expr.span,
                            ));
                        }
                        Box::new(g)
                    });
                    let mut narrow_c = self.check_expr(narrow_branch, expected);
                    self.pop_scope();
                    let fb_hint = expected.or(if narrow_c.ty == Type::Unknown {
                        None
                    } else {
                        Some(&narrow_c.ty)
                    });
                    let mut fb_c = self.check_expr(fallback_branch, fb_hint);
                    let final_ty = unify_types(&narrow_c.ty, &fb_c.ty).unwrap_or_else(|| {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "Branches of 'if' expression have incompatible types: '{}' vs '{}'",
                                narrow_c.ty, fb_c.ty
                            ),
                            span,
                        ));
                        narrow_c.ty.clone()
                    });
                    patch_expr_type(&mut narrow_c, &final_ty);
                    patch_expr_type(&mut fb_c, &final_ty);
                    return CheckedExpr {
                        kind: CheckedExprKind::IfNarrow {
                            subject: Box::new(checked_subj),
                            binding: info.var_name,
                            is_result: false,
                            guard,
                            then_expr: Box::new(narrow_c),
                            else_expr: Box::new(fb_c),
                        },
                        ty: final_ty,
                        span,
                    };
                }

                let cond = self.check_expr(condition, Some(&Type::Flag));
                if cond.ty != Type::Flag && cond.ty != Type::Unknown {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("Condition in 'if' expression must be 'Boolean', found '{}'", cond.ty),
                        condition.span,
                    ));
                }
                let mut then_c = self.check_expr(then_expr, expected);
                let else_hint = expected.or(if then_c.ty == Type::Unknown {
                    None
                } else {
                    Some(&then_c.ty)
                });
                let mut else_c = self.check_expr(else_expr, else_hint);
                let final_ty = unify_types(&then_c.ty, &else_c.ty).unwrap_or_else(|| {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!(
                            "Branches of 'if' expression have incompatible types: '{}' vs '{}'",
                            then_c.ty, else_c.ty
                        ),
                        span,
                    ));
                    then_c.ty.clone()
                });
                patch_expr_type(&mut then_c, &final_ty);
                patch_expr_type(&mut else_c, &final_ty);
                CheckedExpr {
                    kind: CheckedExprKind::IfExpr {
                        condition: Box::new(cond),
                        then_expr: Box::new(then_c),
                        else_expr: Box::new(else_c),
                    },
                    ty: final_ty,
                    span,
                }
            }
        }
    }

    fn enclosing_result_err_type(&self) -> Option<Type> {
        let enclosing_res = if let Some(yt) = &self.yield_type {
            yt.clone()
        } else if self.expected_return != Type::Unknown {
            self.expected_return.clone()
        } else {
            self.inferred_return.clone().unwrap_or(Type::Unknown)
        };
        match enclosing_res {
            Type::Result(_, err) => Some(*err),
            _ => None,
        }
    }

    fn wrap_checked_or_fail(&mut self, checked: CheckedExpr, inner_span: Span, span: Span) -> CheckedExpr {
        let in_gen = self.yield_type.is_some();
        if let Type::Host { target, .. } = checked.ty.clone() {
            let enclosing_res = if let Some(yt) = &self.yield_type {
                yt.clone()
            } else if self.expected_return != Type::Unknown {
                self.expected_return.clone()
            } else {
                self.inferred_return.clone().unwrap_or(Type::Unknown)
            };
            let (enc_ok, enc_err) = match enclosing_res {
                Type::Result(ok, err) => (*ok, *err),
                _ => (Type::Unknown, Type::Text),
            };
            return CheckedExpr {
                kind: CheckedExprKind::OrFail {
                    expr: Box::new(checked),
                    ok_ty: Type::Host {
                        target,
                        go_type: None,
                    },
                    err_ty: enc_err,
                    enclosing_ok_ty: enc_ok,
                    in_generator: in_gen,
                },
                ty: Type::Host {
                    target,
                    go_type: None,
                },
                span,
            };
        }
        let Type::Result(ok_ty, err_ty) = checked.ty.clone() else {
            let mut diag = Diagnostic::error(
                "E303",
                format!("'or fail' requires a fallible Result expression, found '{}'", checked.ty),
                inner_span,
            );
            if matches!(checked.ty, Type::Optional(_)) {
                diag = diag.with_hint("Use 'or fail with <error>' to provide an error for an optional value");
            }
            self.checker.diagnostics.push(diag);
            return CheckedExpr {
                kind: CheckedExprKind::OrFail {
                    expr: Box::new(checked),
                    ok_ty: Type::Unknown,
                    err_ty: Type::Unknown,
                    enclosing_ok_ty: Type::Unknown,
                    in_generator: in_gen,
                },
                ty: Type::Unknown,
                span,
            };
        };
        let enclosing_res = if let Some(yt) = &self.yield_type {
            yt.clone()
        } else if self.expected_return != Type::Unknown {
            self.expected_return.clone()
        } else {
            self.inferred_return.clone().unwrap_or(Type::Unknown)
        };
        let enclosing_ok_ty = match enclosing_res {
            Type::Result(enc_ok, enc_err) => {
                if !types_compatible(&enc_err, &err_ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!(
                            "'or fail' error type '{}' does not match enclosing error type '{}'",
                            err_ty, enc_err
                        ),
                        span,
                    ));
                }
                *enc_ok
            }
            Type::Unknown => {
                self.record_inferred_return(
                    &Type::Result(Box::new(Type::Unknown), err_ty.clone()),
                    span,
                );
                Type::Unknown
            }
            other => {
                self.checker.diagnostics.push(
                    Diagnostic::error(
                        "E313",
                        format!(
                            "'or fail' can only be used inside an action returning 'T or fails with E' or a stream emitting 'T or fails with E', found '{}'",
                            other
                        ),
                        span,
                    )
                    .with_hint("Declare 'returning T or fails with E' or 'emitting T or fails with E'"),
                );
                Type::Unknown
            }
        };
        CheckedExpr {
            kind: CheckedExprKind::OrFail {
                expr: Box::new(checked),
                ok_ty: (*ok_ty).clone(),
                err_ty: *err_ty,
                enclosing_ok_ty,
                in_generator: in_gen,
            },
            ty: *ok_ty,
            span,
        }
    }

    fn verify_phrase_slots(
        &mut self,
        declared: &[Vec<String>],
        called: Option<&[Vec<String>]>,
        span: Span,
    ) {
        let is_phrase = declared.len() > 1
            || declared.first().is_some_and(|w| w.len() > 1);
        if !is_phrase {
            return;
        }
        let Some(call_slots) = called else {
            return;
        };
        if call_slots != declared {
            self.checker.diagnostics.push(
                Diagnostic::error(
                    "E307",
                    format!(
                        "Call phrase '{}' does not match declaration '{}'",
                        format_phrase_slots(call_slots),
                        format_phrase_slots(declared),
                    ),
                    span,
                )
                .with_hint(format!("Use '{}'", format_phrase_slots(declared))),
            );
        }
    }

    fn check_method_or_combinator_call(
        &mut self,
        receiver: &Expr,
        method: &str,
        args: &[CallArg],
        phrase_slots: Option<&[Vec<String>]>,
        expected: Option<&Type>,
        span: Span,
    ) -> CheckedExpr {
        let recv = self.check_expr(receiver, None);
        if let Type::Class {
            module_id,
            name: class_name,
            ..
        } = recv.ty.clone()
        {
            if let Some(cls) = self.checker.lookup_class(module_id, &class_name).cloned()
                && let Some(msig) = cls.methods.get(method)
            {
                self.verify_phrase_slots(&msig.phrase_slots, phrase_slots, span);
                let checked_args = self.check_arg_list(method, &msig.params, args, span);
                let res_ty = if msig.is_async && !msig.is_generator {
                    Type::Future(Box::new(msig.ret.clone()))
                } else {
                    msig.ret.clone()
                };
                return CheckedExpr {
                    kind: CheckedExprKind::ClassMethodCall {
                        receiver: Box::new(recv),
                        class_module_id: module_id,
                        class_name,
                        method_name: method.to_string(),
                        args: checked_args,
                    },
                    ty: res_ty,
                    span,
                };
            }
            self.checker.diagnostics.push(Diagnostic::error(
                "E314",
                format!("Class '{}' has no method named '{}'", class_name, method),
                span,
            ));
            return CheckedExpr {
                kind: CheckedExprKind::ListLit(vec![]),
                ty: Type::Unknown,
                span,
            };
        }
        if let Type::Host {
            target: host_target,
            go_type: ref recv_go_ty,
        } = recv.ty.clone()
        {
            return self.check_host_method_call(
                recv,
                recv_go_ty.as_deref(),
                method,
                args,
                host_target,
                span,
            );
        }
        if let Type::External { module_id, name, .. } = recv.ty.clone() {
            let host_target = self
                .checker
                .scopes
                .get(module_id)
                .and_then(|s| s.external_types.get(&name))
                .and_then(|d| d.target_types.keys().next().copied())
                .unwrap_or(Target::TypeScript);
            return self.check_host_method_call(recv, None, method, args, host_target, span);
        }
        self.check_combinator_call_with_recv(recv, method, args, expected, span)
    }

    fn check_host_method_call(
        &mut self,
        recv: CheckedExpr,
        recv_go_ty: Option<&str>,
        method: &str,
        args: &[CallArg],
        host_target: Target,
        span: Span,
    ) -> CheckedExpr {
        self.verify_host_target(host_target, method, span);
        self.reject_named_args(&format!("inferred host method '{}'", method), args);
        let go_sig = if host_target == Target::Go {
            if let CheckedExprKind::HostSymbol { package, .. } = &recv.kind {
                self.checker.go_inspector.lookup_callable(package, method)
            } else if let Some(gt) = recv_go_ty
                && let Some((pkg, raw_ty)) = gt.split_once("::")
            {
                let type_short = raw_ty
                    .trim_start_matches('*')
                    .rsplit('.')
                    .next()
                    .unwrap_or(raw_ty);
                let sym = format!("{}.{}", type_short, method);
                self.checker.go_inspector.lookup_callable(pkg, &sym)
            } else {
                None
            }
        } else {
            None
        };

        let mut checked_args = Vec::with_capacity(args.len());
        let mut go_int_casts = Vec::with_capacity(args.len());
        for (idx, arg) in args.iter().enumerate() {
            let param_info = go_sig.as_ref().and_then(|s| s.params.get(idx));
            go_int_casts.push(param_info.is_some_and(|p| p.needs_int_cast));
            let expected_arg = if let Some(pi) = param_info
                && let Some(handler_params) = &pi.is_handler_func
            {
                let ps = handler_params
                    .iter()
                    .map(|gt| go_type_str_to_clarity_type(gt))
                    .collect();
                Some(Type::Function {
                    params: ps,
                    ret: Box::new(Type::Nothing),
                })
            } else {
                None
            };
            let ca = if expected_arg.is_none()
                && host_target == Target::TypeScript
                && matches!(arg.value.kind, ExprKind::Lambda { .. })
            {
                self.check_host_inferred_lambda(&arg.value, host_target)
            } else {
                self.check_expr(&arg.value, expected_arg.as_ref())
            };
            checked_args.push(ca);
        }

        let (ret_ty, go_returns_error, go_wrap_int64) = if let Some(sig) = go_sig {
            let returns_error = sig.ret.returns_error;
            let wrap_int64 = sig.ret.value_types.first().is_some_and(|t| t == "int");
            let val_ty = match sig.ret.value_types.first() {
                None => Type::Nothing,
                Some(gt) => go_type_str_to_clarity_type(gt),
            };
            let final_ty = if returns_error {
                Type::Result(Box::new(val_ty), Box::new(Type::Text))
            } else {
                val_ty
            };
            (final_ty, returns_error, wrap_int64)
        } else {
            (
                Type::Host {
                    target: host_target,
                    go_type: None,
                },
                false,
                false,
            )
        };

        let member_expr = CheckedExpr {
            kind: CheckedExprKind::HostMember {
                target_expr: Box::new(recv),
                member: method.to_string(),
                host_target,
            },
            ty: Type::Host {
                target: host_target,
                go_type: None,
            },
            span,
        };
        CheckedExpr {
            kind: CheckedExprKind::HostCall {
                callee: Box::new(member_expr),
                args: checked_args,
                host_target,
                go_int_casts,
                go_returns_error,
                go_wrap_int64,
            },
            ty: ret_ty,
            span,
        }
    }

    fn check_host_inferred_lambda(&mut self, expr: &Expr, host_target: Target) -> CheckedExpr {
        let ExprKind::Lambda { params, body } = &expr.kind else {
            return self.check_expr(expr, None);
        };
        let hint_params: Vec<Type> = params
            .iter()
            .map(|_| Type::Host {
                target: host_target,
                go_type: None,
            })
            .collect();
        let hint = Type::Function {
            params: hint_params,
            ret: Box::new(Type::Unknown),
        };
        self.check_lambda(params, body, Some(&hint), expr.span)
    }

    fn verify_host_target(&mut self, host_target: Target, sym: &str, span: Span) {
        for &req in &self.required_targets {
            if req != host_target {
                self.checker.diagnostics.push(Diagnostic::error(
                    "E401",
                    format!(
                        "Host symbol '{}' is bound for target '{}', not '{}'",
                        sym,
                        host_target.as_str(),
                        req.as_str()
                    ),
                    span,
                ));
            }
        }
    }

    fn check_combinator_call_with_recv(
        &mut self,
        recv: CheckedExpr,
        method: &str,
        args: &[CallArg],
        expected: Option<&Type>,
        span: Span,
    ) -> CheckedExpr {
        let is_supported_combinator = matches!(
            (&recv.ty, method),
            (Type::Result(_, _), "map" | "andThen" | "mapError" | "recover")
                | (Type::Optional(_), "map" | "andThen" | "orError")
        );
        if !is_supported_combinator {
            let mut diag = Diagnostic::error(
                "E314",
                format!("Type '{}' has no method named '{}'", recv.ty, method),
                span,
            );
            match (&recv.ty, method) {
                (Type::Text | Type::List(_) | Type::Map(_, _), "isEmpty" | "is_empty") => {
                    diag = diag.with_hint("Use 'expr is empty' instead of '.isEmpty()'");
                }
                (Type::Text | Type::List(_) | Type::Map(_, _), "len" | "size" | "length") => {
                    diag = diag.with_hint("Use 'size of expr' or 'expr.length' (property without parentheses)");
                }
                (Type::Text | Type::List(_) | Type::Map(_, _), "includes" | "contains" | "has") => {
                    diag = diag.with_hint("Use 'expr contains item' (or 'item is in expr')");
                }
                (Type::List(_), "push" | "add" | "append") => {
                    diag = diag.with_hint("Use 'append item to list' on a mutable list");
                }
                (Type::List(_), "join") => {
                    diag = diag.with_hint("Use 'join list with \", \"'");
                }
                (Type::List(_), "filter") => {
                    diag = diag.with_hint("Use 'keep item in list where <condition>'");
                }
                (Type::List(_), "map") => {
                    diag = diag.with_hint("Use 'collect <expr> for each item in list'");
                }
                (Type::List(_), "first") => {
                    diag = diag.with_hint("Use 'first of list' (or 'list[0]')");
                }
                (Type::List(_), "last") => {
                    diag = diag.with_hint("Use 'last of list'");
                }
                (Type::Map(_, _), "get") => {
                    diag = diag.with_hint("Use 'lookup key in map' (or 'map[key]')");
                }
                (_, "unwrapOr" | "unwrap_or") => {
                    diag = diag.with_hint(
                        "Use 'expr or default fallback' instead of '.unwrapOr(fallback)'",
                    );
                }
                (_, "okOr" | "ok_or") => {
                    diag = diag.with_hint("Use '.orError(err)' to convert optional to Result");
                }
                (_, "orElse" | "or_else") => {
                    diag = diag.with_hint("Use '.recover(fn)' to recover from a Result error");
                }
                (_, "and_then") => diag = diag.with_hint("Use '.andThen(fn)'"),
                (_, "map_error") => diag = diag.with_hint("Use '.mapError(fn)'"),
                _ => {}
            }
            self.checker.diagnostics.push(diag);
            return CheckedExpr {
                kind: CheckedExprKind::ListLit(vec![]),
                ty: Type::Unknown,
                span,
            };
        }
        self.reject_named_args(&format!("combinator '.{}'", method), args);
        if args.len() != 1 {
            self.checker.diagnostics.push(Diagnostic::error(
                "E314",
                format!("Combinator '.{}' expects 1 argument, found {}", method, args.len()),
                span,
            ));
            return CheckedExpr {
                kind: CheckedExprKind::ListLit(vec![]),
                ty: Type::Unknown,
                span,
            };
        }
        let arg = &args[0].value;

        match (recv.ty.clone(), method) {
            (Type::Result(ok_ty, err_ty), "map") => {
                let exp_out = match expected {
                    Some(Type::Result(u, _)) => u.as_ref().clone(),
                    _ => Type::Unknown,
                };
                let fn_hint = Type::Function {
                    params: vec![(*ok_ty).clone()],
                    ret: Box::new(exp_out),
                };
                let f = self.check_expr(arg, Some(&fn_hint));
                let out_ty = match &f.ty {
                    Type::Function { params, ret }
                        if params.len() == 1 && types_compatible(&ok_ty, &params[0]) =>
                    {
                        ret.as_ref().clone()
                    }
                    other => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "'.map' on Result expects function({}) returning U, found '{}'",
                                ok_ty, other
                            ),
                            arg.span,
                        ));
                        Type::Unknown
                    }
                };
                CheckedExpr {
                    kind: CheckedExprKind::Combinator {
                        receiver: Box::new(recv),
                        kind: CombinatorKind::ResultMap,
                        arg: Box::new(f),
                    },
                    ty: Type::Result(Box::new(out_ty), err_ty),
                    span,
                }
            }
            (Type::Result(ok_ty, err_ty), "andThen") => {
                let exp_ok = match expected {
                    Some(Type::Result(u, _)) => u.as_ref().clone(),
                    _ => Type::Unknown,
                };
                let fn_hint = Type::Function {
                    params: vec![(*ok_ty).clone()],
                    ret: Box::new(Type::Result(Box::new(exp_ok), err_ty.clone())),
                };
                let f = self.check_expr(arg, Some(&fn_hint));
                let out_ok = match &f.ty {
                    Type::Function { params, ret }
                        if params.len() == 1 && types_compatible(&ok_ty, &params[0]) =>
                    {
                        match ret.as_ref() {
                            Type::Result(u, e2) if types_compatible(&err_ty, e2) => {
                                u.as_ref().clone()
                            }
                            other => {
                                self.checker.diagnostics.push(Diagnostic::error(
                                    "E303",
                                    format!(
                                        "'.andThen' callback must return Result<U, {}>, found '{}'",
                                        err_ty, other
                                    ),
                                    arg.span,
                                ));
                                Type::Unknown
                            }
                        }
                    }
                    other => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "'.andThen' expects fn({}) -> Result<U, {}>, found '{}'",
                                ok_ty, err_ty, other
                            ),
                            arg.span,
                        ));
                        Type::Unknown
                    }
                };
                CheckedExpr {
                    kind: CheckedExprKind::Combinator {
                        receiver: Box::new(recv),
                        kind: CombinatorKind::ResultAndThen,
                        arg: Box::new(f),
                    },
                    ty: Type::Result(Box::new(out_ok), err_ty),
                    span,
                }
            }
            (Type::Result(ok_ty, err_ty), "mapError") => {
                let exp_err = match expected {
                    Some(Type::Result(_, f_ty)) => f_ty.as_ref().clone(),
                    _ => Type::Unknown,
                };
                let fn_hint = Type::Function {
                    params: vec![(*err_ty).clone()],
                    ret: Box::new(exp_err),
                };
                let f = self.check_expr(arg, Some(&fn_hint));
                let new_err = match &f.ty {
                    Type::Function { params, ret }
                        if params.len() == 1 && types_compatible(&err_ty, &params[0]) =>
                    {
                        ret.as_ref().clone()
                    }
                    other => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "'.mapError' expects fn({}) -> F, found '{}'",
                                err_ty, other
                            ),
                            arg.span,
                        ));
                        Type::Unknown
                    }
                };
                CheckedExpr {
                    kind: CheckedExprKind::Combinator {
                        receiver: Box::new(recv),
                        kind: CombinatorKind::ResultMapError,
                        arg: Box::new(f),
                    },
                    ty: Type::Result(ok_ty, Box::new(new_err)),
                    span,
                }
            }
            (Type::Result(ok_ty, err_ty), "recover") => {
                let exp_err = match expected {
                    Some(Type::Result(_, f_ty)) => f_ty.as_ref().clone(),
                    _ => Type::Unknown,
                };
                let fn_hint = Type::Function {
                    params: vec![(*err_ty).clone()],
                    ret: Box::new(Type::Result(ok_ty.clone(), Box::new(exp_err))),
                };
                let mut f = self.check_expr(arg, Some(&fn_hint));
                let mut new_err = match &f.ty {
                    Type::Function { params, ret }
                        if params.len() == 1 && types_compatible(&err_ty, &params[0]) =>
                    {
                        match ret.as_ref() {
                            Type::Result(t2, e2) if types_compatible(&ok_ty, t2) => {
                                e2.as_ref().clone()
                            }
                            other => {
                                self.checker.diagnostics.push(Diagnostic::error(
                                    "E303",
                                    format!(
                                        "'.recover' callback must return Result<{}, F>, found '{}'",
                                        ok_ty, other
                                    ),
                                    arg.span,
                                ));
                                Type::Unknown
                            }
                        }
                    }
                    other => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "'.recover' expects fn({}) -> Result<{}, F>, found '{}'",
                                err_ty, ok_ty, other
                            ),
                            arg.span,
                        ));
                        Type::Unknown
                    }
                };
                if new_err == Type::Unknown {
                    new_err = err_ty.as_ref().clone();
                    let patched_fn_ty = Type::Function {
                        params: vec![(*err_ty).clone()],
                        ret: Box::new(Type::Result(ok_ty.clone(), Box::new(new_err.clone()))),
                    };
                    patch_expr_type(&mut f, &patched_fn_ty);
                }
                CheckedExpr {
                    kind: CheckedExprKind::Combinator {
                        receiver: Box::new(recv),
                        kind: CombinatorKind::ResultOrElse,
                        arg: Box::new(f),
                    },
                    ty: Type::Result(ok_ty, Box::new(new_err)),
                    span,
                }
            }
            (Type::Optional(inner_ty), "map") => {
                let exp_out = match expected {
                    Some(Type::Optional(u)) => u.as_ref().clone(),
                    _ => Type::Unknown,
                };
                let fn_hint = Type::Function {
                    params: vec![(*inner_ty).clone()],
                    ret: Box::new(exp_out),
                };
                let f = self.check_expr(arg, Some(&fn_hint));
                let out_ty = match &f.ty {
                    Type::Function { params, ret }
                        if params.len() == 1 && types_compatible(&inner_ty, &params[0]) =>
                    {
                        ret.as_ref().clone()
                    }
                    other => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "'.map' on Option expects fn({}) -> U, found '{}'",
                                inner_ty, other
                            ),
                            arg.span,
                        ));
                        Type::Unknown
                    }
                };
                CheckedExpr {
                    kind: CheckedExprKind::Combinator {
                        receiver: Box::new(recv),
                        kind: CombinatorKind::OptionMap,
                        arg: Box::new(f),
                    },
                    ty: Type::Optional(Box::new(out_ty)),
                    span,
                }
            }
            (Type::Optional(inner_ty), "andThen") => {
                let exp_out = match expected {
                    Some(Type::Optional(u)) => u.as_ref().clone(),
                    _ => Type::Unknown,
                };
                let fn_hint = Type::Function {
                    params: vec![(*inner_ty).clone()],
                    ret: Box::new(Type::Optional(Box::new(exp_out))),
                };
                let f = self.check_expr(arg, Some(&fn_hint));
                let out_ty = match &f.ty {
                    Type::Function { params, ret }
                        if params.len() == 1 && types_compatible(&inner_ty, &params[0]) =>
                    {
                        match ret.as_ref() {
                            Type::Optional(u) => u.as_ref().clone(),
                            other => {
                                self.checker.diagnostics.push(Diagnostic::error(
                                    "E303",
                                    format!(
                                        "'.andThen' on Option must return Option<U>, found '{}'",
                                        other
                                    ),
                                    arg.span,
                                ));
                                Type::Unknown
                            }
                        }
                    }
                    other => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "'.andThen' on Option expects fn({}) -> Option<U>, found '{}'",
                                inner_ty, other
                            ),
                            arg.span,
                        ));
                        Type::Unknown
                    }
                };
                CheckedExpr {
                    kind: CheckedExprKind::Combinator {
                        receiver: Box::new(recv),
                        kind: CombinatorKind::OptionAndThen,
                        arg: Box::new(f),
                    },
                    ty: Type::Optional(Box::new(out_ty)),
                    span,
                }
            }
            (Type::Optional(inner_ty), "orError") => {
                let err_hint = match expected {
                    Some(Type::Result(_, e)) => Some(e.as_ref()),
                    _ => None,
                };
                let e = self.check_expr(arg, err_hint);
                let err_ty = e.ty.clone();
                CheckedExpr {
                    kind: CheckedExprKind::Combinator {
                        receiver: Box::new(recv),
                        kind: CombinatorKind::OptionOkOr,
                        arg: Box::new(e),
                    },
                    ty: Type::Result(inner_ty, Box::new(err_ty)),
                    span,
                }
            }
            (other, _) => {
                let mut diag = Diagnostic::error(
                    "E314",
                    format!("Type '{}' has no method named '{}'", other, method),
                    span,
                );
                match method {
                    "unwrapOr" | "unwrap_or" => {
                        diag = diag.with_hint(
                            "Use 'expr or default fallback' instead of '.unwrapOr(fallback)'",
                        );
                    }
                    "okOr" | "ok_or" => {
                        diag = diag.with_hint("Use '.orError(err)' to convert Option<T> to Result<T, E>");
                    }
                    "orElse" | "or_else" => {
                        diag = diag.with_hint("Use '.recover(fn)' to recover from a Result error");
                    }
                    "and_then" => diag = diag.with_hint("Use '.andThen(fn)'"),
                    "map_error" => diag = diag.with_hint("Use '.mapError(fn)'"),
                    _ => {}
                }
                self.checker.diagnostics.push(diag);
                CheckedExpr {
                    kind: CheckedExprKind::ListLit(vec![]),
                    ty: Type::Unknown,
                    span,
                }
            }
        }
    }

    fn check_lambda(
        &mut self,
        params: &[LambdaParam],
        body: &LambdaBody,
        expected: Option<&Type>,
        span: Span,
    ) -> CheckedExpr {
        let (exp_params, exp_ret) = match expected {
            Some(Type::Function { params, ret }) => (Some(params.as_slice()), Some(ret.as_ref())),
            _ => (None, None),
        };

        let mut resolved_params = Vec::with_capacity(params.len());
        for (i, p) in params.iter().enumerate() {
            let ty = if let Some(ann) = &p.ty {
                self.checker.resolve_type_in_module(self.mod_idx, ann)
            } else if let Some(eps) = exp_params
                && let Some(ep) = eps.get(i)
            {
                ep.clone()
            } else {
                self.checker.diagnostics.push(Diagnostic::error(
                    "E315",
                    format!(
                        "Could not infer type of lambda parameter '{}'; add a type annotation",
                        p.name
                    ),
                    p.span,
                ));
                Type::Unknown
            };
            resolved_params.push((p.name.clone(), ty));
        }

        let prev_expected_ret = self.expected_return.clone();
        let prev_inferred_ret = self.inferred_return.take();
        let prev_yield = self.yield_type.take();
        let prev_boundary = self.capture_boundary_depth;
        let prev_captures = std::mem::take(&mut self.captures);
        let prev_loop = self.loop_depth;

        self.expected_return = exp_ret.cloned().unwrap_or(Type::Unknown);
        self.capture_boundary_depth = self.scopes.len();
        self.loop_depth = 0;

        self.push_scope();
        for (pname, pty) in &resolved_params {
            self.define_local(pname.clone(), pty.clone(), false);
        }

        let (checked_body, ret_ty) = match body {
            LambdaBody::Expr(expr) => {
                let hint = if self.expected_return == Type::Unknown {
                    None
                } else {
                    Some(self.expected_return.clone())
                };
                let mut ce = self.check_expr(expr, hint.as_ref());
                let rt = if self.expected_return != Type::Unknown {
                    if let Some(u) = unify_types(&self.expected_return, &ce.ty) {
                        patch_expr_type(&mut ce, &u);
                        u
                    } else {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "Lambda return type mismatch: expected '{}', found '{}'",
                                self.expected_return, ce.ty
                            ),
                            expr.span,
                        ));
                        self.expected_return.clone()
                    }
                } else {
                    ce.ty.clone()
                };
                (CheckedLambdaBody::Expr(Box::new(ce)), rt)
            }
            LambdaBody::Block(block) => {
                let mut stmts = self.check_block_inner(block);
                let rt = if self.expected_return != Type::Unknown
                    && !self.expected_return.contains_unknown()
                {
                    self.expected_return.clone()
                } else if let Some(inferred) = self.inferred_return.clone() {
                    if let Some(unified) = unify_types(&self.expected_return, &inferred) {
                        unified
                    } else {
                        inferred
                    }
                } else {
                    Type::Nothing
                };
                // Back-patch return statements & OrFail enclosing types with resolved return type.
                patch_block_return_type(&mut stmts, &rt);
                if rt != Type::Nothing && !block_always_returns(&stmts) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E312",
                        format!("Lambda block must return '{}' on all paths", rt),
                        block.span,
                    ));
                }
                (CheckedLambdaBody::Block(stmts), rt)
            }
        };

        self.pop_scope();

        let inner_captures = std::mem::replace(&mut self.captures, prev_captures);
        // Propagate captures that also cross the outer lambda boundary if nested.
        for (cname, cty) in &inner_captures {
            if let Some(b) = self.lookup_local_depth(cname)
                && b < prev_boundary
            {
                self.captures.insert(cname.clone(), cty.clone());
            }
        }

        self.expected_return = prev_expected_ret;
        self.inferred_return = prev_inferred_ret;
        self.yield_type = prev_yield;
        self.capture_boundary_depth = prev_boundary;
        self.loop_depth = prev_loop;

        let param_tys = resolved_params.iter().map(|(_, t)| t.clone()).collect();
        CheckedExpr {
            kind: CheckedExprKind::Lambda {
                params: resolved_params,
                ret_ty: ret_ty.clone(),
                captures: inner_captures.into_iter().collect(),
                body: checked_body,
            },
            ty: Type::Function {
                params: param_tys,
                ret: Box::new(ret_ty),
            },
            span,
        }
    }

    fn lookup_local_depth(&self, name: &str) -> Option<usize> {
        for scope in self.scopes.iter().rev() {
            if let Some(b) = scope.get(name) {
                return Some(b.depth);
            }
        }
        None
    }

    fn try_check_capability_call(
        &mut self,
        cap_name: &str,
        method: &str,
        args: &[CallArg],
        target_span: Span,
        span: Span,
    ) -> Option<CheckedExpr> {
        let (cap_mod_id, cap_def) = self.checker.scopes[self.mod_idx]
            .capabilities
            .get(cap_name)
            .cloned()?;
        if self.in_pure {
            self.checker.diagnostics.push(Diagnostic::error(
                "E326",
                format!(
                    "Cannot call capability method '{}.{}' inside a 'pure' function",
                    cap_def.name, method
                ),
                span,
            ));
        }
        if !self.available_caps.contains(cap_name) && !self.available_caps.contains(&cap_def.name) {
            self.checker.diagnostics.push(
                Diagnostic::error(
                    "E325",
                    format!(
                        "Calling '{}.{}' requires capability '{}'",
                        cap_def.name, method, cap_def.name
                    ),
                    span,
                )
                .with_hint(format!(
                    "Add 'uses {{ {} }}' to the enclosing function or wrap the call in 'provide {{ {}: {{ ... }} }} {{ ... }}'",
                    cap_def.name, cap_def.name
                )),
            );
        }
        let Some(spec) = cap_def.methods.iter().find(|m| m.name == method) else {
            self.checker.diagnostics.push(Diagnostic::error(
                "E304",
                format!("Capability '{}' has no method named '{}'", cap_def.name, method),
                target_span,
            ));
            return Some(CheckedExpr {
                kind: CheckedExprKind::CapabilityCall {
                    capability: cap_def.name,
                    module_id: cap_mod_id,
                    method: method.to_string(),
                    args: Vec::new(),
                },
                ty: Type::Unknown,
                span,
            });
        };
        let checked_args = self.check_arg_list(
            &format!("{}.{}", cap_def.name, spec.name),
            &spec.params,
            args,
            span,
        );
        Some(CheckedExpr {
            kind: CheckedExprKind::CapabilityCall {
                capability: cap_def.name,
                module_id: cap_mod_id,
                method: spec.name.clone(),
                args: checked_args,
            },
            ty: spec.return_type.clone(),
            span,
        })
    }

    fn check_call_expr(
        &mut self,
        callee: &Expr,
        args: &[CallArg],
        phrase_slots: Option<&[Vec<String>]>,
        expected: Option<&Type>,
        span: Span,
    ) -> CheckedExpr {
        if let ExprKind::FieldAccess { target, field } = &callee.kind
            && let ExprKind::Ident(cap_name) = &target.kind
            && let Some(cap_res) =
                self.try_check_capability_call(cap_name, field, args, callee.span, span)
        {
            return cap_res;
        }

        if let ExprKind::Ident(name) = &callee.kind {
            // Built-in functions
            if let Some(res) = self.try_check_builtin_call(name, args, expected, span) {
                return res;
            }
            // Local variable holding a function value takes precedence over module functions.
            if let Some(local) = self.lookup_local(name) {
                return self.check_indirect_call(
                    CheckedExpr {
                        kind: CheckedExprKind::LocalVar(name.clone()),
                        ty: local.ty,
                        span: callee.span,
                    },
                    args,
                    span,
                );
            }
            // Module or imported Clarity function
            if let Some(fref) = self.checker.scopes[self.mod_idx].functions.get(name).cloned() {
                if self.in_pure && (!fref.uses.is_empty() || fref.is_async) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E326",
                        format!(
                            "Cannot call effectful or async function '{}' inside a 'pure' function",
                            fref.name
                        ),
                        span,
                    ));
                }
                for cap in &fref.uses {
                    if !self.available_caps.contains(cap) {
                        self.checker.diagnostics.push(
                            Diagnostic::error(
                                "E325",
                                format!(
                                    "Function '{}' requires capability '{}'",
                                    fref.name, cap
                                ),
                                span,
                            )
                            .with_hint(format!(
                                "Add 'uses {{ {} }}' to the enclosing function or wrap the call in 'provide {{ {} }} {{ ... }}'",
                                cap, cap
                            )),
                        );
                    }
                }
                self.verify_phrase_slots(&fref.phrase_slots, phrase_slots, span);
                let (checked_args, concrete_ret) = if fref.type_params.is_empty() {
                    let cargs = self.check_arg_list(&fref.name, &fref.params, args, span);
                    (cargs, fref.ret)
                } else {
                    let mut bindings = HashMap::new();
                    if let Some(exp) = expected {
                        bind_type_params(&fref.ret, exp, &mut bindings);
                    }
                    let cargs = self.check_generic_arg_list(
                        &fref.name,
                        &fref.params,
                        args,
                        &mut bindings,
                        span,
                    );
                    let ret = substitute_type(&fref.ret, &bindings);
                    (cargs, ret)
                };
                let ret_ty = if fref.is_async && !fref.is_generator {
                    Type::Future(Box::new(concrete_ret))
                } else {
                    concrete_ret
                };
                return CheckedExpr {
                    kind: CheckedExprKind::Call {
                        callee: CallTarget::ModuleFunc {
                            module_id: fref.module_id,
                            name: fref.name,
                        },
                        args: checked_args,
                    },
                    ty: ret_ty,
                    span,
                };
            }
            // Direct C ABI shared-library FFI callable (`from c "libc.so.6" { ... }`)
            if let Some(cext) = self.checker.scopes[self.mod_idx]
                .c_externs
                .get(name)
                .cloned()
            {
                if self.in_pure {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E326",
                        format!(
                            "Cannot call C FFI function '{}' inside a 'pure' function",
                            cext.name
                        ),
                        span,
                    ));
                }
                let borrows = vec![false; cext.params.len()];
                let (mut checked_args, mut param_types) = if cext.is_variadic {
                    let fixed = cext.params.len();
                    let fixed_slice = &args[..args.len().min(fixed)];
                    let mut out_args = self.check_arg_list_with_borrows(
                        &cext.name,
                        &cext.params,
                        fixed_slice,
                        &borrows,
                        span,
                    );
                    let mut out_tys: Vec<Type> =
                        cext.params.iter().map(|(_, t)| t.clone()).collect();
                    for extra in &args[args.len().min(fixed)..] {
                        if extra.name.is_some() {
                            self.checker.diagnostics.push(Diagnostic::error(
                                "E314",
                                format!(
                                    "Variadic C FFI arguments to '{}' cannot use named syntax",
                                    cext.name
                                ),
                                extra.span,
                            ));
                        }
                        let ce = self.check_expr(&extra.value, None);
                        if ce.ty != Type::Unknown
                            && !is_valid_c_abi_type(
                                &self.checker.scopes[self.mod_idx],
                                &ce.ty,
                                false,
                                true,
                                0,
                            )
                        {
                            self.checker.diagnostics.push(Diagnostic::error(
                                "E406",
                                format!(
                                    "Variadic C FFI argument of '{}' has unsupported C ABI type '{}'",
                                    cext.name, ce.ty
                                ),
                                ce.span,
                            ));
                        }
                        if matches!(ce.ty, Type::Function { .. }) {
                            let ok = match &ce.kind {
                                CheckedExprKind::FuncRef { .. } => true,
                                CheckedExprKind::Lambda { captures, .. } => captures.is_empty(),
                                _ => false,
                            };
                            if !ok {
                                self.checker.diagnostics.push(Diagnostic::error(
                                    "E406",
                                    format!(
                                        "Variadic C FFI callback argument of '{}' requires a named function or non-capturing lambda",
                                        cext.name
                                    ),
                                    ce.span,
                                ));
                            }
                        }
                        out_tys.push(ce.ty.clone());
                        out_args.push(ce);
                    }
                    (out_args, out_tys)
                } else {
                    let out_args = self.check_arg_list_with_borrows(
                        &cext.name,
                        &cext.params,
                        args,
                        &borrows,
                        span,
                    );
                    let out_tys = cext.params.iter().map(|(_, t)| t.clone()).collect();
                    (out_args, out_tys)
                };
                for (arg, (pname, pty)) in checked_args.iter().zip(cext.params.iter()) {
                    if matches!(pty, Type::Function { .. }) {
                        let ok = match &arg.kind {
                            CheckedExprKind::FuncRef { .. } => true,
                            CheckedExprKind::Lambda { captures, .. } => captures.is_empty(),
                            _ => false,
                        };
                        if !ok {
                            self.checker.diagnostics.push(Diagnostic::error(
                                "E406",
                                format!(
                                    "C FFI callback parameter '{}' of '{}' requires a named function or non-capturing lambda",
                                    pname, cext.name
                                ),
                                arg.span,
                            ));
                        }
                    }
                }
                let mut c_param_types = cext.c_params.clone();
                for extra_ty in param_types.iter().skip(cext.params.len()) {
                    c_param_types.push(c_abi_type_from_type(
                        &self.checker.scopes[self.mod_idx],
                        extra_ty,
                        0,
                    ));
                }
                let _ = (&mut checked_args, &mut param_types);
                return CheckedExpr {
                    kind: CheckedExprKind::Call {
                        callee: CallTarget::CExtern {
                            library: cext.library,
                            symbol: cext.symbol,
                            param_types,
                            return_type: cext.return_type.clone(),
                            c_param_types,
                            c_return_type: cext.c_return_type,
                            variadic_fixed: if cext.is_variadic {
                                Some(cext.params.len())
                            } else {
                                None
                            },
                        },
                        args: checked_args,
                    },
                    ty: cext.return_type,
                    span,
                };
            }
            // External host package callable
            if let Some(ext) = self.checker.scopes[self.mod_idx]
                .external_callables
                .get(name)
                .cloned()
            {
                if self.in_pure {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E326",
                        format!(
                            "Cannot call external host function '{}' inside a 'pure' function",
                            ext.name
                        ),
                        span,
                    ));
                }
                if let Some(decl_slots) = self.checker.scopes[self.mod_idx]
                    .external_phrase_slots
                    .get(name)
                    .cloned()
                {
                    self.verify_phrase_slots(&decl_slots, phrase_slots, span);
                }
                self.verify_external_callable_targets(&ext, span);
                let borrowed_flags: Vec<bool> = self
                    .required_targets
                    .iter()
                    .find_map(|t| ext.bindings.get(t))
                    .or_else(|| ext.bindings.values().next())
                    .map(|b| b.borrowed_params.clone())
                    .unwrap_or_default();
                let checked_args = self.check_arg_list_with_borrows(
                    &ext.name,
                    &ext.params,
                    args,
                    &borrowed_flags,
                    span,
                );
                return CheckedExpr {
                    kind: CheckedExprKind::Call {
                        callee: CallTarget::External {
                            module_id: self.mod_idx,
                            name: ext.name,
                        },
                        args: checked_args,
                    },
                    ty: ext.return_type,
                    span,
                };
            }
            if let Some(inf) = self.checker.scopes[self.mod_idx]
                .inferred_symbols
                .get(name)
                .cloned()
            {
                self.verify_host_target(inf.target, name, span);
                self.reject_named_args(&format!("inferred host call '{}'", name), args);
                let go_sig = if inf.target == Target::Go {
                    let sym = inf.original_name.as_deref().unwrap_or(&inf.local_name);
                    self.checker.go_inspector.lookup_callable(&inf.package, sym)
                } else {
                    None
                };
                let mut cargs = Vec::with_capacity(args.len());
                let mut go_int_casts = Vec::with_capacity(args.len());
                for (idx, a) in args.iter().enumerate() {
                    let pi = go_sig.as_ref().and_then(|s| s.params.get(idx));
                    go_int_casts.push(pi.is_some_and(|p| p.needs_int_cast));
                    let ca = if inf.target == Target::TypeScript
                        && matches!(a.value.kind, ExprKind::Lambda { .. })
                    {
                        self.check_host_inferred_lambda(&a.value, inf.target)
                    } else {
                        self.check_expr(&a.value, None)
                    };
                    cargs.push(ca);
                }
                let (ret_ty, go_returns_error, go_wrap_int64) = if let Some(sig) = go_sig {
                    let returns_error = sig.ret.returns_error;
                    let wrap_int64 = sig.ret.value_types.first().is_some_and(|t| t == "int");
                    let val_ty = match sig.ret.value_types.first() {
                        None => Type::Nothing,
                        Some(gt) => go_type_str_to_clarity_type(gt),
                    };
                    let final_ty = if returns_error {
                        Type::Result(Box::new(val_ty), Box::new(Type::Text))
                    } else {
                        val_ty
                    };
                    (final_ty, returns_error, wrap_int64)
                } else {
                    (
                        Type::Host {
                            target: inf.target,
                            go_type: None,
                        },
                        false,
                        false,
                    )
                };
                let sym_expr = CheckedExpr {
                    kind: CheckedExprKind::HostSymbol {
                        target: inf.target,
                        package: inf.package,
                        local_name: inf.local_name,
                        original_name: inf.original_name,
                        is_namespace: inf.is_namespace,
                    },
                    ty: Type::Host {
                        target: inf.target,
                        go_type: None,
                    },
                    span: callee.span,
                };
                return CheckedExpr {
                    kind: CheckedExprKind::HostCall {
                        callee: Box::new(sym_expr),
                        args: cargs,
                        host_target: inf.target,
                        go_int_casts,
                        go_returns_error,
                        go_wrap_int64,
                    },
                    ty: ret_ty,
                    span,
                };
            }
            self.checker.diagnostics.push(Diagnostic::error(
                "E304",
                format!("Undefined function '{}'", name),
                callee.span,
            ));
            return CheckedExpr {
                kind: CheckedExprKind::Call {
                    callee: CallTarget::Builtin(BuiltinFunc::Print),
                    args: vec![],
                },
                ty: Type::Unknown,
                span,
            };
        }

        let checked_callee = self.check_expr(callee, None);
        self.check_indirect_call(checked_callee, args, span)
    }

    fn check_indirect_call(
        &mut self,
        callee: CheckedExpr,
        args: &[CallArg],
        span: Span,
    ) -> CheckedExpr {
        self.reject_named_args("indirect function value call", args);
        match callee.ty.clone() {
            Type::Function { params, ret } => {
                let named_params: Vec<(String, Type)> = params
                    .into_iter()
                    .enumerate()
                    .map(|(i, t)| (format!("arg{}", i + 1), t))
                    .collect();
                let checked_args = self.check_arg_list("function value", &named_params, args, span);
                CheckedExpr {
                    kind: CheckedExprKind::Call {
                        callee: CallTarget::Indirect(Box::new(callee)),
                        args: checked_args,
                    },
                    ty: *ret,
                    span,
                }
            }
            other => {
                self.checker.diagnostics.push(Diagnostic::error(
                    "E303",
                    format!("Cannot call value of non-function type '{}'", other),
                    callee.span,
                ));
                CheckedExpr {
                    kind: CheckedExprKind::Call {
                        callee: CallTarget::Indirect(Box::new(callee)),
                        args: vec![],
                    },
                    ty: Type::Unknown,
                    span,
                }
            }
        }
    }

    fn reject_named_args(&mut self, what: &str, args: &[CallArg]) {
        for arg in args {
            if let Some((label, lspan)) = &arg.name {
                self.checker.diagnostics.push(
                    Diagnostic::error(
                        "E307",
                        format!(
                            "Named argument '{}:' is not supported on {}",
                            label, what
                        ),
                        *lspan,
                    )
                    .with_hint("Pass positional arguments or an object literal '{ ... }' for inferred host calls"),
                );
            }
        }
    }

    fn check_arg_list(
        &mut self,
        fn_name: &str,
        params: &[(String, Type)],
        args: &[CallArg],
        span: Span,
    ) -> Vec<CheckedExpr> {
        self.check_arg_list_with_borrows(fn_name, params, args, &[], span)
    }

    fn check_generic_arg_list(
        &mut self,
        fn_name: &str,
        params: &[(String, Type)],
        args: &[CallArg],
        bindings: &mut HashMap<String, Type>,
        span: Span,
    ) -> Vec<CheckedExpr> {
        if args.len() != params.len() {
            self.checker.diagnostics.push(Diagnostic::error(
                "E306",
                format!(
                    "'{}' expects {} argument(s), found {}",
                    fn_name,
                    params.len(),
                    args.len()
                ),
                span,
            ));
        }
        let mut out = Vec::with_capacity(args.len());
        for (idx, arg) in args.iter().enumerate() {
            if let Some((pname, raw_pty)) = params.get(idx) {
                let substituted = substitute_type(raw_pty, bindings);
                let exp_hint = if type_contains_param(&substituted) {
                    None
                } else {
                    Some(&substituted)
                };
                let mut ce = self.check_expr(&arg.value, exp_hint);
                bind_type_params(raw_pty, &ce.ty, bindings);
                let concrete_pty = substitute_type(raw_pty, bindings);
                if !types_compatible(&concrete_pty, &ce.ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!(
                            "Argument '{}' of '{}' expects '{}', found '{}'",
                            pname, fn_name, concrete_pty, ce.ty
                        ),
                        arg.value.span,
                    ));
                } else {
                    patch_expr_type(&mut ce, &concrete_pty);
                }
                out.push(ce);
            } else {
                out.push(self.check_expr(&arg.value, None));
            }
        }
        out
    }

    fn check_single_arg(
        &mut self,
        fn_name: &str,
        pname: &str,
        pty: &Type,
        arg: &Expr,
        is_borrowed: bool,
    ) -> CheckedExpr {
        let mut ca = if is_borrowed {
            if let ExprKind::Ident(var_name) = &arg.kind
                && let Some(binding) = self.lookup_local(var_name)
            {
                self.check_affine_use(var_name, &binding, true, arg.span);
                CheckedExpr {
                    kind: CheckedExprKind::LocalVar(var_name.clone()),
                    ty: binding.ty,
                    span: arg.span,
                }
            } else {
                self.check_expr(arg, Some(pty))
            }
        } else {
            self.check_expr(arg, Some(pty))
        };
        if !types_compatible(pty, &ca.ty) {
            self.checker.diagnostics.push(Diagnostic::error(
                "E303",
                format!(
                    "Argument '{}' of '{}' expects '{}', found '{}'",
                    pname, fn_name, pty, ca.ty
                ),
                arg.span,
            ));
        } else {
            patch_expr_type(&mut ca, pty);
        }
        ca
    }

    fn check_arg_list_with_borrows(
        &mut self,
        fn_name: &str,
        params: &[(String, Type)],
        args: &[CallArg],
        borrowed_flags: &[bool],
        span: Span,
    ) -> Vec<CheckedExpr> {
        let has_named = args.iter().any(|a| a.name.is_some());
        if !has_named {
            if args.len() != params.len() {
                self.checker.diagnostics.push(Diagnostic::error(
                    "E314",
                    format!(
                        "Function '{}' expects {} argument(s), found {}",
                        fn_name,
                        params.len(),
                        args.len()
                    ),
                    span,
                ));
            }
            let mut out = Vec::with_capacity(args.len());
            for (idx, arg) in args.iter().enumerate() {
                if let Some((pname, pty)) = params.get(idx) {
                    let is_borrowed = borrowed_flags.get(idx).copied().unwrap_or(false);
                    out.push(self.check_single_arg(fn_name, pname, pty, &arg.value, is_borrowed));
                } else {
                    out.push(self.check_expr(&arg.value, None));
                }
            }
            return out;
        }

        let mut assigned: Vec<Option<&CallArg>> = vec![None; params.len()];
        let mut seen_named = false;
        let mut next_positional = 0usize;

        for arg in args {
            if let Some((label, lspan)) = &arg.name {
                seen_named = true;
                if let Some(pidx) = params.iter().position(|(pname, _)| pname == label) {
                    if assigned[pidx].is_some() {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E307",
                            format!(
                                "Argument '{}' provided more than once in call to '{}'",
                                label, fn_name
                            ),
                            *lspan,
                        ));
                        let _ = self.check_expr(&arg.value, None);
                    } else {
                        assigned[pidx] = Some(arg);
                    }
                } else {
                    let expected_names: Vec<&str> =
                        params.iter().map(|(n, _)| n.as_str()).collect();
                    let expected_desc = if expected_names.is_empty() {
                        "none".to_string()
                    } else {
                        expected_names.join(", ")
                    };
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E307",
                        format!(
                            "Unknown argument name '{}' in call to '{}' (expected: {})",
                            label, fn_name, expected_desc
                        ),
                        *lspan,
                    ));
                    let _ = self.check_expr(&arg.value, None);
                }
            } else if seen_named {
                self.checker.diagnostics.push(Diagnostic::error(
                    "E307",
                    format!(
                        "Positional argument cannot appear after a named argument in call to '{}'",
                        fn_name
                    ),
                    arg.span,
                ));
                let _ = self.check_expr(&arg.value, None);
            } else if next_positional < params.len() {
                assigned[next_positional] = Some(arg);
                next_positional += 1;
            } else {
                self.checker.diagnostics.push(Diagnostic::error(
                    "E307",
                    format!(
                        "Too many arguments in call to '{}' (expects {})",
                        fn_name,
                        params.len()
                    ),
                    arg.span,
                ));
                let _ = self.check_expr(&arg.value, None);
            }
        }

        let mut out = Vec::with_capacity(params.len());
        for (pidx, (pname, pty)) in params.iter().enumerate() {
            if let Some(arg) = assigned[pidx] {
                let is_borrowed = borrowed_flags.get(pidx).copied().unwrap_or(false);
                out.push(self.check_single_arg(fn_name, pname, pty, &arg.value, is_borrowed));
            } else {
                self.checker.diagnostics.push(Diagnostic::error(
                    "E307",
                    format!(
                        "Missing required argument '{}' in call to '{}'",
                        pname, fn_name
                    ),
                    span,
                ));
            }
        }
        out
    }

    fn verify_external_callable_targets(&mut self, ext: &CheckedExternalCallable, span: Span) {
        for &target in &self.required_targets {
            if !ext.bindings.contains_key(&target) {
                self.checker.diagnostics.push(
                    Diagnostic::error(
                        "E401",
                        format!(
                            "External function '{}' is not bound for target '{}'",
                            ext.name,
                            target.as_str()
                        ),
                        span,
                    )
                    .with_hint(format!(
                        "Add a 'use {} ...' binding for '{}' or compile only for bound targets",
                        target.as_str(),
                        ext.name
                    )),
                );
            }
        }
    }

    fn try_check_builtin_call(
        &mut self,
        name: &str,
        args: &[CallArg],
        expected: Option<&Type>,
        span: Span,
    ) -> Option<CheckedExpr> {
        match name {
            "ok" => {
                self.reject_named_args("built-in 'ok'", args);
                if args.len() != 1 {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E314",
                        format!("'ok' expects 1 argument, found {}", args.len()),
                        span,
                    ));
                    return Some(CheckedExpr {
                        kind: CheckedExprKind::Call {
                            callee: CallTarget::Builtin(BuiltinFunc::Ok),
                            args: vec![],
                        },
                        ty: Type::Result(Box::new(Type::Unknown), Box::new(Type::Unknown)),
                        span,
                    });
                }
                let (exp_ok, exp_err) = match expected {
                    Some(Type::Result(ok, err)) => (Some(ok.as_ref()), err.as_ref().clone()),
                    _ => (None, Type::Unknown),
                };
                let mut v = self.check_expr(&args[0].value, exp_ok);
                let ok_ty = if let Some(eo) = exp_ok {
                    if let Some(u) = unify_types(eo, &v.ty) {
                        patch_expr_type(&mut v, &u);
                        u
                    } else {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!("'ok' expects '{}', found '{}'", eo, v.ty),
                            args[0].span,
                        ));
                        v.ty.clone()
                    }
                } else {
                    v.ty.clone()
                };
                Some(CheckedExpr {
                    kind: CheckedExprKind::Call {
                        callee: CallTarget::Builtin(BuiltinFunc::Ok),
                        args: vec![v],
                    },
                    ty: Type::Result(Box::new(ok_ty), Box::new(exp_err)),
                    span,
                })
            }
            "error" => {
                self.reject_named_args("built-in 'error'", args);
                if args.len() != 1 {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E314",
                        format!("'error' expects 1 argument, found {}", args.len()),
                        span,
                    ));
                    return Some(CheckedExpr {
                        kind: CheckedExprKind::Call {
                            callee: CallTarget::Builtin(BuiltinFunc::Error),
                            args: vec![],
                        },
                        ty: Type::Result(Box::new(Type::Unknown), Box::new(Type::Unknown)),
                        span,
                    });
                }
                let (exp_ok, exp_err) = match expected {
                    Some(Type::Result(ok, err)) => (ok.as_ref().clone(), Some(err.as_ref())),
                    _ => (Type::Unknown, None),
                };
                let mut e = self.check_expr(&args[0].value, exp_err);
                let err_ty = if let Some(ee) = exp_err {
                    if let Some(u) = unify_types(ee, &e.ty) {
                        patch_expr_type(&mut e, &u);
                        u
                    } else {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!("'error' expects '{}', found '{}'", ee, e.ty),
                            args[0].span,
                        ));
                        e.ty.clone()
                    }
                } else {
                    e.ty.clone()
                };
                Some(CheckedExpr {
                    kind: CheckedExprKind::Call {
                        callee: CallTarget::Builtin(BuiltinFunc::Error),
                        args: vec![e],
                    },
                    ty: Type::Result(Box::new(exp_ok), Box::new(err_ty)),
                    span,
                })
            }
            "some" => {
                self.reject_named_args("built-in 'some'", args);
                if args.len() != 1 {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E314",
                        format!("'some' expects 1 argument, found {}", args.len()),
                        span,
                    ));
                    return Some(CheckedExpr {
                        kind: CheckedExprKind::Call {
                            callee: CallTarget::Builtin(BuiltinFunc::Some),
                            args: vec![],
                        },
                        ty: Type::Optional(Box::new(Type::Unknown)),
                        span,
                    });
                }
                let exp_inner = match expected {
                    Some(Type::Optional(t)) => Some(t.as_ref()),
                    _ => None,
                };
                let mut v = self.check_expr(&args[0].value, exp_inner);
                let inner_ty = if let Some(ei) = exp_inner {
                    if let Some(u) = unify_types(ei, &v.ty) {
                        patch_expr_type(&mut v, &u);
                        u
                    } else {
                        v.ty.clone()
                    }
                } else {
                    v.ty.clone()
                };
                Some(CheckedExpr {
                    kind: CheckedExprKind::Call {
                        callee: CallTarget::Builtin(BuiltinFunc::Some),
                        args: vec![v],
                    },
                    ty: Type::Optional(Box::new(inner_ty)),
                    span,
                })
            }
            "print" => {
                if self.in_pure {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E326",
                        "Cannot call impure built-in 'print' inside a 'pure' function",
                        span,
                    ));
                }
                self.reject_named_args("built-in 'print'", args);
                if args.len() != 1 {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E314",
                        format!("'print' expects 1 argument, found {}", args.len()),
                        span,
                    ));
                    return Some(CheckedExpr {
                        kind: CheckedExprKind::Call {
                            callee: CallTarget::Builtin(BuiltinFunc::Print),
                            args: vec![],
                        },
                        ty: Type::Nothing,
                        span,
                    });
                }
                let a = self.check_expr(&args[0].value, None);
                if !a.ty.is_printable_scalar() && a.ty != Type::Unknown {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!(
                            "'print' expects Text, Integer, Float, or Boolean, found '{}'",
                            a.ty
                        ),
                        args[0].span,
                    ));
                }
                Some(CheckedExpr {
                    kind: CheckedExprKind::Call {
                        callee: CallTarget::Builtin(BuiltinFunc::Print),
                        args: vec![a],
                    },
                    ty: Type::Nothing,
                    span,
                })
            }
            "readFile" | "read_file" => {
                if self.in_pure {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E326",
                        "Cannot call impure built-in 'readFile' inside a 'pure' function",
                        span,
                    ));
                }
                self.reject_named_args("built-in 'readFile'", args);
                if args.len() != 1 {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E314",
                        format!("'readFile' expects 1 argument, found {}", args.len()),
                        span,
                    ));
                    return Some(CheckedExpr {
                        kind: CheckedExprKind::Call {
                            callee: CallTarget::Builtin(BuiltinFunc::ReadFile),
                            args: vec![],
                        },
                        ty: Type::Text,
                        span,
                    });
                }
                let p = self.check_expr(&args[0].value, Some(&Type::Text));
                if !types_compatible(&Type::Text, &p.ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("'readFile' expects Text path, found '{}'", p.ty),
                        args[0].span,
                    ));
                }
                Some(CheckedExpr {
                    kind: CheckedExprKind::Call {
                        callee: CallTarget::Builtin(BuiltinFunc::ReadFile),
                        args: vec![p],
                    },
                    ty: Type::Text,
                    span,
                })
            }
            "writeFile" | "write_file" => {
                if self.in_pure {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E326",
                        "Cannot call impure built-in 'writeFile' inside a 'pure' function",
                        span,
                    ));
                }
                self.reject_named_args("built-in 'writeFile'", args);
                if args.len() != 2 {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E314",
                        format!("'writeFile' expects 2 arguments, found {}", args.len()),
                        span,
                    ));
                    return Some(CheckedExpr {
                        kind: CheckedExprKind::Call {
                            callee: CallTarget::Builtin(BuiltinFunc::WriteFile),
                            args: vec![],
                        },
                        ty: Type::Nothing,
                        span,
                    });
                }
                let p = self.check_expr(&args[0].value, Some(&Type::Text));
                let c = self.check_expr(&args[1].value, Some(&Type::Text));
                if !types_compatible(&Type::Text, &p.ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("'writeFile' expects Text path, found '{}'", p.ty),
                        args[0].span,
                    ));
                }
                if !types_compatible(&Type::Text, &c.ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("'writeFile' expects Text content, found '{}'", c.ty),
                        args[1].span,
                    ));
                }
                Some(CheckedExpr {
                    kind: CheckedExprKind::Call {
                        callee: CallTarget::Builtin(BuiltinFunc::WriteFile),
                        args: vec![p, c],
                    },
                    ty: Type::Nothing,
                    span,
                })
            }
            "clockMs" | "clock_ms" => {
                if self.in_pure {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E326",
                        "Cannot call impure built-in 'clockMs' inside a 'pure' function",
                        span,
                    ));
                }
                self.reject_named_args("built-in 'clockMs'", args);
                if !args.is_empty() {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E314",
                        format!("'clockMs' expects 0 arguments, found {}", args.len()),
                        span,
                    ));
                }
                Some(CheckedExpr {
                    kind: CheckedExprKind::Call {
                        callee: CallTarget::Builtin(BuiltinFunc::ClockMs),
                        args: vec![],
                    },
                    ty: Type::Whole,
                    span,
                })
            }
            "serveHttpOnce" | "serve_http_once" => {
                if self.in_pure {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E326",
                        "Cannot call impure built-in 'serveHttpOnce' inside a 'pure' function",
                        span,
                    ));
                }
                self.reject_named_args("built-in 'serveHttpOnce'", args);
                if args.len() != 2 {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E314",
                        format!("'serveHttpOnce' expects 2 arguments, found {}", args.len()),
                        span,
                    ));
                    return Some(CheckedExpr {
                        kind: CheckedExprKind::Call {
                            callee: CallTarget::Builtin(BuiltinFunc::ServeHttpOnce),
                            args: vec![],
                        },
                        ty: Type::Whole,
                        span,
                    });
                }
                let port = self.check_expr(&args[0].value, Some(&Type::Whole));
                let body = self.check_expr(&args[1].value, Some(&Type::Text));
                if !types_compatible(&Type::Whole, &port.ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("'serveHttpOnce' expects Whole port, found '{}'", port.ty),
                        args[0].span,
                    ));
                }
                if !types_compatible(&Type::Text, &body.ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("'serveHttpOnce' expects Text body, found '{}'", body.ty),
                        args[1].span,
                    ));
                }
                Some(CheckedExpr {
                    kind: CheckedExprKind::Call {
                        callee: CallTarget::Builtin(BuiltinFunc::ServeHttpOnce),
                        args: vec![port, body],
                    },
                    ty: Type::Whole,
                    span,
                })
            }
            "c_read_i64" | "c_read_f64" | "c_read_u8" | "c_read_cstr" => {
                if self.in_pure {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E326",
                        format!("Cannot call C memory intrinsic '{}' inside a 'pure' function", name),
                        span,
                    ));
                }
                self.reject_named_args(&format!("built-in '{name}'"), args);
                let (bf, ret_ty) = match name {
                    "c_read_i64" => (BuiltinFunc::CReadI64, Type::Whole),
                    "c_read_f64" => (BuiltinFunc::CReadF64, Type::Decimal),
                    "c_read_u8" => (BuiltinFunc::CReadU8, Type::Whole),
                    _ => (BuiltinFunc::CReadCStr, Type::Text),
                };
                if args.len() != 1 {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E314",
                        format!("'{name}' expects 1 argument (ptr: Integer), found {}", args.len()),
                        span,
                    ));
                    return Some(CheckedExpr {
                        kind: CheckedExprKind::Call {
                            callee: CallTarget::Builtin(bf),
                            args: vec![],
                        },
                        ty: ret_ty,
                        span,
                    });
                }
                let ptr = self.check_expr(&args[0].value, Some(&Type::Whole));
                if !types_compatible(&Type::Whole, &ptr.ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("'{name}' expects Integer pointer, found '{}'", ptr.ty),
                        args[0].span,
                    ));
                }
                Some(CheckedExpr {
                    kind: CheckedExprKind::Call {
                        callee: CallTarget::Builtin(bf),
                        args: vec![ptr],
                    },
                    ty: ret_ty,
                    span,
                })
            }
            "c_write_i64" | "c_write_f64" | "c_write_u8" => {
                if self.in_pure {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E326",
                        format!("Cannot call C memory intrinsic '{}' inside a 'pure' function", name),
                        span,
                    ));
                }
                self.reject_named_args(&format!("built-in '{name}'"), args);
                let (bf, val_ty) = match name {
                    "c_write_i64" => (BuiltinFunc::CWriteI64, Type::Whole),
                    "c_write_f64" => (BuiltinFunc::CWriteF64, Type::Decimal),
                    _ => (BuiltinFunc::CWriteU8, Type::Whole),
                };
                if args.len() != 2 {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E314",
                        format!("'{name}' expects 2 arguments (ptr, value), found {}", args.len()),
                        span,
                    ));
                    return Some(CheckedExpr {
                        kind: CheckedExprKind::Call {
                            callee: CallTarget::Builtin(bf),
                            args: vec![],
                        },
                        ty: Type::Nothing,
                        span,
                    });
                }
                let ptr = self.check_expr(&args[0].value, Some(&Type::Whole));
                let val = self.check_expr(&args[1].value, Some(&val_ty));
                if !types_compatible(&Type::Whole, &ptr.ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("'{name}' expects Integer pointer, found '{}'", ptr.ty),
                        args[0].span,
                    ));
                }
                if !types_compatible(&val_ty, &val.ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("'{name}' expects '{}' value, found '{}'", val_ty, val.ty),
                        args[1].span,
                    ));
                }
                Some(CheckedExpr {
                    kind: CheckedExprKind::Call {
                        callee: CallTarget::Builtin(bf),
                        args: vec![ptr, val],
                    },
                    ty: Type::Nothing,
                    span,
                })
            }
            "to_text" | "toText" => {
                self.reject_named_args("built-in 'text of'", args);
                if args.len() != 1 {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E314",
                        format!("'text of' expects 1 argument, found {}", args.len()),
                        span,
                    ));
                    return Some(CheckedExpr {
                        kind: CheckedExprKind::Call {
                            callee: CallTarget::Builtin(BuiltinFunc::ToText),
                            args: vec![],
                        },
                        ty: Type::Text,
                        span,
                    });
                }
                let a = self.check_expr(&args[0].value, None);
                if !a.ty.is_printable_scalar() && a.ty != Type::Unknown {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!(
                            "'text of' expects Text, Integer, Float, or Boolean, found '{}'",
                            a.ty
                        ),
                        args[0].span,
                    ));
                }
                Some(CheckedExpr {
                    kind: CheckedExprKind::Call {
                        callee: CallTarget::Builtin(BuiltinFunc::ToText),
                        args: vec![a],
                    },
                    ty: Type::Text,
                    span,
                })
            }
            "jsonEscape" | "json_escape" => {
                let checked = self.check_arg_list(
                    "jsonEscape",
                    &[("text".into(), Type::Text)],
                    args,
                    span,
                );
                Some(CheckedExpr {
                    kind: CheckedExprKind::Call {
                        callee: CallTarget::Builtin(BuiltinFunc::JsonEscape),
                        args: checked,
                    },
                    ty: Type::Text,
                    span,
                })
            }
            "sqlEscape" | "sql_escape" => {
                let checked = self.check_arg_list(
                    "sqlEscape",
                    &[("text".into(), Type::Text)],
                    args,
                    span,
                );
                Some(CheckedExpr {
                    kind: CheckedExprKind::Call {
                        callee: CallTarget::Builtin(BuiltinFunc::SqlEscape),
                        args: checked,
                    },
                    ty: Type::Text,
                    span,
                })
            }
            "parse_int" | "parseInteger" | "parseInt" => {
                let checked = self.check_arg_list(
                    "parse whole from",
                    &[("text".into(), Type::Text)],
                    args,
                    span,
                );
                Some(CheckedExpr {
                    kind: CheckedExprKind::Call {
                        callee: CallTarget::Builtin(BuiltinFunc::ParseWhole),
                        args: checked,
                    },
                    ty: Type::Result(Box::new(Type::Whole), Box::new(Type::Text)),
                    span,
                })
            }
            "parse_float" | "parseFloat" => {
                let checked = self.check_arg_list(
                    "parse decimal from",
                    &[("text".into(), Type::Text)],
                    args,
                    span,
                );
                Some(CheckedExpr {
                    kind: CheckedExprKind::Call {
                        callee: CallTarget::Builtin(BuiltinFunc::ParseDecimal),
                        args: checked,
                    },
                    ty: Type::Result(Box::new(Type::Decimal), Box::new(Type::Text)),
                    span,
                })
            }
            "safe_divide" | "divide" => {
                let checked = self.check_arg_list(
                    "divide (...) by (...)",
                    &[
                        ("numerator".into(), Type::Whole),
                        ("denominator".into(), Type::Whole),
                    ],
                    args,
                    span,
                );
                Some(CheckedExpr {
                    kind: CheckedExprKind::Call {
                        callee: CallTarget::Builtin(BuiltinFunc::SafeDivide),
                        args: checked,
                    },
                    ty: Type::Result(Box::new(Type::Whole), Box::new(Type::Text)),
                    span,
                })
            }
            "contains" => {
                self.reject_named_args("built-in 'contains'", args);
                if args.len() != 2 {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E314",
                        format!("'contains' expects 2 arguments, found {}", args.len()),
                        span,
                    ));
                    return Some(CheckedExpr {
                        kind: CheckedExprKind::Call {
                            callee: CallTarget::Builtin(BuiltinFunc::Contains),
                            args: vec![],
                        },
                        ty: Type::Flag,
                        span,
                    });
                }
                let col = self.check_expr(&args[0].value, None);
                let expected_item = match &col.ty {
                    Type::Text => Type::Text,
                    Type::List(t) => t.as_ref().clone(),
                    Type::Map(k, _) => k.as_ref().clone(),
                    other => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "'contains' expects Text, List, or Map as first argument, found '{}'",
                                other
                            ),
                            args[0].span,
                        ));
                        Type::Unknown
                    }
                };
                let mut needle = self.check_expr(&args[1].value, Some(&expected_item));
                if !types_compatible(&expected_item, &needle.ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!(
                            "'contains' second argument expects '{}', found '{}'",
                            expected_item, needle.ty
                        ),
                        args[1].span,
                    ));
                } else {
                    patch_expr_type(&mut needle, &expected_item);
                }
                Some(CheckedExpr {
                    kind: CheckedExprKind::Call {
                        callee: CallTarget::Builtin(BuiltinFunc::Contains),
                        args: vec![col, needle],
                    },
                    ty: Type::Flag,
                    span,
                })
            }
            "keys_of" | "keysOf" => {
                self.reject_named_args("built-in 'keys of'", args);
                if args.len() != 1 {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E314",
                        format!("'keys of' expects 1 argument, found {}", args.len()),
                        span,
                    ));
                    return Some(CheckedExpr {
                        kind: CheckedExprKind::Call {
                            callee: CallTarget::Builtin(BuiltinFunc::KeysOf),
                            args: vec![],
                        },
                        ty: Type::List(Box::new(Type::Unknown)),
                        span,
                    });
                }
                let m = self.check_expr(&args[0].value, None);
                let key_ty = match &m.ty {
                    Type::Map(k, _) => k.as_ref().clone(),
                    other => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!("'keys of' expects a Map, found '{}'", other),
                            args[0].span,
                        ));
                        Type::Unknown
                    }
                };
                Some(CheckedExpr {
                    kind: CheckedExprKind::Call {
                        callee: CallTarget::Builtin(BuiltinFunc::KeysOf),
                        args: vec![m],
                    },
                    ty: Type::List(Box::new(key_ty)),
                    span,
                })
            }
            "all_ok" | "allOk" => {
                self.reject_named_args("built-in 'all ok from'", args);
                if args.len() != 1 {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E314",
                        format!("'all ok from' expects 1 argument, found {}", args.len()),
                        span,
                    ));
                    return Some(CheckedExpr {
                        kind: CheckedExprKind::Call {
                            callee: CallTarget::Builtin(BuiltinFunc::Combine),
                            args: vec![],
                        },
                        ty: Type::Result(
                            Box::new(Type::List(Box::new(Type::Unknown))),
                            Box::new(Type::Unknown),
                        ),
                        span,
                    });
                }
                let exp_list = match expected {
                    Some(Type::Result(ok_ty, err_ty)) => match ok_ty.as_ref() {
                        Type::List(t) => Some(Type::List(Box::new(Type::Result(
                            t.clone(),
                            err_ty.clone(),
                        )))),
                        _ => None,
                    },
                    _ => None,
                };
                let list_expr = self.check_expr(&args[0].value, exp_list.as_ref());
                let (ok_ty, err_ty) = match &list_expr.ty {
                    Type::List(inner) => match inner.as_ref() {
                        Type::Result(t, e) => (t.as_ref().clone(), e.as_ref().clone()),
                        other => {
                            self.checker.diagnostics.push(Diagnostic::error(
                                "E303",
                                format!(
                                    "'all ok from' expects List of (T or fails with E), found List of {}",
                                    other
                                ),
                                args[0].span,
                            ));
                            (Type::Unknown, Type::Unknown)
                        }
                    },
                    other => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!("'all ok from' expects List of (T or fails with E), found '{}'", other),
                            args[0].span,
                        ));
                        (Type::Unknown, Type::Unknown)
                    }
                };
                Some(CheckedExpr {
                    kind: CheckedExprKind::Call {
                        callee: CallTarget::Builtin(BuiltinFunc::Combine),
                        args: vec![list_expr],
                    },
                    ty: Type::Result(Box::new(Type::List(Box::new(ok_ty))), Box::new(err_ty)),
                    span,
                })
            }
            _ => None,
        }
    }

    fn check_binary(&mut self, op: BinaryOp, left: &Expr, right: &Expr, span: Span) -> CheckedExpr {
        let mut l = self.check_expr(left, None);
        let r_hint = match op {
            BinaryOp::And | BinaryOp::Or => Some(&Type::Flag),
            BinaryOp::JoinText => Some(&Type::Text),
            _ if l.ty != Type::Unknown => Some(&l.ty),
            _ => None,
        };
        let mut r = self.check_expr(right, r_hint);
        if l.ty == Type::Unknown && r.ty != Type::Unknown {
            patch_expr_type(&mut l, &r.ty);
        }

        let mut final_op = op;
        let res_ty = match op {
            BinaryOp::Add if l.ty == Type::Text => {
                final_op = BinaryOp::JoinText;
                if r.ty != Type::Text && r.ty != Type::Unknown {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("Text concatenation '+' expects Text on right, found '{}'", r.ty),
                        right.span,
                    ));
                }
                Type::Text
            }
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Mod => {
                if !matches!(l.ty, Type::Whole | Type::Decimal | Type::Unknown) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("Arithmetic requires Int or Float, found '{}'", l.ty),
                        left.span,
                    ));
                }
                if !types_compatible(&l.ty, &r.ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("Arithmetic operands must have the same type: '{}' vs '{}'", l.ty, r.ty),
                        span,
                    ));
                }
                if matches!(op, BinaryOp::Mod) && l.ty == Type::Decimal {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        "Modulo '%' is only supported on Int values",
                        span,
                    ));
                }
                l.ty.clone()
            }
            BinaryOp::JoinText => {
                if l.ty != Type::Text && l.ty != Type::Unknown {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("'joined with' expects Text on left, found '{}'", l.ty),
                        left.span,
                    ));
                }
                if r.ty != Type::Text && r.ty != Type::Unknown {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("'joined with' expects Text on right, found '{}'", r.ty),
                        right.span,
                    ));
                }
                Type::Text
            }
            BinaryOp::Eq | BinaryOp::Neq => {
                if !types_compatible(&l.ty, &r.ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("Cannot compare '{}' and '{}'", l.ty, r.ty),
                        span,
                    ));
                } else if let Some(u) = unify_types(&l.ty, &r.ty) {
                    patch_expr_type(&mut l, &u);
                    patch_expr_type(&mut r, &u);
                }
                Type::Flag
            }
            BinaryOp::Lt | BinaryOp::Gt | BinaryOp::Lte | BinaryOp::Gte => {
                if !matches!(l.ty, Type::Whole | Type::Decimal | Type::Text | Type::Unknown) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("Ordering comparison not supported for type '{}'", l.ty),
                        left.span,
                    ));
                }
                if !types_compatible(&l.ty, &r.ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("Cannot compare '{}' and '{}'", l.ty, r.ty),
                        span,
                    ));
                }
                Type::Flag
            }
            BinaryOp::And | BinaryOp::Or => {
                if l.ty != Type::Flag && l.ty != Type::Unknown {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("Logical operator requires 'Boolean', found '{}'", l.ty),
                        left.span,
                    ));
                }
                if r.ty != Type::Flag && r.ty != Type::Unknown {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("Logical operator requires 'Boolean', found '{}'", r.ty),
                        right.span,
                    ));
                }
                Type::Flag
            }
        };

        CheckedExpr {
            kind: CheckedExprKind::Binary {
                op: final_op,
                left: Box::new(l),
                right: Box::new(r),
            },
            ty: res_ty,
            span,
        }
    }
}

fn resolve_type_expr(
    scope: &ModuleScope,
    diagnostics: &mut Vec<Diagnostic>,
    ty: &TypeExpr,
) -> Type {
    resolve_type_expr_with_params(scope, &[], diagnostics, ty)
}

fn resolve_type_expr_with_params(
    scope: &ModuleScope,
    type_params: &[String],
    diagnostics: &mut Vec<Diagnostic>,
    ty: &TypeExpr,
) -> Type {
    match &ty.kind {
        TypeExprKind::Named(name) => {
            if type_params.iter().any(|tp| tp == name) {
                return Type::TypeParam(name.clone());
            }
            match name.as_str() {
                "Text" => Type::Text,
                "Int" | "Integer" | "Whole" | "Int32" | "CInt" => Type::Whole,
                "Float" | "Decimal" => Type::Decimal,
                "Bool" | "Boolean" => Type::Flag,
                "Void" | "Nothing" => Type::Nothing,
                "ClassRef" => Type::ClassRef,
                "Flag" => {
                    diagnostics.push(
                        Diagnostic::error("E301", "Unknown type 'Flag'", ty.span)
                            .with_hint("Use 'Boolean' (or 'Bool') for true/false values"),
                    );
                    Type::Flag
                }
                other => match scope.types.get(other) {
                    Some(ResolvedTypeRef::Alias { target, .. }) => target.clone(),
                    Some(ResolvedTypeRef::Record { module_id, name }) => Type::Record {
                        module_id: *module_id,
                        name: name.clone(),
                        type_args: vec![],
                    },
                    Some(ResolvedTypeRef::Choice { module_id, name }) => Type::Choice {
                        module_id: *module_id,
                        name: name.clone(),
                        type_args: vec![],
                    },
                    Some(ResolvedTypeRef::Class { module_id, name }) => Type::Class {
                        module_id: *module_id,
                        name: name.clone(),
                        type_args: vec![],
                    },
                    Some(ResolvedTypeRef::External { module_id, name }) => Type::External {
                        module_id: *module_id,
                        name: name.clone(),
                        type_args: vec![],
                    },
                    None => {
                        diagnostics.push(Diagnostic::error(
                            "E301",
                            format!("Unknown type '{}'", other),
                            ty.span,
                        ));
                        Type::Unknown
                    }
                },
            }
        }
        TypeExprKind::Generic { name, args } => {
            let resolved_args: Vec<Type> = args
                .iter()
                .map(|a| resolve_type_expr_with_params(scope, type_params, diagnostics, a))
                .collect();
            match scope.types.get(name) {
                Some(ResolvedTypeRef::Alias {
                    type_params: alias_params,
                    target,
                }) => {
                    let subst = build_type_bindings(alias_params, &resolved_args);
                    substitute_type(target, &subst)
                }
                Some(ResolvedTypeRef::Record { module_id, name }) => Type::Record {
                    module_id: *module_id,
                    name: name.clone(),
                    type_args: resolved_args,
                },
                Some(ResolvedTypeRef::Choice { module_id, name }) => Type::Choice {
                    module_id: *module_id,
                    name: name.clone(),
                    type_args: resolved_args,
                },
                Some(ResolvedTypeRef::Class { module_id, name }) => Type::Class {
                    module_id: *module_id,
                    name: name.clone(),
                    type_args: resolved_args,
                },
                Some(ResolvedTypeRef::External { module_id, name }) => Type::External {
                    module_id: *module_id,
                    name: name.clone(),
                    type_args: resolved_args,
                },
                None => {
                    diagnostics.push(Diagnostic::error(
                        "E301",
                        format!("Unknown generic type '{}'", name),
                        ty.span,
                    ));
                    Type::Unknown
                }
            }
        }
        TypeExprKind::TemplateLiteral(parts) => {
            let checked_parts = parts
                .iter()
                .map(|p| match p {
                    TemplateTypePart::Literal(s) => CheckedTemplateTypePart::Literal(s.clone()),
                    TemplateTypePart::Type(te) => CheckedTemplateTypePart::Type(
                        resolve_type_expr_with_params(scope, type_params, diagnostics, te),
                    ),
                })
                .collect();
            Type::TemplateLiteral(checked_parts)
        }
        TypeExprKind::List(inner) => Type::List(Box::new(resolve_type_expr_with_params(
            scope,
            type_params,
            diagnostics,
            inner,
        ))),
        TypeExprKind::Map(k, v) => {
            let rk = resolve_type_expr_with_params(scope, type_params, diagnostics, k);
            if !matches!(rk, Type::Unknown | Type::TypeParam(_)) && !rk.is_valid_map_key() {
                diagnostics.push(Diagnostic::error(
                    "E302",
                    format!(
                        "Type '{}' cannot be used as a Map key (only Text, Integer, and Boolean are supported)",
                        rk
                    ),
                    k.span,
                ));
            }
            let rv = resolve_type_expr_with_params(scope, type_params, diagnostics, v);
            Type::Map(Box::new(rk), Box::new(rv))
        }
        TypeExprKind::Optional(inner) => Type::Optional(Box::new(resolve_type_expr_with_params(
            scope,
            type_params,
            diagnostics,
            inner,
        ))),
        TypeExprKind::Result(ok, err) => Type::Result(
            Box::new(resolve_type_expr_with_params(
                scope,
                type_params,
                diagnostics,
                ok,
            )),
            Box::new(resolve_type_expr_with_params(
                scope,
                type_params,
                diagnostics,
                err,
            )),
        ),
        TypeExprKind::Stream(inner) => Type::Stream(Box::new(resolve_type_expr_with_params(
            scope,
            type_params,
            diagnostics,
            inner,
        ))),
        TypeExprKind::Function { params, ret } => {
            let ps = params
                .iter()
                .map(|p| resolve_type_expr_with_params(scope, type_params, diagnostics, p))
                .collect();
            let r = resolve_type_expr_with_params(scope, type_params, diagnostics, ret);
            Type::Function {
                params: ps,
                ret: Box::new(r),
            }
        }
    }
}

fn build_type_bindings(params: &[String], args: &[Type]) -> HashMap<String, Type> {
    let mut map = HashMap::new();
    for (p, a) in params.iter().zip(args.iter()) {
        map.insert(p.clone(), a.clone());
    }
    map
}

fn type_contains_param(ty: &Type) -> bool {
    match ty {
        Type::TypeParam(_) => true,
        Type::List(t) | Type::Optional(t) | Type::Future(t) | Type::Stream(t) => {
            type_contains_param(t)
        }
        Type::Map(k, v) | Type::Result(k, v) => type_contains_param(k) || type_contains_param(v),
        Type::Record { type_args, .. }
        | Type::Choice { type_args, .. }
        | Type::Class { type_args, .. }
        | Type::External { type_args, .. } => type_args.iter().any(type_contains_param),
        Type::TemplateLiteral(parts) => parts.iter().any(|p| match p {
            CheckedTemplateTypePart::Literal(_) => false,
            CheckedTemplateTypePart::Type(t) => type_contains_param(t),
        }),
        Type::Function { params, ret } => {
            params.iter().any(type_contains_param) || type_contains_param(ret)
        }
        _ => false,
    }
}

fn substitute_type(ty: &Type, bindings: &HashMap<String, Type>) -> Type {
    if bindings.is_empty() {
        return ty.clone();
    }
    match ty {
        Type::TypeParam(name) => bindings.get(name).cloned().unwrap_or_else(|| ty.clone()),
        Type::List(t) => Type::List(Box::new(substitute_type(t, bindings))),
        Type::Optional(t) => Type::Optional(Box::new(substitute_type(t, bindings))),
        Type::Future(t) => Type::Future(Box::new(substitute_type(t, bindings))),
        Type::Stream(t) => Type::Stream(Box::new(substitute_type(t, bindings))),
        Type::Map(k, v) => Type::Map(
            Box::new(substitute_type(k, bindings)),
            Box::new(substitute_type(v, bindings)),
        ),
        Type::Result(o, e) => Type::Result(
            Box::new(substitute_type(o, bindings)),
            Box::new(substitute_type(e, bindings)),
        ),
        Type::Record { module_id, name, type_args } => Type::Record {
            module_id: *module_id,
            name: name.clone(),
            type_args: type_args.iter().map(|t| substitute_type(t, bindings)).collect(),
        },
        Type::Choice { module_id, name, type_args } => Type::Choice {
            module_id: *module_id,
            name: name.clone(),
            type_args: type_args.iter().map(|t| substitute_type(t, bindings)).collect(),
        },
        Type::Class { module_id, name, type_args } => Type::Class {
            module_id: *module_id,
            name: name.clone(),
            type_args: type_args.iter().map(|t| substitute_type(t, bindings)).collect(),
        },
        Type::External { module_id, name, type_args } => Type::External {
            module_id: *module_id,
            name: name.clone(),
            type_args: type_args.iter().map(|t| substitute_type(t, bindings)).collect(),
        },
        Type::TemplateLiteral(parts) => Type::TemplateLiteral(
            parts
                .iter()
                .map(|p| match p {
                    CheckedTemplateTypePart::Literal(s) => CheckedTemplateTypePart::Literal(s.clone()),
                    CheckedTemplateTypePart::Type(t) => {
                        CheckedTemplateTypePart::Type(substitute_type(t, bindings))
                    }
                })
                .collect(),
        ),
        Type::Function { params, ret } => Type::Function {
            params: params.iter().map(|p| substitute_type(p, bindings)).collect(),
            ret: Box::new(substitute_type(ret, bindings)),
        },
        _ => ty.clone(),
    }
}

fn bind_type_params(pattern: &Type, actual: &Type, bindings: &mut HashMap<String, Type>) {
    match (pattern, actual) {
        (Type::TypeParam(name), concrete) if !matches!(concrete, Type::Unknown) => {
            bindings.entry(name.clone()).or_insert_with(|| concrete.clone());
        }
        (Type::List(p), Type::List(a))
        | (Type::Optional(p), Type::Optional(a))
        | (Type::Future(p), Type::Future(a))
        | (Type::Stream(p), Type::Stream(a)) => bind_type_params(p, a, bindings),
        (Type::Map(pk, pv), Type::Map(ak, av)) | (Type::Result(pk, pv), Type::Result(ak, av)) => {
            bind_type_params(pk, ak, bindings);
            bind_type_params(pv, av, bindings);
        }
        (
            Type::Record { module_id: pm, name: pn, type_args: pa },
            Type::Record { module_id: am, name: an, type_args: aa },
        )
        | (
            Type::Choice { module_id: pm, name: pn, type_args: pa },
            Type::Choice { module_id: am, name: an, type_args: aa },
        )
        | (
            Type::Class { module_id: pm, name: pn, type_args: pa },
            Type::Class { module_id: am, name: an, type_args: aa },
        )
        | (
            Type::External { module_id: pm, name: pn, type_args: pa },
            Type::External { module_id: am, name: an, type_args: aa },
        ) if pm == am && pn == an => {
            for (p, a) in pa.iter().zip(aa.iter()) {
                bind_type_params(p, a, bindings);
            }
        }
        (
            Type::Function { params: pp, ret: pr },
            Type::Function { params: ap, ret: ar },
        ) => {
            for (p, a) in pp.iter().zip(ap.iter()) {
                bind_type_params(p, a, bindings);
            }
            bind_type_params(pr, ar, bindings);
        }
        _ => {}
    }
}

fn go_type_str_to_clarity_type(gt: &str) -> Type {
    match gt.trim() {
        "string" => Type::Text,
        "int" | "int64" => Type::Whole,
        "float64" => Type::Decimal,
        "bool" => Type::Flag,
        "" => Type::Nothing,
        other => Type::Host {
            target: Target::Go,
            go_type: Some(other.to_string()),
        },
    }
}

fn types_compatible(expected: &Type, actual: &Type) -> bool {
    unify_types(expected, actual).is_some()
}

fn unify_types(a: &Type, b: &Type) -> Option<Type> {
    match (a, b) {
        (Type::Unknown, other) | (other, Type::Unknown) => Some(other.clone()),
        (Type::Host { target: t1, go_type: g1 }, Type::Host { target: t2, go_type: g2 })
            if t1 == t2 =>
        {
            Some(Type::Host {
                target: *t1,
                go_type: g1.clone().or_else(|| g2.clone()),
            })
        }
        (Type::Host { .. }, concrete) | (concrete, Type::Host { .. }) => Some(concrete.clone()),
        (Type::TemplateLiteral(parts), Type::Text) | (Type::Text, Type::TemplateLiteral(parts)) => {
            Some(Type::TemplateLiteral(parts.clone()))
        }
        (Type::TemplateLiteral(p1), Type::TemplateLiteral(p2)) if p1 == p2 => {
            Some(Type::TemplateLiteral(p1.clone()))
        }
        (
            Type::Record { module_id: m1, name: n1, type_args: a1 },
            Type::Record { module_id: m2, name: n2, type_args: a2 },
        ) if m1 == m2 && n1 == n2 && a1.len() == a2.len() => {
            let mut args = Vec::with_capacity(a1.len());
            for (x, y) in a1.iter().zip(a2.iter()) {
                args.push(unify_types(x, y)?);
            }
            Some(Type::Record {
                module_id: *m1,
                name: n1.clone(),
                type_args: args,
            })
        }
        (
            Type::Choice { module_id: m1, name: n1, type_args: a1 },
            Type::Choice { module_id: m2, name: n2, type_args: a2 },
        ) if m1 == m2 && n1 == n2 && a1.len() == a2.len() => {
            let mut args = Vec::with_capacity(a1.len());
            for (x, y) in a1.iter().zip(a2.iter()) {
                args.push(unify_types(x, y)?);
            }
            Some(Type::Choice {
                module_id: *m1,
                name: n1.clone(),
                type_args: args,
            })
        }
        (
            Type::Class { module_id: m1, name: n1, type_args: a1 },
            Type::Class { module_id: m2, name: n2, type_args: a2 },
        ) if m1 == m2 && n1 == n2 && a1.len() == a2.len() => {
            let mut args = Vec::with_capacity(a1.len());
            for (x, y) in a1.iter().zip(a2.iter()) {
                args.push(unify_types(x, y)?);
            }
            Some(Type::Class {
                module_id: *m1,
                name: n1.clone(),
                type_args: args,
            })
        }
        (
            Type::External { module_id: m1, name: n1, type_args: a1 },
            Type::External { module_id: m2, name: n2, type_args: a2 },
        ) if m1 == m2 && n1 == n2 && a1.len() == a2.len() => {
            let mut args = Vec::with_capacity(a1.len());
            for (x, y) in a1.iter().zip(a2.iter()) {
                args.push(unify_types(x, y)?);
            }
            Some(Type::External {
                module_id: *m1,
                name: n1.clone(),
                type_args: args,
            })
        }
        (Type::List(x), Type::List(y)) => Some(Type::List(Box::new(unify_types(x, y)?))),
        (Type::Future(x), Type::Future(y)) => Some(Type::Future(Box::new(unify_types(x, y)?))),
        (Type::Stream(x), Type::Stream(y)) => Some(Type::Stream(Box::new(unify_types(x, y)?))),
        (Type::Map(k1, v1), Type::Map(k2, v2)) => Some(Type::Map(
            Box::new(unify_types(k1, k2)?),
            Box::new(unify_types(v1, v2)?),
        )),
        (Type::Optional(x), Type::Optional(y)) => {
            Some(Type::Optional(Box::new(unify_types(x, y)?)))
        }
        (Type::Result(o1, e1), Type::Result(o2, e2)) => Some(Type::Result(
            Box::new(unify_types(o1, o2)?),
            Box::new(unify_types(e1, e2)?),
        )),
        (
            Type::Function {
                params: p1,
                ret: r1,
            },
            Type::Function {
                params: p2,
                ret: r2,
            },
        ) if p1.len() == p2.len() => {
            let mut ps = Vec::with_capacity(p1.len());
            for (a, b) in p1.iter().zip(p2.iter()) {
                ps.push(unify_types(a, b)?);
            }
            Some(Type::Function {
                params: ps,
                ret: Box::new(unify_types(r1, r2)?),
            })
        }
        (x, y) if x == y => Some(x.clone()),
        _ => None,
    }
}

fn patch_expr_type(expr: &mut CheckedExpr, target: &Type) {
    if let Some(unified) = unify_types(&expr.ty, target) {
        expr.ty = unified.clone();
        match &mut expr.kind {
            CheckedExprKind::ListLit(items) => {
                if let Type::List(elem_ty) = &unified {
                    for item in items {
                        patch_expr_type(item, elem_ty);
                    }
                }
            }
            CheckedExprKind::MapLit(entries) => {
                if let Type::Map(kt, vt) = &unified {
                    for (k, v) in entries {
                        patch_expr_type(k, kt);
                        patch_expr_type(v, vt);
                    }
                }
            }
            CheckedExprKind::IfExpr {
                then_expr,
                else_expr,
                ..
            } => {
                patch_expr_type(then_expr, &unified);
                patch_expr_type(else_expr, &unified);
            }
            CheckedExprKind::Call {
                callee: CallTarget::Builtin(BuiltinFunc::Ok),
                args,
            } => {
                if let Type::Result(ok_t, _) = &unified
                    && let Some(arg) = args.first_mut()
                {
                    patch_expr_type(arg, ok_t);
                }
            }
            CheckedExprKind::Call {
                callee: CallTarget::Builtin(BuiltinFunc::Error),
                args,
            } => {
                if let Type::Result(_, err_t) = &unified
                    && let Some(arg) = args.first_mut()
                {
                    patch_expr_type(arg, err_t);
                }
            }
            CheckedExprKind::Call {
                callee: CallTarget::Builtin(BuiltinFunc::Some),
                args,
            } => {
                if let Type::Optional(inner) = &unified
                    && let Some(arg) = args.first_mut()
                {
                    patch_expr_type(arg, inner);
                }
            }
            CheckedExprKind::Lambda { ret_ty, body, .. } => {
                if let Type::Function { ret, .. } = &unified {
                    *ret_ty = ret.as_ref().clone();
                    match body {
                        CheckedLambdaBody::Expr(e) => patch_expr_type(e, ret),
                        CheckedLambdaBody::Block(stmts) => patch_block_return_type(stmts, ret),
                    }
                }
            }
            _ => {}
        }
    }
}

fn patch_block_return_type(stmts: &mut [CheckedStmt], ret_ty: &Type) {
    let enc_ok = match ret_ty {
        Type::Result(ok, _) => Some(ok.as_ref()),
        _ => None,
    };
    for stmt in stmts {
        match &mut stmt.kind {
            CheckedStmtKind::Return(Some(expr)) => {
                patch_expr_type(expr, ret_ty);
                if let Some(ok_t) = enc_ok {
                    patch_or_fail_in_expr(expr, ok_t);
                }
            }
            CheckedStmtKind::Let { value, .. }
            | CheckedStmtKind::Set { value, .. }
            | CheckedStmtKind::Append { value, .. }
            | CheckedStmtKind::Discard(value)
            | CheckedStmtKind::Consume(value)
            | CheckedStmtKind::Throw(value)
            | CheckedStmtKind::Expr(value) => {
                if let Some(ok_t) = enc_ok {
                    patch_or_fail_in_expr(value, ok_t);
                }
            }
            CheckedStmtKind::LetMatch { match_stmt, .. } => {
                patch_block_return_type(std::slice::from_mut(match_stmt.as_mut()), ret_ty);
            }
            CheckedStmtKind::LetOrReturn { expr, fallback, .. } => {
                patch_expr_type(fallback, ret_ty);
                if let Some(ok_t) = enc_ok {
                    patch_or_fail_in_expr(expr, ok_t);
                    patch_or_fail_in_expr(fallback, ok_t);
                }
            }
            CheckedStmtKind::TargetBlock(map) => {
                for stmts in map.values_mut() {
                    patch_block_return_type(stmts, ret_ty);
                }
            }
            CheckedStmtKind::Put { value, key, .. } => {
                if let Some(ok_t) = enc_ok {
                    patch_or_fail_in_expr(value, ok_t);
                    patch_or_fail_in_expr(key, ok_t);
                }
            }
            CheckedStmtKind::If {
                then_stmts,
                else_stmts,
                ..
            } => {
                patch_block_return_type(then_stmts, ret_ty);
                if let Some(es) = else_stmts {
                    patch_block_return_type(es, ret_ty);
                }
            }
            CheckedStmtKind::ForEachList { body, .. }
            | CheckedStmtKind::ForEachMap { body, .. }
            | CheckedStmtKind::ForRange { body, .. }
            | CheckedStmtKind::ForEachAwait { body, .. }
            | CheckedStmtKind::While { body, .. } => {
                patch_block_return_type(body, ret_ty);
            }
            CheckedStmtKind::Match { arms, .. } => {
                for arm in arms {
                    patch_block_return_type(&mut arm.body, ret_ty);
                }
            }
            _ => {}
        }
    }
}

fn patch_or_fail_in_expr(expr: &mut CheckedExpr, enc_ok: &Type) {
    match &mut expr.kind {
        CheckedExprKind::OrFail {
            expr: inner,
            enclosing_ok_ty,
            ..
        } => {
            if *enclosing_ok_ty == Type::Unknown {
                *enclosing_ok_ty = enc_ok.clone();
            }
            patch_or_fail_in_expr(inner, enc_ok);
        }
        CheckedExprKind::Binary { left, right, .. } => {
            patch_or_fail_in_expr(left, enc_ok);
            patch_or_fail_in_expr(right, enc_ok);
        }
        CheckedExprKind::Unary { expr: e, .. }
        | CheckedExprKind::StateCheck { expr: e, .. }
        | CheckedExprKind::LengthOf(e)
        | CheckedExprKind::FieldAccess { target: e, .. } => {
            patch_or_fail_in_expr(e, enc_ok);
        }
        CheckedExprKind::Call { args, .. } | CheckedExprKind::CapabilityCall { args, .. } => {
            for a in args {
                patch_or_fail_in_expr(a, enc_ok);
            }
        }
        CheckedExprKind::Combinator { receiver, arg, .. } => {
            patch_or_fail_in_expr(receiver, enc_ok);
            patch_or_fail_in_expr(arg, enc_ok);
        }
        CheckedExprKind::OrDefault { expr: e, fallback, .. } => {
            patch_or_fail_in_expr(e, enc_ok);
            patch_or_fail_in_expr(fallback, enc_ok);
        }
        CheckedExprKind::IfExpr {
            condition,
            then_expr,
            else_expr,
        } => {
            patch_or_fail_in_expr(condition, enc_ok);
            patch_or_fail_in_expr(then_expr, enc_ok);
            patch_or_fail_in_expr(else_expr, enc_ok);
        }
        _ => {}
    }
}

fn block_always_returns(stmts: &[CheckedStmt]) -> bool {
    for stmt in stmts {
        if stmt_always_returns(stmt) {
            return true;
        }
    }
    false
}

fn stmt_always_returns(stmt: &CheckedStmt) -> bool {
    match &stmt.kind {
        CheckedStmtKind::Return(_) | CheckedStmtKind::Throw(_) => true,
        CheckedStmtKind::If {
            then_stmts,
            else_stmts: Some(else_stmts),
            ..
        } => block_always_returns(then_stmts) && block_always_returns(else_stmts),
        CheckedStmtKind::Match { arms, .. } => {
            !arms.is_empty() && arms.iter().all(|a| block_always_returns(&a.body))
        }
        CheckedStmtKind::TargetBlock(map) => {
            !map.is_empty() && map.values().all(|b| block_always_returns(b))
        }
        CheckedStmtKind::LetMatch { match_stmt, .. } => stmt_always_returns(match_stmt),
        CheckedStmtKind::Provide { body, .. } => block_always_returns(body),
        _ => false,
    }
}

fn stmts_always_exit(stmts: &[CheckedStmt]) -> bool {
    stmts.iter().any(stmt_always_exits)
}

fn stmt_always_exits(stmt: &CheckedStmt) -> bool {
    match &stmt.kind {
        CheckedStmtKind::Return(_)
        | CheckedStmtKind::Throw(_)
        | CheckedStmtKind::Stop
        | CheckedStmtKind::Skip => true,
        CheckedStmtKind::If {
            then_stmts,
            else_stmts: Some(else_stmts),
            ..
        } => stmts_always_exit(then_stmts) && stmts_always_exit(else_stmts),
        CheckedStmtKind::Match { arms, .. } => {
            !arms.is_empty() && arms.iter().all(|a| stmts_always_exit(&a.body))
        }
        CheckedStmtKind::TargetBlock(map) => {
            !map.is_empty() && map.values().all(|b| stmts_always_exit(b))
        }
        CheckedStmtKind::LetMatch { match_stmt, .. } => stmt_always_exits(match_stmt),
        _ => false,
    }
}

struct OptNarrowingInfo<'a> {
    var_name: String,
    var_span: Span,
    positive: bool,
    extra_guard: Option<&'a Expr>,
}

fn extract_opt_narrowing<'a>(cond: &'a Expr) -> Option<OptNarrowingInfo<'a>> {
    match &cond.kind {
        ExprKind::StateCheck { expr, check } => {
            if let ExprKind::Ident(name) = &expr.kind {
                match check {
                    StateCheckKind::IsSome => Some(OptNarrowingInfo {
                        var_name: name.clone(),
                        var_span: expr.span,
                        positive: true,
                        extra_guard: None,
                    }),
                    StateCheckKind::IsNone => Some(OptNarrowingInfo {
                        var_name: name.clone(),
                        var_span: expr.span,
                        positive: false,
                        extra_guard: None,
                    }),
                    _ => None,
                }
            } else {
                None
            }
        }
        ExprKind::Unary {
            op: UnaryOp::Not,
            expr,
        } => {
            let mut inner = extract_opt_narrowing(expr)?;
            if inner.extra_guard.is_some() {
                return None;
            }
            inner.positive = !inner.positive;
            Some(inner)
        }
        ExprKind::Binary {
            op: BinaryOp::And,
            left,
            right,
        } => {
            let inner = extract_opt_narrowing(left)?;
            if inner.positive && inner.extra_guard.is_none() {
                Some(OptNarrowingInfo {
                    var_name: inner.var_name,
                    var_span: inner.var_span,
                    positive: true,
                    extra_guard: Some(right),
                })
            } else {
                None
            }
        }
        _ => None,
    }
}

fn patch_let_match_arms(kind: &mut CheckedStmtKind, target_ty: &Type) {
    let patch_body = |stmts: &mut [CheckedStmt]| {
        if let Some(CheckedStmt {
            kind: CheckedStmtKind::Set { value, .. },
            ..
        }) = stmts.last_mut()
        {
            patch_expr_type(value, target_ty);
        }
    };
    if let CheckedStmtKind::Match { arms, .. } = kind {
        for arm in arms {
            patch_body(&mut arm.body);
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum PatCtor {
    Int(i64),
    Decimal(u64),
    Bool(bool),
    Str(String),
    Some,
    None,
    Ok,
    Error,
    Variant(String),
    Record(String),
    ListNil,
    ListCons,
}

fn expand_matrix_col0(matrix: &[Vec<CheckedPattern>]) -> Vec<Vec<CheckedPattern>> {
    let mut out = Vec::with_capacity(matrix.len());
    for row in matrix {
        if row.is_empty() {
            continue;
        }
        expand_row_col0(&row[0], &row[1..], &mut out);
    }
    out
}

fn expand_row_col0(
    head: &CheckedPattern,
    tail: &[CheckedPattern],
    out: &mut Vec<Vec<CheckedPattern>>,
) {
    if let CheckedPattern::Or(alts) = head {
        for alt in alts {
            expand_row_col0(alt, tail, out);
        }
    } else {
        let mut r = Vec::with_capacity(1 + tail.len());
        r.push(head.clone());
        r.extend_from_slice(tail);
        out.push(r);
    }
}

fn default_matrix(matrix: &[Vec<CheckedPattern>]) -> Vec<Vec<CheckedPattern>> {
    let mut out = Vec::new();
    for row in matrix {
        if matches!(row.first(), Some(CheckedPattern::Wildcard | CheckedPattern::Bind { .. }))
            || matches!(
                row.first(),
                Some(CheckedPattern::List { elements, rest: Some(_), .. }) if elements.is_empty()
            )
        {
            out.push(row[1..].to_vec());
        }
    }
    out
}

fn format_ctor_witness(ctor: &PatCtor, sub: &[String]) -> String {
    match ctor {
        PatCtor::Int(v) => v.to_string(),
        PatCtor::Decimal(bits) => format!("{}", f64::from_bits(*bits)),
        PatCtor::Bool(b) => b.to_string(),
        PatCtor::Str(s) => format!("\"{}\"", s),
        PatCtor::None => "none".to_string(),
        PatCtor::Some => format!("some({})", sub.first().map(String::as_str).unwrap_or("_")),
        PatCtor::Ok => format!("ok({})", sub.first().map(String::as_str).unwrap_or("_")),
        PatCtor::Error => format!("error({})", sub.first().map(String::as_str).unwrap_or("_")),
        PatCtor::Variant(v) => {
            let pretty = v.replace('_', " ");
            if sub.is_empty() {
                pretty
            } else {
                format!("{}({})", pretty, sub.join(", "))
            }
        }
        PatCtor::Record(r) => format!("{} {{ ... }}", r.replace('_', " ")),
        PatCtor::ListNil => "[]".to_string(),
        PatCtor::ListCons => {
            let head = sub.first().map(String::as_str).unwrap_or("_");
            let tail = sub.get(1).map(String::as_str).unwrap_or("rest");
            if tail == "[]" {
                format!("[{}]", head)
            } else if tail == "_" || tail == "anything else" {
                format!("[{}, then rest]", head)
            } else if let Some(inner) = tail.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
                format!("[{}, {}]", head, inner)
            } else {
                format!("[{}, then rest]", head)
            }
        }
    }
}

fn format_phrase_slots(slots: &[Vec<String>]) -> String {
    if slots.is_empty() {
        return String::new();
    }
    let mut parts = Vec::new();
    for slot in slots {
        parts.push(format!("{} (...)", slot.join(" ")));
    }
    parts.join(" ")
}

fn collect_checked_expr_free_vars(
    expr: &CheckedExpr,
    bound: &HashSet<String>,
    out: &mut HashSet<String>,
) {
    match &expr.kind {
        CheckedExprKind::LocalVar(n) => {
            if !bound.contains(n) {
                out.insert(n.clone());
            }
        }
        CheckedExprKind::InterpolatedString(parts) => {
            for p in parts {
                if let CheckedStringPart::Expr(e) = p {
                    collect_checked_expr_free_vars(e, bound, out);
                }
            }
        }
        CheckedExprKind::ListLit(items) => {
            for e in items {
                collect_checked_expr_free_vars(e, bound, out);
            }
        }
        CheckedExprKind::MapLit(entries) => {
            for (k, v) in entries {
                collect_checked_expr_free_vars(k, bound, out);
                collect_checked_expr_free_vars(v, bound, out);
            }
        }
        CheckedExprKind::ObjectLit(entries) => {
            for (_, v) in entries {
                collect_checked_expr_free_vars(v, bound, out);
            }
        }
        CheckedExprKind::RecordLit { fields, .. } | CheckedExprKind::ChoiceConstruct { args: fields, .. } => {
            for (_, v) in fields {
                collect_checked_expr_free_vars(v, bound, out);
            }
        }
        CheckedExprKind::RecordUpdate { base, updates, .. } => {
            collect_checked_expr_free_vars(base, bound, out);
            for (_, v) in updates {
                collect_checked_expr_free_vars(v, bound, out);
            }
        }
        CheckedExprKind::Rows {
            list,
            filters,
            take,
            ..
        } => {
            collect_checked_expr_free_vars(list, bound, out);
            if let Some(t) = take {
                collect_checked_expr_free_vars(t, bound, out);
            }
            let mut inner = bound.clone();
            inner.insert(QUERY_ROW.into());
            for f in filters {
                collect_checked_expr_free_vars(f, &inner, out);
            }
        }
        CheckedExprKind::Batch {
            list, item, call, ..
        }
        | CheckedExprKind::FilterList {
            list,
            item_var: item,
            predicate: call,
            ..
        }
        | CheckedExprKind::MapList {
            list,
            item_var: item,
            transform: call,
            ..
        } => {
            collect_checked_expr_free_vars(list, bound, out);
            let mut inner = bound.clone();
            inner.insert(item.clone());
            collect_checked_expr_free_vars(call, &inner, out);
        }
        CheckedExprKind::Clamp { value, low, high }
        | CheckedExprKind::Between {
            value, low, high, ..
        } => {
            for e in [value, low, high] {
                collect_checked_expr_free_vars(e, bound, out);
            }
        }
        CheckedExprKind::Round(target)
        | CheckedExprKind::Distinct(target)
        | CheckedExprKind::LastOf(target)
        | CheckedExprKind::SumOf { list: target, .. }
        | CheckedExprKind::OptionalField { target, .. }
        | CheckedExprKind::Retry { call: target, .. }
        | CheckedExprKind::FieldAccess { target, .. }
        | CheckedExprKind::Unary { expr: target, .. }
        | CheckedExprKind::StateCheck { expr: target, .. }
        | CheckedExprKind::OrFail { expr: target, .. }
        | CheckedExprKind::LengthOf(target)
        | CheckedExprKind::Await(target)
        | CheckedExprKind::TargetCast { expr: target, .. }
        | CheckedExprKind::HostMember {
            target_expr: target,
            ..
        } => {
            collect_checked_expr_free_vars(target, bound, out);
        }
        CheckedExprKind::Percent {
            value: left,
            rate: right,
            ..
        }
        | CheckedExprKind::JoinText {
            list: left,
            sep: right,
        }
        | CheckedExprKind::Binary { left, right, .. }
        | CheckedExprKind::OrDefault {
            expr: left,
            fallback: right,
            ..
        }
        | CheckedExprKind::ItemAt {
            index: left,
            list: right,
        }
        | CheckedExprKind::ValueAt {
            key: left,
            map: right,
        }
        | CheckedExprKind::Combinator {
            receiver: left,
            arg: right,
            ..
        } => {
            collect_checked_expr_free_vars(left, bound, out);
            collect_checked_expr_free_vars(right, bound, out);
        }
        CheckedExprKind::Call { callee, args } => {
            if let CallTarget::Indirect(e) = callee {
                collect_checked_expr_free_vars(e, bound, out);
            }
            for a in args {
                collect_checked_expr_free_vars(a, bound, out);
            }
        }
        CheckedExprKind::CapabilityCall { args, .. } => {
            for a in args {
                collect_checked_expr_free_vars(a, bound, out);
            }
        }
        CheckedExprKind::Resume(arg) => {
            collect_checked_expr_free_vars(arg, bound, out);
        }
        CheckedExprKind::Handle { bindings, body, .. } => {
            for b in bindings {
                for h in &b.handlers {
                    let mut hbound = bound.clone();
                    for (pn, _) in &h.params {
                        hbound.insert(pn.clone());
                    }
                    collect_checked_stmts_free_vars(&h.body, &mut hbound, out);
                }
            }
            let mut bbound = bound.clone();
            collect_checked_stmts_free_vars(body, &mut bbound, out);
        }
        CheckedExprKind::ClassMethodCall { receiver, args, .. } => {
            collect_checked_expr_free_vars(receiver, bound, out);
            for a in args {
                collect_checked_expr_free_vars(a, bound, out);
            }
        }
        CheckedExprKind::HostCall { callee, args, .. } | CheckedExprKind::HostNew { callee, args, .. } => {
            collect_checked_expr_free_vars(callee, bound, out);
            for a in args {
                collect_checked_expr_free_vars(a, bound, out);
            }
        }
        CheckedExprKind::IfExpr { condition, then_expr, else_expr } => {
            collect_checked_expr_free_vars(condition, bound, out);
            collect_checked_expr_free_vars(then_expr, bound, out);
            collect_checked_expr_free_vars(else_expr, bound, out);
        }
        CheckedExprKind::Lambda { captures, .. } => {
            for (c, _) in captures {
                if !bound.contains(c) {
                    out.insert(c.clone());
                }
            }
        }
        _ => {}
    }
}

fn collect_checked_stmts_free_vars(
    stmts: &[CheckedStmt],
    bound: &mut HashSet<String>,
    out: &mut HashSet<String>,
) {
    for stmt in stmts {
        match &stmt.kind {
            CheckedStmtKind::Let { name, value, .. } => {
                collect_checked_expr_free_vars(value, bound, out);
                bound.insert(name.clone());
            }
            CheckedStmtKind::Set { name, value } => {
                if !bound.contains(name) {
                    out.insert(name.clone());
                }
                collect_checked_expr_free_vars(value, bound, out);
            }
            CheckedStmtKind::Append { target, value, .. } => {
                if !bound.contains(target) {
                    out.insert(target.clone());
                }
                collect_checked_expr_free_vars(value, bound, out);
            }
            CheckedStmtKind::Expr(e)
            | CheckedStmtKind::Discard(e)
            | CheckedStmtKind::Consume(e)
            | CheckedStmtKind::Throw(e)
            | CheckedStmtKind::Always(e)
            | CheckedStmtKind::Prove(e) => {
                collect_checked_expr_free_vars(e, bound, out);
            }
            CheckedStmtKind::Return(Some(e)) => {
                collect_checked_expr_free_vars(e, bound, out);
            }
            CheckedStmtKind::If {
                condition,
                then_stmts,
                else_stmts,
            } => {
                collect_checked_expr_free_vars(condition, bound, out);
                let mut tb = bound.clone();
                collect_checked_stmts_free_vars(then_stmts, &mut tb, out);
                if let Some(es) = else_stmts {
                    let mut eb = bound.clone();
                    collect_checked_stmts_free_vars(es, &mut eb, out);
                }
            }
            CheckedStmtKind::While {
                condition, body, ..
            } => {
                collect_checked_expr_free_vars(condition, bound, out);
                let mut wb = bound.clone();
                collect_checked_stmts_free_vars(body, &mut wb, out);
            }
            CheckedStmtKind::ForRange {
                var,
                start,
                end,
                body,
                ..
            } => {
                collect_checked_expr_free_vars(start, bound, out);
                collect_checked_expr_free_vars(end, bound, out);
                let mut fb = bound.clone();
                fb.insert(var.clone());
                collect_checked_stmts_free_vars(body, &mut fb, out);
            }
            CheckedStmtKind::ForEachList { var, list, body, .. } => {
                collect_checked_expr_free_vars(list, bound, out);
                let mut fb = bound.clone();
                fb.insert(var.clone());
                collect_checked_stmts_free_vars(body, &mut fb, out);
            }
            CheckedStmtKind::Match { subject, arms } => {
                collect_checked_expr_free_vars(subject, bound, out);
                for arm in arms {
                    let mut ab = bound.clone();
                    if let CheckedPattern::Bind { name, .. } = &arm.pattern {
                        ab.insert(name.clone());
                    }
                    collect_checked_stmts_free_vars(&arm.body, &mut ab, out);
                }
            }
            CheckedStmtKind::Provide { bindings, body, .. } => {
                for b in bindings {
                    for h in &b.handlers {
                        let mut hb = bound.clone();
                        for (pn, _) in &h.params {
                            hb.insert(pn.clone());
                        }
                        collect_checked_stmts_free_vars(&h.body, &mut hb, out);
                    }
                }
                let mut pb = bound.clone();
                collect_checked_stmts_free_vars(body, &mut pb, out);
            }
            _ => {}
        }
    }
}

fn lookup_type_expr_refinement(scope: &ModuleScope, ty: &TypeExpr) -> Option<CheckedRefinement> {
    match &ty.kind {
        TypeExprKind::Named(name) => scope.refinements.get(name).cloned(),
        _ => None,
    }
}

fn eval_const_int_expr(expr: &Expr) -> Option<i64> {
    match &expr.kind {
        ExprKind::IntLit(n) => Some(*n),
        ExprKind::Unary {
            op: UnaryOp::Neg,
            expr,
        } => eval_const_int_expr(expr).and_then(|v| v.checked_neg()),
        _ => None,
    }
}

fn eval_checked_const_int(expr: &CheckedExpr) -> Option<i64> {
    match &expr.kind {
        CheckedExprKind::IntLit(n) => Some(*n),
        CheckedExprKind::Unary {
            op: UnaryOp::Neg,
            expr,
        } => eval_checked_const_int(expr).and_then(|v| v.checked_neg()),
        _ => None,
    }
}

fn is_binder_var(expr: &CheckedExpr, binder: &str) -> bool {
    matches!(
        &expr.kind,
        CheckedExprKind::LocalVar(n) if n == binder || n == "value" || n == "self"
    )
}

fn extract_refinement_int_bounds(expr: &CheckedExpr, binder: &str) -> Option<(i64, i64)> {
    let mut lo: Option<i64> = None;
    let mut hi: Option<i64> = None;
    collect_int_bounds(expr, binder, &mut lo, &mut hi);
    match (lo, hi) {
        (Some(a), Some(b)) if a <= b => Some((a, b)),
        _ => None,
    }
}

fn collect_int_bounds(
    expr: &CheckedExpr,
    binder: &str,
    lo: &mut Option<i64>,
    hi: &mut Option<i64>,
) {
    match &expr.kind {
        CheckedExprKind::Between {
            value,
            low,
            high,
            negated: false,
        } if is_binder_var(value, binder) => {
            if let Some(a) = eval_checked_const_int(low) {
                *lo = Some(lo.map_or(a, |prev| prev.max(a)));
            }
            if let Some(b) = eval_checked_const_int(high) {
                *hi = Some(hi.map_or(b, |prev| prev.min(b)));
            }
        }
        CheckedExprKind::Binary {
            op: BinaryOp::And,
            left,
            right,
        } => {
            collect_int_bounds(left, binder, lo, hi);
            collect_int_bounds(right, binder, lo, hi);
        }
        CheckedExprKind::Binary { op, left, right } => {
            if is_binder_var(left, binder)
                && let Some(c) = eval_checked_const_int(right)
            {
                match op {
                    BinaryOp::Gte => *lo = Some(lo.map_or(c, |p| p.max(c))),
                    BinaryOp::Gt => {
                        if let Some(c1) = c.checked_add(1) {
                            *lo = Some(lo.map_or(c1, |p| p.max(c1)));
                        }
                    }
                    BinaryOp::Lte => *hi = Some(hi.map_or(c, |p| p.min(c))),
                    BinaryOp::Lt => {
                        if let Some(c1) = c.checked_sub(1) {
                            *hi = Some(hi.map_or(c1, |p| p.min(c1)));
                        }
                    }
                    BinaryOp::Eq => {
                        *lo = Some(lo.map_or(c, |p| p.max(c)));
                        *hi = Some(hi.map_or(c, |p| p.min(c)));
                    }
                    _ => {}
                }
            } else if is_binder_var(right, binder)
                && let Some(c) = eval_checked_const_int(left)
            {
                match op {
                    BinaryOp::Lte => *lo = Some(lo.map_or(c, |p| p.max(c))),
                    BinaryOp::Lt => {
                        if let Some(c1) = c.checked_add(1) {
                            *lo = Some(lo.map_or(c1, |p| p.max(c1)));
                        }
                    }
                    BinaryOp::Gte => *hi = Some(hi.map_or(c, |p| p.min(c))),
                    BinaryOp::Gt => {
                        if let Some(c1) = c.checked_sub(1) {
                            *hi = Some(hi.map_or(c1, |p| p.min(c1)));
                        }
                    }
                    BinaryOp::Eq => {
                        *lo = Some(lo.map_or(c, |p| p.max(c)));
                        *hi = Some(hi.map_or(c, |p| p.min(c)));
                    }
                    _ => {}
                }
            }
        }
        _ => {}
    }
}

fn pattern_matches_int(pat: &CheckedPattern, v: i64) -> bool {
    match pat {
        CheckedPattern::Wildcard | CheckedPattern::Bind { .. } => true,
        CheckedPattern::IntLit(n) => *n == v,
        CheckedPattern::Or(alts) => alts.iter().any(|p| pattern_matches_int(p, v)),
        _ => false,
    }
}

fn find_missing_refined_int(covered_rows: &[Vec<CheckedPattern>], lo: i64, hi: i64) -> Option<i64> {
    for v in lo..=hi {
        let covered = covered_rows
            .iter()
            .any(|row| row.first().is_some_and(|p| pattern_matches_int(p, v)));
        if !covered {
            return Some(v);
        }
    }
    None
}

// ============================================================================
// Static Linearity Checker (`linear record` / `linear choice`)
// ============================================================================
// Diagnostic codes:
// - E330: Unconsumed linear value (leak at scope/return exit, overwrite, discard, or nested linear field)
// - E331: Use of linear value after move / illegal partial move of linear field
// - E332: Asymmetric consumption across `if`/`else` or `match` branches
// - E333: Linear consumption across loop boundary or leak inside loop

#[derive(Debug, Clone)]
enum LinearVarState {
    Live {
        ty: Type,
        span: Span,
        depth: usize,
    },
    Moved {
        moved_at: Span,
        ty: Type,
        depth: usize,
    },
}

impl LinearVarState {
    fn is_live(&self) -> bool {
        matches!(self, Self::Live { .. })
    }

    fn depth(&self) -> usize {
        match self {
            Self::Live { depth, .. } | Self::Moved { depth, .. } => *depth,
        }
    }
}

fn type_is_linear(
    program: &CheckedProgram,
    ty: &Type,
    visiting: &mut HashSet<(usize, String)>,
) -> bool {
    match ty {
        Type::Record {
            module_id,
            name,
            type_args,
        } => {
            if !visiting.insert((*module_id, name.clone())) {
                return false;
            }
            let res = program.record_def(*module_id, name).is_some_and(|rec| {
                rec.is_linear
                    || rec
                        .fields
                        .iter()
                        .any(|(_, fty)| type_is_linear(program, fty, visiting))
            }) || type_args
                .iter()
                .any(|ta| type_is_linear(program, ta, visiting));
            visiting.remove(&(*module_id, name.clone()));
            res
        }
        Type::Choice {
            module_id,
            name,
            type_args,
        } => {
            if !visiting.insert((*module_id, name.clone())) {
                return false;
            }
            let res = program.choice_def(*module_id, name).is_some_and(|ch| {
                ch.is_linear
                    || ch.variants.iter().any(|v| {
                        v.fields
                            .iter()
                            .any(|(_, fty)| type_is_linear(program, fty, visiting))
                    })
            }) || type_args
                .iter()
                .any(|ta| type_is_linear(program, ta, visiting));
            visiting.remove(&(*module_id, name.clone()));
            res
        }
        Type::Optional(inner) | Type::List(inner) | Type::Stream(inner) => {
            type_is_linear(program, inner, visiting)
        }
        Type::Map(k, v) | Type::Result(k, v) => {
            type_is_linear(program, k, visiting) || type_is_linear(program, v, visiting)
        }
        _ => false,
    }
}

fn is_linear_type(program: &CheckedProgram, ty: &Type) -> bool {
    let mut visiting = HashSet::new();
    type_is_linear(program, ty, &mut visiting)
}

fn check_program_linearity(program: &CheckedProgram, diagnostics: &mut Vec<Diagnostic>) {
    let has_any_linear = program.modules.iter().any(|m| {
        m.records.iter().any(|r| r.is_linear) || m.choices.iter().any(|c| c.is_linear)
    });
    if !has_any_linear {
        return;
    }

    let mut ctx = LinearityChecker {
        program,
        diagnostics,
    };

    for module in &program.modules {
        for func in &module.functions {
            if let CheckedFunctionBody::Portable(stmts) = &func.body {
                let mut env: BTreeMap<String, LinearVarState> = BTreeMap::new();
                for (pname, pty) in &func.params {
                    if is_linear_type(program, pty) {
                        env.insert(
                            pname.clone(),
                            LinearVarState::Live {
                                ty: pty.clone(),
                                span: func.span,
                                depth: 0,
                            },
                        );
                    }
                }
                let diverged = ctx.check_stmts(stmts, &mut env, 0, None);
                if !diverged {
                    ctx.check_unconsumed_at_depth(&env, 0, func.span, "end of function");
                }
            }
        }
    }
}

struct LinearityChecker<'a> {
    program: &'a CheckedProgram,
    diagnostics: &'a mut Vec<Diagnostic>,
}

impl<'a> LinearityChecker<'a> {
    fn check_unconsumed_at_depth(
        &mut self,
        env: &BTreeMap<String, LinearVarState>,
        min_depth: usize,
        exit_span: Span,
        context: &str,
    ) {
        for (name, st) in env {
            if let LinearVarState::Live { ty, span, depth } = st
                && *depth >= min_depth
            {
                let code = if context.contains("loop") {
                    "E333"
                } else {
                    "E330"
                };
                self.diagnostics.push(
                    Diagnostic::error(
                        code,
                        format!(
                            "Linear value '{}' of type '{}' is not consumed before {}",
                            name, ty, context
                        ),
                        *span,
                    )
                    .with_hint(format!(
                        "Pass '{}' to a consuming function, return it, match on it, or release it with 'consume {}' before reaching this exit (at byte {})",
                        name, name, exit_span.start
                    )),
                );
            }
        }
    }

    fn bind_pattern_linear_vars(
        &self,
        pat: &CheckedPattern,
        span: Span,
        depth: usize,
        env: &mut BTreeMap<String, LinearVarState>,
    ) {
        match pat {
            CheckedPattern::Bind { name, ty } => {
                if is_linear_type(self.program, ty) {
                    env.insert(
                        name.clone(),
                        LinearVarState::Live {
                            ty: ty.clone(),
                            span,
                            depth,
                        },
                    );
                }
            }
            CheckedPattern::Ok(inner)
            | CheckedPattern::Error(inner)
            | CheckedPattern::Some(inner) => {
                self.bind_pattern_linear_vars(inner, span, depth, env);
            }
            CheckedPattern::Variant { fields, .. } | CheckedPattern::Record { fields, .. } => {
                for (_, _, subpat) in fields {
                    self.bind_pattern_linear_vars(subpat, span, depth, env);
                }
            }
            CheckedPattern::List { elements, .. } => {
                for el in elements {
                    self.bind_pattern_linear_vars(el, span, depth, env);
                }
            }
            CheckedPattern::Or(alts) => {
                if let Some(first) = alts.first() {
                    self.bind_pattern_linear_vars(first, span, depth, env);
                }
            }
            _ => {}
        }
    }

    fn check_stmts(
        &mut self,
        stmts: &[CheckedStmt],
        env: &mut BTreeMap<String, LinearVarState>,
        depth: usize,
        loop_min_depth: Option<usize>,
    ) -> bool {
        let mut diverged = false;
        for stmt in stmts {
            if diverged {
                break;
            }
            match &stmt.kind {
                CheckedStmtKind::Let {
                    name, ty, value, ..
                } => {
                    self.use_expr(value, false, env, loop_min_depth);
                    if is_linear_type(self.program, ty) {
                        if let Some(LinearVarState::Live {
                            ty: prev_ty,
                            span: prev_span,
                            ..
                        }) = env.get(name)
                        {
                            self.diagnostics.push(Diagnostic::error(
                                "E330",
                                format!(
                                    "Shadowing unconsumed linear variable '{}' of type '{}'",
                                    name, prev_ty
                                ),
                                *prev_span,
                            ));
                        }
                        env.insert(
                            name.clone(),
                            LinearVarState::Live {
                                ty: ty.clone(),
                                span: stmt.span,
                                depth,
                            },
                        );
                    }
                }
                CheckedStmtKind::LetMatch {
                    name,
                    ty,
                    match_stmt,
                    ..
                } => {
                    let sub_div = self.check_stmts(
                        std::slice::from_ref(match_stmt.as_ref()),
                        env,
                        depth,
                        loop_min_depth,
                    );
                    if sub_div {
                        diverged = true;
                    } else if is_linear_type(self.program, ty) {
                        env.insert(
                            name.clone(),
                            LinearVarState::Live {
                                ty: ty.clone(),
                                span: stmt.span,
                                depth,
                            },
                        );
                    }
                }
                CheckedStmtKind::LetOrReturn {
                    name,
                    ty,
                    expr,
                    fallback,
                    ..
                } => {
                    self.use_expr(expr, false, env, loop_min_depth);
                    let mut fb_env = env.clone();
                    self.use_expr(fallback, false, &mut fb_env, loop_min_depth);
                    self.check_unconsumed_at_depth(&fb_env, 0, stmt.span, "early return fallback");
                    if is_linear_type(self.program, ty) {
                        env.insert(
                            name.clone(),
                            LinearVarState::Live {
                                ty: ty.clone(),
                                span: stmt.span,
                                depth,
                            },
                        );
                    }
                }
                CheckedStmtKind::Set { name, value } => {
                    self.use_expr(value, false, env, loop_min_depth);
                    if let Some(prev) = env.get(name).cloned() {
                        if let LinearVarState::Live { ref ty, span, .. } = prev {
                            self.diagnostics.push(Diagnostic::error(
                                "E330",
                                format!(
                                    "Cannot overwrite unconsumed linear variable '{}' of type '{}'",
                                    name, ty
                                ),
                                stmt.span,
                            )
                            .with_hint(format!(
                                "Consume '{}' (defined at byte {}) before assigning a new value",
                                name, span.start
                            )));
                        }
                        env.insert(
                            name.clone(),
                            LinearVarState::Live {
                                ty: value.ty.clone(),
                                span: stmt.span,
                                depth: prev.depth(),
                            },
                        );
                    }
                }
                CheckedStmtKind::Consume(expr) => {
                    if let Some(nested_field) = self.first_nested_linear_field(&expr.ty) {
                        self.diagnostics.push(
                            Diagnostic::error(
                                "E330",
                                format!(
                                    "Cannot 'consume' linear value of type '{}' because field '{}' is also linear",
                                    expr.ty, nested_field
                                ),
                                expr.span,
                            )
                            .with_hint("Destructure with 'match' and consume each nested linear field explicitly"),
                        );
                    }
                    self.use_expr(expr, false, env, loop_min_depth);
                }
                CheckedStmtKind::Discard(expr) | CheckedStmtKind::Expr(expr) => {
                    self.use_expr(expr, false, env, loop_min_depth);
                    if is_linear_type(self.program, &expr.ty) {
                        self.diagnostics.push(
                            Diagnostic::error(
                                "E330",
                                format!(
                                    "Linear value of type '{}' cannot be dropped or ignored",
                                    expr.ty
                                ),
                                expr.span,
                            )
                            .with_hint("Bind the linear value to a variable and consume, return, or match on it"),
                        );
                    }
                }
                CheckedStmtKind::Return(opt) => {
                    if let Some(e) = opt {
                        self.use_expr(e, false, env, loop_min_depth);
                    }
                    self.check_unconsumed_at_depth(env, 0, stmt.span, "returning");
                    diverged = true;
                }
                CheckedStmtKind::Throw(e) => {
                    self.use_expr(e, false, env, loop_min_depth);
                    self.check_unconsumed_at_depth(env, 0, stmt.span, "throwing");
                    diverged = true;
                }
                CheckedStmtKind::Stop | CheckedStmtKind::Skip => {
                    if let Some(min_d) = loop_min_depth {
                        self.check_unconsumed_at_depth(
                            env,
                            min_d,
                            stmt.span,
                            "exiting or continuing loop iteration",
                        );
                    }
                    diverged = true;
                }
                CheckedStmtKind::If {
                    condition,
                    then_stmts,
                    else_stmts,
                } => {
                    self.use_expr(condition, false, env, loop_min_depth);
                    let pre_keys: Vec<String> = env.keys().cloned().collect();
                    let mut then_env = env.clone();
                    let then_div = self.check_stmts(then_stmts, &mut then_env, depth + 1, loop_min_depth);
                    if !then_div {
                        self.check_unconsumed_at_depth(&then_env, depth + 1, stmt.span, "end of 'if' branch");
                    }
                    let mut else_env = env.clone();
                    let else_div = if let Some(es) = else_stmts {
                        let d = self.check_stmts(es, &mut else_env, depth + 1, loop_min_depth);
                        if !d {
                            self.check_unconsumed_at_depth(&else_env, depth + 1, stmt.span, "end of 'else' branch");
                        }
                        d
                    } else {
                        false
                    };
                    match (then_div, else_div) {
                        (true, true) => diverged = true,
                        (true, false) => {
                            for k in pre_keys {
                                if let Some(st) = else_env.get(&k).cloned() {
                                    env.insert(k, st);
                                }
                            }
                        }
                        (false, true) => {
                            for k in pre_keys {
                                if let Some(st) = then_env.get(&k).cloned() {
                                    env.insert(k, st);
                                }
                            }
                        }
                        (false, false) => {
                            for k in pre_keys {
                                let t_live = then_env.get(&k).is_some_and(LinearVarState::is_live);
                                let e_live = else_env.get(&k).is_some_and(LinearVarState::is_live);
                                if t_live != e_live {
                                    self.diagnostics.push(
                                        Diagnostic::error(
                                            "E332",
                                            format!(
                                                "Linear variable '{}' is consumed on one branch of 'if' but not the other",
                                                k
                                            ),
                                            stmt.span,
                                        )
                                        .with_hint("Consume the linear variable on every non-returning branch, or consume it after the 'if'"),
                                    );
                                }
                                if let Some(st) = then_env.get(&k).cloned() {
                                    env.insert(k, st);
                                }
                            }
                        }
                    }
                }
                CheckedStmtKind::Match { subject, arms } => {
                    self.use_expr(subject, false, env, loop_min_depth);
                    let pre_keys: Vec<String> = env.keys().cloned().collect();
                    let mut surviving_envs: Vec<BTreeMap<String, LinearVarState>> = Vec::new();
                    for arm in arms {
                        let mut arm_env = env.clone();
                        self.bind_pattern_linear_vars(&arm.pattern, stmt.span, depth + 1, &mut arm_env);
                        if let Some(guard) = &arm.guard {
                            self.use_expr(guard, true, &mut arm_env, loop_min_depth);
                        }
                        let arm_div = self.check_stmts(&arm.body, &mut arm_env, depth + 1, loop_min_depth);
                        if !arm_div {
                            self.check_unconsumed_at_depth(
                                &arm_env,
                                depth + 1,
                                stmt.span,
                                "end of 'match' arm",
                            );
                            surviving_envs.push(arm_env);
                        }
                    }
                    if !arms.is_empty() && surviving_envs.is_empty() {
                        diverged = true;
                    } else if let Some(first) = surviving_envs.first() {
                        for k in &pre_keys {
                            let first_live = first.get(k).is_some_and(LinearVarState::is_live);
                            if surviving_envs
                                .iter()
                                .skip(1)
                                .any(|ae| ae.get(k).is_some_and(LinearVarState::is_live) != first_live)
                            {
                                self.diagnostics.push(
                                    Diagnostic::error(
                                        "E332",
                                        format!(
                                            "Linear variable '{}' is consumed inconsistently across 'match' arms",
                                            k
                                        ),
                                        stmt.span,
                                    )
                                    .with_hint("Every non-returning arm of 'match' must agree on whether each outer linear variable is consumed"),
                                );
                            }
                            if let Some(st) = first.get(k).cloned() {
                                env.insert(k.clone(), st);
                            }
                        }
                    }
                }
                CheckedStmtKind::While {
                    condition, body, ..
                } => {
                    let body_depth = depth + 1;
                    let mut loop_env = env.clone();
                    self.use_expr(condition, false, &mut loop_env, Some(body_depth));
                    let body_div = self.check_stmts(body, &mut loop_env, body_depth, Some(body_depth));
                    if !body_div {
                        self.check_unconsumed_at_depth(
                            &loop_env,
                            body_depth,
                            stmt.span,
                            "end of 'while' loop iteration",
                        );
                    }
                }
                CheckedStmtKind::ForRange {
                    start, end, body, ..
                } => {
                    self.use_expr(start, false, env, loop_min_depth);
                    self.use_expr(end, false, env, loop_min_depth);
                    let body_depth = depth + 1;
                    let mut loop_env = env.clone();
                    let body_div = self.check_stmts(body, &mut loop_env, body_depth, Some(body_depth));
                    if !body_div {
                        self.check_unconsumed_at_depth(
                            &loop_env,
                            body_depth,
                            stmt.span,
                            "end of 'for' loop iteration",
                        );
                    }
                }
                CheckedStmtKind::ForEachList {
                    var,
                    elem_ty,
                    list,
                    body,
                    ..
                } => {
                    self.use_expr(list, false, env, loop_min_depth);
                    let body_depth = depth + 1;
                    let mut loop_env = env.clone();
                    if is_linear_type(self.program, elem_ty) {
                        loop_env.insert(
                            var.clone(),
                            LinearVarState::Live {
                                ty: elem_ty.clone(),
                                span: stmt.span,
                                depth: body_depth,
                            },
                        );
                    }
                    let body_div = self.check_stmts(body, &mut loop_env, body_depth, Some(body_depth));
                    if !body_div {
                        self.check_unconsumed_at_depth(
                            &loop_env,
                            body_depth,
                            stmt.span,
                            "end of 'for each' loop iteration",
                        );
                    }
                }
                CheckedStmtKind::ForEachMap { map, body, .. } => {
                    self.use_expr(map, false, env, loop_min_depth);
                    let body_depth = depth + 1;
                    let mut loop_env = env.clone();
                    let body_div = self.check_stmts(body, &mut loop_env, body_depth, Some(body_depth));
                    if !body_div {
                        self.check_unconsumed_at_depth(
                            &loop_env,
                            body_depth,
                            stmt.span,
                            "end of 'for each' loop iteration",
                        );
                    }
                }
                CheckedStmtKind::ForEachAwait { stream, body, .. } => {
                    self.use_expr(stream, false, env, loop_min_depth);
                    let body_depth = depth + 1;
                    let mut loop_env = env.clone();
                    let body_div = self.check_stmts(body, &mut loop_env, body_depth, Some(body_depth));
                    if !body_div {
                        self.check_unconsumed_at_depth(
                            &loop_env,
                            body_depth,
                            stmt.span,
                            "end of 'await for' loop iteration",
                        );
                    }
                }
                CheckedStmtKind::Provide { body, .. } => {
                    let sub_div = self.check_stmts(body, env, depth + 1, loop_min_depth);
                    if !sub_div {
                        self.check_unconsumed_at_depth(env, depth + 1, stmt.span, "end of 'provide' block");
                    } else {
                        diverged = true;
                    }
                }
                CheckedStmtKind::Together(tasks) => {
                    for (name, expr) in tasks {
                        self.use_expr(expr, false, env, loop_min_depth);
                        if is_linear_type(self.program, &expr.ty) {
                            env.insert(
                                name.clone(),
                                LinearVarState::Live {
                                    ty: expr.ty.clone(),
                                    span: stmt.span,
                                    depth,
                                },
                            );
                        }
                    }
                }
                CheckedStmtKind::Race {
                    name, ty, branches, ..
                } => {
                    for (_, expr) in branches {
                        self.use_expr(expr, false, env, loop_min_depth);
                    }
                    if is_linear_type(self.program, ty) {
                        env.insert(
                            name.clone(),
                            LinearVarState::Live {
                                ty: ty.clone(),
                                span: stmt.span,
                                depth,
                            },
                        );
                    }
                }
                CheckedStmtKind::Append { value, .. } => {
                    self.use_expr(value, false, env, loop_min_depth);
                }
                CheckedStmtKind::Put { key, value, .. } => {
                    self.use_expr(key, false, env, loop_min_depth);
                    self.use_expr(value, false, env, loop_min_depth);
                }
                CheckedStmtKind::Remove { key, .. } => {
                    self.use_expr(key, false, env, loop_min_depth);
                }
                CheckedStmtKind::Always(e) | CheckedStmtKind::Prove(e) => {
                    self.use_expr(e, true, env, loop_min_depth);
                }
                CheckedStmtKind::Yield(e) | CheckedStmtKind::YieldAll(e) => {
                    self.use_expr(e, false, env, loop_min_depth);
                }
                CheckedStmtKind::TargetBlock(map) => {
                    for stmts in map.values() {
                        let mut branch_env = env.clone();
                        let bdiv = self.check_stmts(stmts, &mut branch_env, depth + 1, loop_min_depth);
                        if !bdiv {
                            self.check_unconsumed_at_depth(
                                &branch_env,
                                depth + 1,
                                stmt.span,
                                "end of target block",
                            );
                        }
                    }
                }
            }
        }
        diverged
    }

    fn first_nested_linear_field(&self, ty: &Type) -> Option<String> {
        match ty {
            Type::Record {
                module_id, name, ..
            } => {
                let rec = self.program.record_def(*module_id, name)?;
                rec.fields
                    .iter()
                    .find(|(_, fty)| is_linear_type(self.program, fty))
                    .map(|(fname, _)| fname.clone())
            }
            Type::Choice {
                module_id, name, ..
            } => {
                let ch = self.program.choice_def(*module_id, name)?;
                for v in &ch.variants {
                    if let Some((fname, _)) = v
                        .fields
                        .iter()
                        .find(|(_, fty)| is_linear_type(self.program, fty))
                    {
                        return Some(format!("{}.{}", v.name, fname));
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn use_expr(
        &mut self,
        expr: &CheckedExpr,
        borrow_only: bool,
        env: &mut BTreeMap<String, LinearVarState>,
        loop_min_depth: Option<usize>,
    ) {
        match &expr.kind {
            CheckedExprKind::LocalVar(name) => {
                if let Some(st) = env.get(name).cloned() {
                    match st {
                        LinearVarState::Moved { moved_at, ty, .. } => {
                            self.diagnostics.push(
                                Diagnostic::error(
                                    "E331",
                                    format!(
                                        "Use of moved linear variable '{}' of type '{}'",
                                        name, ty
                                    ),
                                    expr.span,
                                )
                                .with_hint(format!(
                                    "'{}' was already consumed at byte {}",
                                    name, moved_at.start
                                )),
                            );
                        }
                        LinearVarState::Live { ty, depth, .. } => {
                            if !borrow_only {
                                if let Some(min_d) = loop_min_depth
                                    && depth < min_d
                                {
                                    self.diagnostics.push(
                                        Diagnostic::error(
                                            "E333",
                                            format!(
                                                "Cannot consume outer linear variable '{}' inside a loop",
                                                name
                                            ),
                                            expr.span,
                                        )
                                        .with_hint("A loop may run zero or multiple times; consume outer linear values before or after the loop"),
                                    );
                                }
                                env.insert(
                                    name.clone(),
                                    LinearVarState::Moved {
                                        moved_at: expr.span,
                                        ty,
                                        depth,
                                    },
                                );
                            }
                        }
                    }
                }
            }
            CheckedExprKind::FieldAccess { target, field }
            | CheckedExprKind::OptionalField { target, field, .. } => {
                if is_linear_type(self.program, &expr.ty) && !borrow_only {
                    self.diagnostics.push(
                        Diagnostic::error(
                            "E331",
                            format!(
                                "Cannot move linear field '{}' out of linear value via field access",
                                field
                            ),
                            expr.span,
                        )
                        .with_hint("Destructure the parent record with 'match' to take ownership of linear fields"),
                    );
                }
                // Reading a non-linear field borrows the linear owner without consuming it
                // while still rejecting use-after-move.
                self.use_expr(target, true, env, loop_min_depth);
            }
            CheckedExprKind::Unary { expr: operand, .. }
            | CheckedExprKind::Await(operand)
            | CheckedExprKind::TargetCast { expr: operand, .. }
            | CheckedExprKind::OrFail { expr: operand, .. }
            | CheckedExprKind::Round(operand)
            | CheckedExprKind::Distinct(operand)
            | CheckedExprKind::SumOf { list: operand, .. }
            | CheckedExprKind::LastOf(operand)
            | CheckedExprKind::Resume(operand) => {
                self.use_expr(operand, borrow_only, env, loop_min_depth);
            }
            CheckedExprKind::StateCheck { expr: inner, .. }
            | CheckedExprKind::LengthOf(inner)
            | CheckedExprKind::HostMember {
                target_expr: inner, ..
            } => {
                self.use_expr(inner, true, env, loop_min_depth);
            }
            CheckedExprKind::Binary { left, right, .. } => {
                self.use_expr(left, borrow_only, env, loop_min_depth);
                self.use_expr(right, borrow_only, env, loop_min_depth);
            }
            CheckedExprKind::Between {
                value, low, high, ..
            }
            | CheckedExprKind::Clamp { value, low, high } => {
                self.use_expr(value, borrow_only, env, loop_min_depth);
                self.use_expr(low, borrow_only, env, loop_min_depth);
                self.use_expr(high, borrow_only, env, loop_min_depth);
            }
            CheckedExprKind::Percent { value, rate, .. } => {
                self.use_expr(value, borrow_only, env, loop_min_depth);
                self.use_expr(rate, borrow_only, env, loop_min_depth);
            }
            CheckedExprKind::Call { callee, args } => {
                if let CallTarget::Indirect(f) = callee {
                    self.use_expr(f, true, env, loop_min_depth);
                }
                for a in args {
                    self.use_expr(a, borrow_only, env, loop_min_depth);
                }
            }
            CheckedExprKind::CapabilityCall { args, .. } => {
                for a in args {
                    self.use_expr(a, borrow_only, env, loop_min_depth);
                }
            }
            CheckedExprKind::ClassMethodCall { receiver, args, .. } => {
                self.use_expr(receiver, borrow_only, env, loop_min_depth);
                for a in args {
                    self.use_expr(a, borrow_only, env, loop_min_depth);
                }
            }
            CheckedExprKind::HostCall { callee, args, .. }
            | CheckedExprKind::HostNew { callee, args, .. } => {
                self.use_expr(callee, true, env, loop_min_depth);
                for a in args {
                    self.use_expr(a, borrow_only, env, loop_min_depth);
                }
            }
            CheckedExprKind::Combinator { receiver, arg, .. } => {
                self.use_expr(receiver, borrow_only, env, loop_min_depth);
                self.use_expr(arg, borrow_only, env, loop_min_depth);
            }
            CheckedExprKind::RecordLit { fields, .. } | CheckedExprKind::ObjectLit(fields) => {
                for (_, v) in fields {
                    self.use_expr(v, borrow_only, env, loop_min_depth);
                }
            }
            CheckedExprKind::ChoiceConstruct { args, .. } => {
                for (_, v) in args {
                    self.use_expr(v, borrow_only, env, loop_min_depth);
                }
            }
            CheckedExprKind::RecordUpdate { base, updates, .. } => {
                self.use_expr(base, borrow_only, env, loop_min_depth);
                for (_, v) in updates {
                    self.use_expr(v, borrow_only, env, loop_min_depth);
                }
            }
            CheckedExprKind::ListLit(items) => {
                for item in items {
                    self.use_expr(item, borrow_only, env, loop_min_depth);
                }
            }
            CheckedExprKind::MapLit(entries) => {
                for (k, v) in entries {
                    self.use_expr(k, borrow_only, env, loop_min_depth);
                    self.use_expr(v, borrow_only, env, loop_min_depth);
                }
            }
            CheckedExprKind::ItemAt { index, list } => {
                self.use_expr(list, true, env, loop_min_depth);
                self.use_expr(index, false, env, loop_min_depth);
            }
            CheckedExprKind::ValueAt { key, map } => {
                self.use_expr(map, true, env, loop_min_depth);
                self.use_expr(key, false, env, loop_min_depth);
            }
            CheckedExprKind::JoinText { list, sep } => {
                self.use_expr(list, true, env, loop_min_depth);
                self.use_expr(sep, true, env, loop_min_depth);
            }
            CheckedExprKind::IfExpr {
                condition,
                then_expr,
                else_expr,
            } => {
                self.use_expr(condition, false, env, loop_min_depth);
                let pre_keys: Vec<String> = env.keys().cloned().collect();
                let mut then_env = env.clone();
                let mut else_env = env.clone();
                self.use_expr(then_expr, borrow_only, &mut then_env, loop_min_depth);
                self.use_expr(else_expr, borrow_only, &mut else_env, loop_min_depth);
                for k in pre_keys {
                    let t_live = then_env.get(&k).is_some_and(LinearVarState::is_live);
                    let e_live = else_env.get(&k).is_some_and(LinearVarState::is_live);
                    if t_live != e_live {
                        self.diagnostics.push(Diagnostic::error(
                            "E332",
                            format!(
                                "Linear variable '{}' is consumed in one branch of conditional expression but not the other",
                                k
                            ),
                            expr.span,
                        ));
                    }
                    if let Some(st) = then_env.get(&k).cloned() {
                        env.insert(k, st);
                    }
                }
            }
            CheckedExprKind::OrDefault {
                expr: inner,
                fallback,
                ..
            } => {
                self.use_expr(inner, borrow_only, env, loop_min_depth);
                self.use_expr(fallback, borrow_only, env, loop_min_depth);
            }
            CheckedExprKind::IfNarrow {
                subject,
                guard,
                then_expr,
                else_expr,
                ..
            } => {
                self.use_expr(subject, false, env, loop_min_depth);
                if let Some(g) = guard {
                    self.use_expr(g, true, env, loop_min_depth);
                }
                let pre_keys: Vec<String> = env.keys().cloned().collect();
                let mut then_env = env.clone();
                let mut else_env = env.clone();
                self.use_expr(then_expr, borrow_only, &mut then_env, loop_min_depth);
                self.use_expr(else_expr, borrow_only, &mut else_env, loop_min_depth);
                for k in pre_keys {
                    let t_live = then_env.get(&k).is_some_and(LinearVarState::is_live);
                    let e_live = else_env.get(&k).is_some_and(LinearVarState::is_live);
                    if t_live != e_live {
                        self.diagnostics.push(Diagnostic::error(
                            "E332",
                            format!(
                                "Linear variable '{}' is consumed inconsistently across narrowing conditional branches",
                                k
                            ),
                            expr.span,
                        ));
                    }
                    if let Some(st) = then_env.get(&k).cloned() {
                        env.insert(k, st);
                    }
                }
            }
            CheckedExprKind::InterpolatedString(parts) => {
                for p in parts {
                    if let CheckedStringPart::Expr(e) = p {
                        self.use_expr(e, true, env, loop_min_depth);
                    }
                }
            }
            CheckedExprKind::Retry { call, .. } => {
                self.use_expr(call, borrow_only, env, loop_min_depth);
            }
            CheckedExprKind::Batch { list, call, .. } => {
                self.use_expr(list, borrow_only, env, loop_min_depth);
                self.use_expr(call, borrow_only, env, loop_min_depth);
            }
            CheckedExprKind::Rows {
                list,
                filters,
                take,
                ..
            } => {
                self.use_expr(list, borrow_only, env, loop_min_depth);
                for f in filters {
                    self.use_expr(f, true, env, loop_min_depth);
                }
                if let Some(t) = take {
                    self.use_expr(t, true, env, loop_min_depth);
                }
            }
            CheckedExprKind::FilterList {
                list, predicate, ..
            } => {
                self.use_expr(list, borrow_only, env, loop_min_depth);
                self.use_expr(predicate, true, env, loop_min_depth);
            }
            CheckedExprKind::MapList {
                list, transform, ..
            } => {
                self.use_expr(list, borrow_only, env, loop_min_depth);
                self.use_expr(transform, true, env, loop_min_depth);
            }
            CheckedExprKind::Handle { body, .. } => {
                let mut sub_env = env.clone();
                let _ = self.check_stmts(body, &mut sub_env, 1, loop_min_depth);
            }
            CheckedExprKind::Lambda { .. }
            | CheckedExprKind::IntLit(_)
            | CheckedExprKind::DecimalLit(_)
            | CheckedExprKind::BoolLit(_)
            | CheckedExprKind::StringLit(_)
            | CheckedExprKind::NoneLit
            | CheckedExprKind::SelfField(_)
            | CheckedExprKind::ClassRef { .. }
            | CheckedExprKind::FuncRef { .. }
            | CheckedExprKind::ExternalFuncRef { .. }
            | CheckedExprKind::HostSymbol { .. }
            | CheckedExprKind::ChoiceUnit { .. } => {}
        }
    }
}
