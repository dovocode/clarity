use std::collections::{BTreeMap, HashMap, HashSet};

use crate::ast::*;
use crate::diagnostics::{Diagnostic, Span};
use crate::host_go::GoInspector;
use crate::project::LoadedProject;
use crate::types::*;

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
    is_async: bool,
    is_generator: bool,
    params: Vec<(String, Type)>,
    ret: Type,
}

#[derive(Debug, Clone)]
struct ClassMethodSig {
    is_async: bool,
    is_generator: bool,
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
    aliases: HashMap<String, (bool, Type)>,
    records: HashMap<String, (bool, CheckedRecord)>,
    choices: HashMap<String, (bool, CheckedChoice)>,
    classes: HashMap<String, ClassSig>,
    functions: HashMap<String, ExportedFunctionSig>,
}

#[derive(Debug, Clone)]
struct LocalBinding {
    ty: Type,
    mutable: bool,
    depth: usize,
}

#[derive(Debug, Clone)]
enum ResolvedTypeRef {
    Alias(Type),
    Record { module_id: usize, name: String },
    Choice { module_id: usize, name: String },
    Class { module_id: usize, name: String },
    External { module_id: usize, name: String },
}

#[derive(Debug, Clone)]
struct ImportedFunctionRef {
    module_id: usize,
    name: String,
    is_async: bool,
    is_generator: bool,
    params: Vec<(String, Type)>,
    ret: Type,
    inferred_ret: bool,
}

#[derive(Debug, Clone)]
struct InferredSymbolEntry {
    target: Target,
    package: String,
    local_name: String,
    original_name: Option<String>,
    is_namespace: bool,
}

struct ModuleScope {
    types: HashMap<String, ResolvedTypeRef>,
    functions: HashMap<String, ImportedFunctionRef>,
    inferred_symbols: HashMap<String, InferredSymbolEntry>,
    inferred_imports: Vec<CheckedInferredImport>,
    external_types: BTreeMap<String, CheckedExternalType>,
    external_decorators: BTreeMap<String, CheckedExternalDecorator>,
    external_callables: BTreeMap<String, CheckedExternalCallable>,
    records: HashMap<String, CheckedRecord>,
    choices: HashMap<String, CheckedChoice>,
    classes: HashMap<String, ClassSig>,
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
        for (mod_path, version) in &project.config.go_dependencies {
            go_inspector.register_module(mod_path.clone(), version.clone());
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
            let (scope, export) = self.register_module(mod_idx);
            self.scopes.push(scope);
            self.exports.push(export);
            let checked = self.check_module_bodies(mod_idx);
            for f in &checked.functions {
                if let Some(sig) = self.exports[mod_idx].functions.get_mut(&f.name) {
                    sig.ret = f.return_type.clone();
                }
            }
            checked_modules.push(checked);
        }

        if self.diagnostics.is_empty() {
            Ok(CheckedProgram {
                config: self.project.config.clone(),
                modules: checked_modules,
                entry_module_index: self.project.entry_module_index,
            })
        } else {
            Err(std::mem::take(&mut self.diagnostics))
        }
    }

    fn register_module(&mut self, mod_idx: usize) -> (ModuleScope, ModuleExports) {
        let loaded = &self.project.modules[mod_idx];
        let m = &loaded.module;

        let mut scope = ModuleScope {
            types: HashMap::new(),
            functions: HashMap::new(),
            inferred_symbols: HashMap::new(),
            inferred_imports: Vec::new(),
            external_types: BTreeMap::new(),
            external_decorators: BTreeMap::new(),
            external_callables: BTreeMap::new(),
            records: HashMap::new(),
            choices: HashMap::new(),
            classes: HashMap::new(),
            local_imports: Vec::new(),
        };

        // 1a. Import symbols from already-registered dependency modules.
        for imp in &m.imports {
            let Some(&src_id) = loaded.resolved_imports.get(&imp.path) else {
                continue;
            };
            let src_mod_name = self.project.modules[src_id].module.name.clone();
            let src_exports = &self.exports[src_id];
            for item in &imp.items {
                let local_name = item.alias.clone().unwrap_or_else(|| item.name.clone());
                if let Some((public, rec)) = src_exports.records.get(&item.name) {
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
                        symbol_name: item.name.clone(),
                        local_name,
                        kind: ImportedSymbolKind::Record,
                    });
                } else if let Some((public, choice)) = src_exports.choices.get(&item.name) {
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
                        symbol_name: item.name.clone(),
                        local_name,
                        kind: ImportedSymbolKind::Choice,
                    });
                } else if let Some((public, alias_ty)) = src_exports.aliases.get(&item.name) {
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
                    scope
                        .types
                        .insert(local_name.clone(), ResolvedTypeRef::Alias(alias_ty.clone()));
                    scope.local_imports.push(CheckedLocalImport {
                        source_module_id: src_id,
                        source_module_name: src_mod_name.clone(),
                        symbol_name: item.name.clone(),
                        local_name,
                        kind: ImportedSymbolKind::TypeAlias,
                    });
                } else if let Some(cls) = src_exports.classes.get(&item.name) {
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
                        symbol_name: item.name.clone(),
                        local_name,
                        kind: ImportedSymbolKind::Class,
                    });
                } else if let Some(ExportedFunctionSig {
                    public,
                    is_async,
                    is_generator,
                    params,
                    ret,
                }) = src_exports.functions.get(&item.name)
                {
                    if !public {
                        self.diagnostics.push(Diagnostic::error(
                            "E205",
                            format!(
                                "Function '{}' in module '{}' is private; mark it 'public'",
                                item.name, src_mod_name
                            ),
                            item.span,
                        ));
                    }
                    scope.functions.insert(
                        local_name.clone(),
                        ImportedFunctionRef {
                            module_id: src_id,
                            name: item.name.clone(),
                            is_async: *is_async,
                            is_generator: *is_generator,
                            params: params.clone(),
                            ret: ret.clone(),
                            inferred_ret: false,
                        },
                    );
                    scope.local_imports.push(CheckedLocalImport {
                        source_module_id: src_id,
                        source_module_name: src_mod_name.clone(),
                        symbol_name: item.name.clone(),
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
            if ext.target == Target::Go
                && let Some(ver) = &ext.version
            {
                let mod_path = ext.go_module.clone().unwrap_or_else(|| ext.package.clone());
                self.go_inspector.register_module(mod_path, ver.clone());
            }
            match &ext.import_kind {
                ExternalImportKind::Namespace { alias, is_default } => {
                    let entry = InferredSymbolEntry {
                        target: ext.target,
                        package: ext.package.clone(),
                        local_name: alias.clone(),
                        original_name: None,
                        is_namespace: !is_default,
                    };
                    scope.inferred_symbols.insert(alias.clone(), entry);
                    scope.inferred_imports.push(CheckedInferredImport {
                        target: ext.target,
                        package: ext.package.clone(),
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
                                    package: ext.package.clone(),
                                    target_type: item.name.clone(),
                                    global: false,
                                },
                            );
                        } else {
                            let entry = InferredSymbolEntry {
                                target: ext.target,
                                package: ext.package.clone(),
                                local_name: local_name.clone(),
                                original_name: Some(item.name.clone()),
                                is_namespace: false,
                            };
                            scope.inferred_symbols.insert(local_name.clone(), entry);
                            scope.inferred_imports.push(CheckedInferredImport {
                                target: ext.target,
                                package: ext.package.clone(),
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
                                .insert(ext.target, (ext.package.clone(), item.name.clone()));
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
                            package: ext.package.clone(),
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
            let resolved = resolve_type_expr(&scope, &mut self.diagnostics, &alias.target);
            scope
                .types
                .insert(alias.name.clone(), ResolvedTypeRef::Alias(resolved.clone()));
            exported_aliases.insert(alias.name.clone(), (alias.public, resolved));
        }

        // 1d. Resolve record fields.
        let mut exported_records = HashMap::new();
        for rec in &m.records {
            let mut seen_fields = HashSet::new();
            let mut fields = Vec::new();
            for f in &rec.fields {
                if !seen_fields.insert(f.name.clone()) {
                    self.diagnostics.push(Diagnostic::error(
                        "E207",
                        format!("Duplicate field '{}' in type '{}'", f.name, rec.name),
                        f.span,
                    ));
                }
                let ty = resolve_type_expr(&scope, &mut self.diagnostics, &f.ty);
                fields.push((f.name.clone(), ty));
            }
            let checked_rec = CheckedRecord {
                public: rec.public,
                name: rec.name.clone(),
                fields,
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
                    let ty = resolve_type_expr(&scope, &mut self.diagnostics, &f.ty);
                    fields.push((f.name.clone(), ty));
                }
                variants.push(CheckedVariant {
                    name: v.name.clone(),
                    fields,
                });
            }
            let checked_choice = CheckedChoice {
                public: ch.public,
                name: ch.name.clone(),
                variants,
            };
            scope.choices.insert(ch.name.clone(), checked_choice.clone());
            exported_choices.insert(ch.name.clone(), (ch.public, checked_choice));
        }

        // 1f. Resolve external decorators & callables and validate cross-target signature agreement.
        for ext in &m.externals {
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
                        .insert(ext.target, (ext.package.clone(), target_symbol.clone()));
                }
                if let ExternalItem::Callable {
                    kind,
                    is_async,
                    name,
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
                                "External {:?} '{}' must take a receiver as its first parameter",
                                kind, name
                            ),
                            *span,
                        ));
                    }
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
                        package: ext.package.clone(),
                        ts_namespace: ext.ts_namespace.clone(),
                        kind: *kind,
                        target_symbol: target_symbol.clone(),
                        ts_import_style: *ts_import_style,
                        borrowed_params,
                        param_casts,
                        fallible_text: *fallible_text,
                        raw_return_type,
                    };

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
                    resolve_type_expr(&scope, &mut self.diagnostics, &p.ty),
                ));
            }
            let (ret, inferred_ret) = match &func.return_type {
                Some(rt) => (resolve_type_expr(&scope, &mut self.diagnostics, rt), false),
                None => (Type::Unknown, true),
            };
            scope.functions.insert(
                func.name.clone(),
                ImportedFunctionRef {
                    module_id: mod_idx,
                    name: func.name.clone(),
                    is_async: func.is_async,
                    is_generator: func.is_generator,
                    params: params.clone(),
                    ret: ret.clone(),
                    inferred_ret,
                },
            );
            exported_functions.insert(
                func.name.clone(),
                ExportedFunctionSig {
                    public: func.public,
                    is_async: func.is_async,
                    is_generator: func.is_generator,
                    params,
                    ret,
                },
            );
        }

        let exports = ModuleExports {
            aliases: exported_aliases,
            records: exported_records,
            choices: exported_choices,
            classes: exported_classes,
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
                decorators: checked_decs,
                injected_fields: checked_fields,
                methods: checked_methods,
                span: cls.span,
            });
        }

        // Validate external types in function signatures against active targets when portable.
        for func in &m.functions {
            let func_ref = self.scopes[mod_idx].functions[&func.name].clone();
            let mut final_ret = func_ref.ret.clone();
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
                    for (pname, pty) in &func_ref.params {
                        fc.define_local(pname.clone(), pty.clone(), false);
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
                        for (pname, pty) in &func_ref.params {
                            fc.define_local(pname.clone(), pty.clone(), false);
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

            if func_ref.inferred_ret
                && let Some(fslot) = self.scopes[mod_idx].functions.get_mut(&func.name)
            {
                fslot.ret = final_ret.clone();
                fslot.inferred_ret = false;
            }

            checked_functions.push(CheckedFunction {
                public: func.public,
                is_async: func.is_async,
                is_generator: func.is_generator,
                name: func.name.clone(),
                params: func_ref.params,
                return_type: final_ret,
                inferred_return_type: func_ref.inferred_ret,
                body,
                span: func.span,
            });
        }

        let external_packages = m
            .externals
            .iter()
            .map(|e| CheckedExternalPackage {
                target: e.target,
                package: e.package.clone(),
                go_module: e.go_module.clone(),
                version: e.version.clone(),
                ts_types_package: e.ts_types_package.clone(),
                side_effect: e.side_effect,
                features: e.features.clone(),
                ts_namespace: e.ts_namespace.clone(),
                rust_traits: e.rust_traits.clone(),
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

        CheckedModule {
            id: mod_idx,
            name: m.name.clone(),
            local_imports: self.scopes[mod_idx].local_imports.clone(),
            external_packages,
            inferred_imports: self.scopes[mod_idx].inferred_imports.clone(),
            external_types: self.scopes[mod_idx].external_types.clone(),
            external_decorators: self.scopes[mod_idx].external_decorators.clone(),
            external_callables: self.scopes[mod_idx].external_callables.clone(),
            records,
            choices,
            classes: checked_classes,
            functions: checked_functions,
        }
    }

    fn verify_type_available_for_targets(&mut self, ty: &Type, targets: &[Target], span: Span) {
        match ty {
            Type::External { module_id, name } => {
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
}

struct FuncChecker<'a, 'b> {
    checker: &'b mut ProjectChecker<'a>,
    mod_idx: usize,
    expected_return: Type,
    inferred_return: Option<Type>,
    in_async: bool,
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
        match ty {
            Type::External { .. } | Type::Stream(_) => true,
            Type::List(t) | Type::Optional(t) => self.is_affine_type(t),
            Type::Map(k, v) | Type::Result(k, v) => self.is_affine_type(k) || self.is_affine_type(v),
            Type::Record { module_id, name } => self
                .checker
                .lookup_record(*module_id, name)
                .is_some_and(|r| r.fields.iter().any(|(_, ft)| self.is_affine_type(ft))),
            Type::Choice { module_id, name } => self
                .checker
                .lookup_choice(*module_id, name)
                .is_some_and(|c| {
                    c.variants
                        .iter()
                        .any(|v| v.fields.iter().any(|(_, ft)| self.is_affine_type(ft)))
                }),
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
                .with_hint(format!("Declare it as 'let mutable {} = ...'", name)),
            );
        }
        if binding.depth < self.capture_boundary_depth {
            self.checker.diagnostics.push(
                Diagnostic::error(
                    "E316",
                    format!(
                        "Cannot mutate captured outer variable '{}' inside a lambda (borrow-proof safety)",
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
                        "Cannot mutate '{}' while iterating over it (borrow-proof safety)",
                        name
                    ),
                    span,
                )
                .with_hint("Collect updates into a separate mutable collection and apply them after the loop"),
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
                        "External handle '{}' was already moved and cannot be used again",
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
                            "Cannot consume outer external handle '{}' inside a loop (would move on first iteration)",
                            name
                        ),
                        span,
                    )
                    .with_hint("Mark the external parameter as 'borrowed' or create the handle inside the loop"),
                );
                return;
            }
            if binding.depth < self.capture_boundary_depth {
                self.checker.diagnostics.push(
                    Diagnostic::error(
                        "E317",
                        format!(
                            "Cannot consume captured external handle '{}' inside a lambda",
                            name
                        ),
                        span,
                    )
                    .with_hint("Mark the external parameter as 'borrowed' or pass the handle directly"),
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
        let depth = self.scopes.len().saturating_sub(1);
        if let Some(top) = self.scopes.last_mut() {
            top.insert(name, LocalBinding { ty, mutable, depth });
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
        let mut out = Vec::with_capacity(block.stmts.len());
        for stmt in &block.stmts {
            if let Some(cs) = self.check_stmt(stmt) {
                out.push(cs);
            }
        }
        self.pop_scope();
        out
    }

    fn check_stmt(&mut self, stmt: &Stmt) -> Option<CheckedStmt> {
        let kind = match &stmt.kind {
            StmtKind::Let {
                name,
                mutable,
                ty,
                value,
            } => {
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
                            .with_hint("Add an explicit type annotation, e.g. 'let items: List of Text = []'"),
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
                        format!("Unknown map variable '{}'", target),
                        stmt.span,
                    ));
                    return None;
                };
                self.check_mutation_allowed(target, &binding, stmt.span);
                let (key_ty, val_ty) = match binding.ty {
                    Type::Map(k, v) => (*k, *v),
                    other => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!("Cannot put into '{}' of type '{}' (expected Map)", target, other),
                            stmt.span,
                        ));
                        (Type::Unknown, Type::Unknown)
                    }
                };
                let mut checked_key = self.check_expr(key, Some(&key_ty));
                let mut checked_val = self.check_expr(value, Some(&val_ty));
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
                if !types_compatible(&val_ty, &checked_val.ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!(
                            "Map '{}' expects value of type '{}', found '{}'",
                            target, val_ty, checked_val.ty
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
                        format!("Condition in 'if' must be 'Flag', found '{}'", cond.ty),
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
            StmtKind::ForEach {
                var,
                value_var,
                iterable,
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
                            format!("Range start must be 'Whole', found '{}'", s.ty),
                            start.span,
                        ));
                    }
                    if e.ty != Type::Whole && e.ty != Type::Unknown {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!("Range end must be 'Whole', found '{}'", e.ty),
                            end.span,
                        ));
                    }
                    self.push_scope();
                    self.loop_scope_depths.push(self.scopes.len() - 1);
                    self.define_local(var.clone(), Type::Whole, false);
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
                                    "Cannot iterate over a Stream with synchronous 'for each'",
                                    expr.span,
                                )
                                .with_hint("Use 'for each await item in stream { ... }' inside an async function or generator"),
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
                            "'for each await' can only be used inside an 'async' function, method, or generator",
                            stmt.span,
                        )
                        .with_hint("Mark the enclosing function, method, or generator with 'async'"),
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
                            format!("'for each await' expects a Stream, found '{}'", other),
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
            StmtKind::While { condition, body } => {
                let cond = self.check_expr(condition, Some(&Type::Flag));
                if cond.ty != Type::Flag && cond.ty != Type::Unknown {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("Condition in 'while' must be 'Flag', found '{}'", cond.ty),
                        condition.span,
                    ));
                }
                self.loop_scope_depths.push(self.scopes.len());
                self.loop_depth += 1;
                let checked_body = self.check_block(body);
                self.loop_depth -= 1;
                self.loop_scope_depths.pop();
                CheckedStmtKind::While {
                    condition: cond,
                    body: checked_body,
                }
            }
            StmtKind::Match { subject, arms } => self.check_match_stmt(subject, arms, stmt.span)?,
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
            StmtKind::Yield(expr) => {
                let Some(expected_item) = self.yield_type.clone() else {
                    self.checker.diagnostics.push(
                        Diagnostic::error(
                            "E320",
                            "'yield' can only be used inside an 'async define generator'",
                            stmt.span,
                        )
                        .with_hint("Declare an async generator with 'async define generator name(...) emitting T'"),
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
                            "'yield all' can only be used inside an 'async define generator'",
                            stmt.span,
                        )
                        .with_hint("Declare an async generator with 'async define generator name(...) emitting T'"),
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
                                    "'yield all' stream item type mismatch: expected 'Stream of {}', found 'Stream of {}'",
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
                                "'yield all' expects 'Stream of {}', found '{}'",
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
                        "'stop' can only be used inside a loop",
                        stmt.span,
                    ));
                }
                CheckedStmtKind::Stop
            }
            StmtKind::Skip => {
                if self.loop_depth == 0 {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E307",
                        "'skip' can only be used inside a loop",
                        stmt.span,
                    ));
                }
                CheckedStmtKind::Skip
            }
            StmtKind::Expr(expr) => {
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

    fn check_match_stmt(
        &mut self,
        subject: &Expr,
        arms: &[MatchArm],
        span: Span,
    ) -> Option<CheckedStmtKind> {
        let checked_subject = self.check_expr(subject, None);
        match checked_subject.ty.clone() {
            Type::Choice { module_id, name } => {
                let choice = self.checker.lookup_choice(module_id, &name)?.clone();
                let mut covered = HashSet::new();
                let mut has_wildcard = false;
                let mut checked_arms = Vec::new();

                let saved_moved = self.moved_externals.clone();
                let mut merged_moved = saved_moved.clone();

                for arm in arms {
                    self.moved_externals = saved_moved.clone();
                    match &arm.pattern.kind {
                        PatternKind::Wildcard => {
                            has_wildcard = true;
                            let body = self.check_block(&arm.body);
                            if !block_always_returns(&body) {
                                merged_moved.extend(self.moved_externals.clone());
                            }
                            checked_arms.push(CheckedChoiceArm {
                                variant_name: None,
                                bindings: Vec::new(),
                                body,
                            });
                        }
                        PatternKind::None => {
                            if let Some(variant) = choice.variants.iter().find(|v| v.name == "none")
                            {
                                if !variant.fields.is_empty() {
                                    self.checker.diagnostics.push(Diagnostic::error(
                                        "E309",
                                        format!(
                                            "Variant '{}.none' expects {} binding(s)",
                                            name,
                                            variant.fields.len()
                                        ),
                                        arm.pattern.span,
                                    ));
                                }
                                covered.insert("none".to_string());
                                let body = self.check_block(&arm.body);
                                if !block_always_returns(&body) {
                                    merged_moved.extend(self.moved_externals.clone());
                                }
                                checked_arms.push(CheckedChoiceArm {
                                    variant_name: Some("none".to_string()),
                                    bindings: Vec::new(),
                                    body,
                                });
                            } else {
                                self.checker.diagnostics.push(Diagnostic::error(
                                    "E309",
                                    format!("Choice '{}' has no variant named 'none'", name),
                                    arm.pattern.span,
                                ));
                            }
                        }
                        PatternKind::Variant {
                            name: v_name,
                            bindings,
                        } => {
                            let Some(variant) = choice.variants.iter().find(|v| &v.name == v_name)
                            else {
                                self.checker.diagnostics.push(Diagnostic::error(
                                    "E309",
                                    format!("Choice '{}' has no variant named '{}'", name, v_name),
                                    arm.pattern.span,
                                ));
                                continue;
                            };
                            if bindings.len() != variant.fields.len() {
                                self.checker.diagnostics.push(Diagnostic::error(
                                    "E309",
                                    format!(
                                        "Variant '{}.{}' has {} field(s), found {} binding(s)",
                                        name,
                                        v_name,
                                        variant.fields.len(),
                                        bindings.len()
                                    ),
                                    arm.pattern.span,
                                ));
                            }
                            covered.insert(v_name.clone());
                            self.push_scope();
                            let mut checked_bindings = Vec::new();
                            for (b_name, (f_name, f_ty)) in
                                bindings.iter().zip(variant.fields.iter())
                            {
                                self.define_local(b_name.clone(), f_ty.clone(), false);
                                checked_bindings.push((
                                    b_name.clone(),
                                    f_name.clone(),
                                    f_ty.clone(),
                                ));
                            }
                            let body = self.check_block_inner(&arm.body);
                            self.pop_scope();
                            if !block_always_returns(&body) {
                                merged_moved.extend(self.moved_externals.clone());
                            }
                            checked_arms.push(CheckedChoiceArm {
                                variant_name: Some(v_name.clone()),
                                bindings: checked_bindings,
                                body,
                            });
                        }
                        other => {
                            self.checker.diagnostics.push(Diagnostic::error(
                                "E309",
                                format!("Pattern {:?} does not match choice '{}'", other, name),
                                arm.pattern.span,
                            ));
                        }
                    }
                }
                self.moved_externals = merged_moved;

                if !has_wildcard {
                    let missing: Vec<&str> = choice
                        .variants
                        .iter()
                        .filter(|v| !covered.contains(&v.name))
                        .map(|v| v.name.as_str())
                        .collect();
                    if !missing.is_empty() {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E310",
                            format!(
                                "Non-exhaustive match on choice '{}'; missing variant(s): {}",
                                name,
                                missing.join(", ")
                            ),
                            span,
                        ));
                    }
                }

                Some(CheckedStmtKind::MatchChoice {
                    subject: checked_subject,
                    module_id,
                    choice_name: name,
                    arms: checked_arms,
                })
            }
            Type::Optional(inner_ty) => {
                let mut some_arm = None;
                let mut none_arm = None;
                let mut wildcard_arm = None;
                let saved_moved = self.moved_externals.clone();
                let mut merged_moved = saved_moved.clone();
                for arm in arms {
                    self.moved_externals = saved_moved.clone();
                    match &arm.pattern.kind {
                        PatternKind::Some(b) => {
                            self.push_scope();
                            self.define_local(b.clone(), (*inner_ty).clone(), false);
                            let body = self.check_block_inner(&arm.body);
                            self.pop_scope();
                            if !block_always_returns(&body) {
                                merged_moved.extend(self.moved_externals.clone());
                            }
                            some_arm = Some((b.clone(), body));
                        }
                        PatternKind::None => {
                            let body = self.check_block(&arm.body);
                            if !block_always_returns(&body) {
                                merged_moved.extend(self.moved_externals.clone());
                            }
                            none_arm = Some(body);
                        }
                        PatternKind::Wildcard => {
                            let body = self.check_block(&arm.body);
                            if !block_always_returns(&body) {
                                merged_moved.extend(self.moved_externals.clone());
                            }
                            wildcard_arm = Some(body);
                        }
                        _ => {
                            self.checker.diagnostics.push(Diagnostic::error(
                                "E309",
                                "Expected 'when some(x)', 'when none', or 'when otherwise' for Optional match",
                                arm.pattern.span,
                            ));
                        }
                    }
                }
                self.moved_externals = merged_moved;
                if wildcard_arm.is_none() && (some_arm.is_none() || none_arm.is_none()) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E310",
                        "Non-exhaustive match on Optional (must handle both 'some' and 'none')",
                        span,
                    ));
                }
                Some(CheckedStmtKind::MatchOptional {
                    subject: checked_subject,
                    inner_ty: *inner_ty,
                    some_arm,
                    none_arm,
                    wildcard_arm,
                })
            }
            Type::Result(ok_ty, err_ty) => {
                let mut ok_arm = None;
                let mut err_arm = None;
                let mut wildcard_arm = None;
                let saved_moved = self.moved_externals.clone();
                let mut merged_moved = saved_moved.clone();
                for arm in arms {
                    self.moved_externals = saved_moved.clone();
                    match &arm.pattern.kind {
                        PatternKind::Ok(b) => {
                            self.push_scope();
                            self.define_local(b.clone(), (*ok_ty).clone(), false);
                            let body = self.check_block_inner(&arm.body);
                            self.pop_scope();
                            if !block_always_returns(&body) {
                                merged_moved.extend(self.moved_externals.clone());
                            }
                            ok_arm = Some((b.clone(), body));
                        }
                        PatternKind::Error(b) => {
                            self.push_scope();
                            self.define_local(b.clone(), (*err_ty).clone(), false);
                            let body = self.check_block_inner(&arm.body);
                            self.pop_scope();
                            if !block_always_returns(&body) {
                                merged_moved.extend(self.moved_externals.clone());
                            }
                            err_arm = Some((b.clone(), body));
                        }
                        PatternKind::Wildcard => {
                            let body = self.check_block(&arm.body);
                            if !block_always_returns(&body) {
                                merged_moved.extend(self.moved_externals.clone());
                            }
                            wildcard_arm = Some(body);
                        }
                        _ => {
                            self.checker.diagnostics.push(Diagnostic::error(
                                "E309",
                                "Expected 'when ok(v)', 'when error(e)', or 'when otherwise' for Result match",
                                arm.pattern.span,
                            ));
                        }
                    }
                }
                self.moved_externals = merged_moved;
                if wildcard_arm.is_none() && (ok_arm.is_none() || err_arm.is_none()) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E310",
                        "Non-exhaustive match on Result (must handle both 'ok' and 'error')",
                        span,
                    ));
                }
                Some(CheckedStmtKind::MatchResult {
                    subject: checked_subject,
                    ok_ty: *ok_ty,
                    err_ty: *err_ty,
                    ok_arm,
                    err_arm,
                    wildcard_arm,
                })
            }
            other => {
                self.checker.diagnostics.push(Diagnostic::error(
                    "E311",
                    format!(
                        "Cannot 'match' on type '{}' (only choice, Optional, and Result types support match)",
                        other
                    ),
                    subject.span,
                ));
                None
            }
        }
    }

    fn check_expr(&mut self, expr: &Expr, expected: Option<&Type>) -> CheckedExpr {
        let span = expr.span;
        match &expr.kind {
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
                                        "Cannot interpolate value of type '{}' into Text (expected Text, Whole, Decimal, or Flag)",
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
                    let Some((_, expected_fty)) = rec.fields.iter().find(|(n, _)| n == fname)
                    else {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E308",
                            format!("Type '{}' has no field named '{}'", rec_name, fname),
                            *fspan,
                        ));
                        continue;
                    };
                    let mut cexpr = self.check_expr(fexpr, Some(expected_fty));
                    if !types_compatible(expected_fty, &cexpr.ty) {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "Field '{}.{}' expects '{}', found '{}'",
                                rec_name, fname, expected_fty, cexpr.ty
                            ),
                            fexpr.span,
                        ));
                    } else {
                        patch_expr_type(&mut cexpr, expected_fty);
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
                CheckedExpr {
                    kind: CheckedExprKind::RecordLit {
                        module_id,
                        name: rec_name.clone(),
                        fields: ordered_fields,
                    },
                    ty: Type::Record {
                        module_id,
                        name: rec_name,
                    },
                    span,
                }
            }
            ExprKind::RecordUpdate { base, updates } => {
                let checked_base = self.check_expr(base, expected);
                let Type::Record { module_id, name } = checked_base.ty.clone() else {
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
                let mut checked_updates = Vec::new();
                for (fname, fexpr, fspan) in updates {
                    let Some((_, expected_fty)) = rec.fields.iter().find(|(n, _)| n == fname)
                    else {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E308",
                            format!("Type '{}' has no field named '{}'", name, fname),
                            *fspan,
                        ));
                        continue;
                    };
                    let mut cexpr = self.check_expr(fexpr, Some(expected_fty));
                    if !types_compatible(expected_fty, &cexpr.ty) {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E303",
                            format!(
                                "Field '{}.{}' expects '{}', found '{}'",
                                name, fname, expected_fty, cexpr.ty
                            ),
                            fexpr.span,
                        ));
                    } else {
                        patch_expr_type(&mut cexpr, expected_fty);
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
                    ty: Type::Record { module_id, name },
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
                            ty: Type::Choice { module_id, name },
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
                    return CheckedExpr {
                        kind: CheckedExprKind::ChoiceUnit {
                            module_id,
                            choice_name: name.clone(),
                            variant_name: field.clone(),
                        },
                        ty: Type::Choice { module_id, name },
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
                    Type::Record { module_id, name } => {
                        let rec = self
                            .checker
                            .lookup_record(module_id, &name)
                            .expect("record exists")
                            .clone();
                        let fty = if let Some((_, ty)) = rec.fields.iter().find(|(n, _)| n == field)
                        {
                            ty.clone()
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
                    Type::External { module_id, name } => {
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
                    other => {
                        self.checker.diagnostics.push(Diagnostic::error(
                            "E308",
                            format!("Cannot access field '{}' on type '{}'", field, other),
                            span,
                        ));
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
            ExprKind::MethodCall {
                receiver,
                method,
                args,
            } => {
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
                            ty: Type::Choice { module_id, name },
                            span,
                        };
                    };
                    let checked_vals = self.check_arg_list(
                        &format!("{}.{}", name, method),
                        &variant.fields,
                        args,
                        span,
                    );
                    let checked_args: Vec<(String, CheckedExpr)> = variant
                        .fields
                        .iter()
                        .zip(checked_vals)
                        .map(|((fname, _), val)| (fname.clone(), val))
                        .collect();
                    return CheckedExpr {
                        kind: CheckedExprKind::ChoiceConstruct {
                            module_id,
                            choice_name: name.clone(),
                            variant_name: method.clone(),
                            args: checked_args,
                        },
                        ty: Type::Choice { module_id, name },
                        span,
                    };
                }

                self.check_method_or_combinator_call(receiver, method, args, expected, span)
            }
            ExprKind::Await(inner) => {
                if !self.in_async {
                    self.checker.diagnostics.push(
                        Diagnostic::error(
                            "E319",
                            "'await' can only be used inside an 'async' function or method",
                            span,
                        )
                        .with_hint("Mark the enclosing function or method with 'async'"),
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
                            format!("'await' expects a Future from an async call, found '{}'", other),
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
            ExprKind::Call { callee, args } => self.check_call_expr(callee, args, expected, span),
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
                                format!("'not' requires 'Flag', found '{}'", c.ty),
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
                                format!("Unary '-' requires 'Whole' or 'Decimal', found '{}'", c.ty),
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
            ExprKind::OrFail(inner) => {
                let checked = self.check_expr(inner, None);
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
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("'or fail' requires a Result expression, found '{}'", checked.ty),
                        inner.span,
                    ));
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
                        // Record partial Result(_, err_ty) for lambda return inference.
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
                                    "'or fail' can only be used inside a function returning Result or a generator emitting Result, found '{}'",
                                    other
                                ),
                                span,
                            )
                            .with_hint("Declare 'returning ... or fails with ...' or 'emitting ... or fails with ...'"),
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
                            "'length of' requires Text, List, or Map, found '{}'",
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
            ExprKind::ItemAt { index, list } => {
                let idx = self.check_expr(index, Some(&Type::Whole));
                if idx.ty != Type::Whole && idx.ty != Type::Unknown {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("List index must be 'Whole', found '{}'", idx.ty),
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
                let cond = self.check_expr(condition, Some(&Type::Flag));
                if cond.ty != Type::Flag && cond.ty != Type::Unknown {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("Condition in 'if' expression must be 'Flag', found '{}'", cond.ty),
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

    fn check_method_or_combinator_call(
        &mut self,
        receiver: &Expr,
        method: &str,
        args: &[CallArg],
        expected: Option<&Type>,
        span: Span,
    ) -> CheckedExpr {
        let recv = self.check_expr(receiver, None);
        if let Type::Class {
            module_id,
            name: class_name,
        } = recv.ty.clone()
        {
            if let Some(cls) = self.checker.lookup_class(module_id, &class_name).cloned()
                && let Some(msig) = cls.methods.get(method)
            {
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
        if let Type::External { module_id, name } = recv.ty.clone() {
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
            (Type::Result(ok_ty, err_ty), "and_then") => {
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
                                        "'.and_then' callback must return Result of U or '{}', found '{}'",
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
                                "'.and_then' expects function({}) returning Result of U or {}, found '{}'",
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
            (Type::Result(ok_ty, err_ty), "map_error") => {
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
                                "'.map_error' expects function({}) returning F, found '{}'",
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
            (Type::Result(ok_ty, err_ty), "or_else") => {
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
                                        "'.or_else' callback must return Result of {} or F, found '{}'",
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
                                "'.or_else' expects function({}) returning Result of {} or F, found '{}'",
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
            (Type::Result(ok_ty, _), "unwrap_or") => {
                let mut fb = self.check_expr(arg, Some(&ok_ty));
                if !types_compatible(&ok_ty, &fb.ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("'.unwrap_or' expects '{}', found '{}'", ok_ty, fb.ty),
                        arg.span,
                    ));
                } else {
                    patch_expr_type(&mut fb, &ok_ty);
                }
                CheckedExpr {
                    kind: CheckedExprKind::Combinator {
                        receiver: Box::new(recv),
                        kind: CombinatorKind::ResultUnwrapOr,
                        arg: Box::new(fb),
                    },
                    ty: *ok_ty,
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
                                "'.map' on Optional expects function({}) returning U, found '{}'",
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
            (Type::Optional(inner_ty), "and_then") => {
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
                                        "'.and_then' on Optional must return Optional U, found '{}'",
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
                                "'.and_then' on Optional expects function({}) returning Optional U, found '{}'",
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
            (Type::Optional(inner_ty), "unwrap_or") => {
                let mut fb = self.check_expr(arg, Some(&inner_ty));
                if !types_compatible(&inner_ty, &fb.ty) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("'.unwrap_or' expects '{}', found '{}'", inner_ty, fb.ty),
                        arg.span,
                    ));
                } else {
                    patch_expr_type(&mut fb, &inner_ty);
                }
                CheckedExpr {
                    kind: CheckedExprKind::Combinator {
                        receiver: Box::new(recv),
                        kind: CombinatorKind::OptionUnwrapOr,
                        arg: Box::new(fb),
                    },
                    ty: *inner_ty,
                    span,
                }
            }
            (Type::Optional(inner_ty), "ok_or") => {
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
                self.checker.diagnostics.push(Diagnostic::error(
                    "E314",
                    format!("Type '{}' has no method named '{}'", other, method),
                    span,
                ));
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

    fn check_call_expr(
        &mut self,
        callee: &Expr,
        args: &[CallArg],
        expected: Option<&Type>,
        span: Span,
    ) -> CheckedExpr {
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
                let checked_args = self.check_arg_list(&fref.name, &fref.params, args, span);
                let ret_ty = if fref.is_async && !fref.is_generator {
                    Type::Future(Box::new(fref.ret))
                } else {
                    fref.ret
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
            // External host package callable
            if let Some(ext) = self.checker.scopes[self.mod_idx]
                .external_callables
                .get(name)
                .cloned()
            {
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
                            "'print' expects Text, Whole, Decimal, or Flag, found '{}'",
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
            "to_text" => {
                self.reject_named_args("built-in 'to_text'", args);
                if args.len() != 1 {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E314",
                        format!("'to_text' expects 1 argument, found {}", args.len()),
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
                            "'to_text' expects Text, Whole, Decimal, or Flag, found '{}'",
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
            "parse_whole" => {
                let checked =
                    self.check_arg_list("parse_whole", &[("text".into(), Type::Text)], args, span);
                Some(CheckedExpr {
                    kind: CheckedExprKind::Call {
                        callee: CallTarget::Builtin(BuiltinFunc::ParseWhole),
                        args: checked,
                    },
                    ty: Type::Result(Box::new(Type::Whole), Box::new(Type::Text)),
                    span,
                })
            }
            "parse_decimal" => {
                let checked = self.check_arg_list(
                    "parse_decimal",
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
            "safe_divide" => {
                let checked = self.check_arg_list(
                    "safe_divide",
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
            "keys_of" => {
                self.reject_named_args("built-in 'keys_of'", args);
                if args.len() != 1 {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E314",
                        format!("'keys_of' expects 1 argument, found {}", args.len()),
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
                            format!("'keys_of' expects a Map, found '{}'", other),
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
            "combine" => {
                self.reject_named_args("built-in 'combine'", args);
                if args.len() != 1 {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E314",
                        format!("'combine' expects 1 argument, found {}", args.len()),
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
                                    "'combine' expects a List of Result, found List of '{}'",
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
                            format!("'combine' expects a List of Result, found '{}'", other),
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

        let res_ty = match op {
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Mod => {
                if !matches!(l.ty, Type::Whole | Type::Decimal | Type::Unknown) {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("Arithmetic requires Whole or Decimal, found '{}'", l.ty),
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
                        "Modulo '%' is only supported on Whole numbers",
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
                        format!("Logical operator requires 'Flag', found '{}'", l.ty),
                        left.span,
                    ));
                }
                if r.ty != Type::Flag && r.ty != Type::Unknown {
                    self.checker.diagnostics.push(Diagnostic::error(
                        "E303",
                        format!("Logical operator requires 'Flag', found '{}'", r.ty),
                        right.span,
                    ));
                }
                Type::Flag
            }
        };

        CheckedExpr {
            kind: CheckedExprKind::Binary {
                op,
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
    match &ty.kind {
        TypeExprKind::Named(name) => match name.as_str() {
            "Text" => Type::Text,
            "Whole" => Type::Whole,
            "Decimal" => Type::Decimal,
            "Flag" => Type::Flag,
            "Nothing" => Type::Nothing,
            "ClassRef" => Type::ClassRef,
            other => match scope.types.get(other) {
                Some(ResolvedTypeRef::Alias(t)) => t.clone(),
                Some(ResolvedTypeRef::Record { module_id, name }) => Type::Record {
                    module_id: *module_id,
                    name: name.clone(),
                },
                Some(ResolvedTypeRef::Choice { module_id, name }) => Type::Choice {
                    module_id: *module_id,
                    name: name.clone(),
                },
                Some(ResolvedTypeRef::Class { module_id, name }) => Type::Class {
                    module_id: *module_id,
                    name: name.clone(),
                },
                Some(ResolvedTypeRef::External { module_id, name }) => Type::External {
                    module_id: *module_id,
                    name: name.clone(),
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
        },
        TypeExprKind::List(inner) => {
            Type::List(Box::new(resolve_type_expr(scope, diagnostics, inner)))
        }
        TypeExprKind::Map(k, v) => {
            let rk = resolve_type_expr(scope, diagnostics, k);
            if !matches!(rk, Type::Unknown) && !rk.is_valid_map_key() {
                diagnostics.push(Diagnostic::error(
                    "E302",
                    format!(
                        "Type '{}' cannot be used as a Map key (only Text, Whole, and Flag are supported)",
                        rk
                    ),
                    k.span,
                ));
            }
            let rv = resolve_type_expr(scope, diagnostics, v);
            Type::Map(Box::new(rk), Box::new(rv))
        }
        TypeExprKind::Optional(inner) => {
            Type::Optional(Box::new(resolve_type_expr(scope, diagnostics, inner)))
        }
        TypeExprKind::Result(ok, err) => Type::Result(
            Box::new(resolve_type_expr(scope, diagnostics, ok)),
            Box::new(resolve_type_expr(scope, diagnostics, err)),
        ),
        TypeExprKind::Stream(inner) => {
            Type::Stream(Box::new(resolve_type_expr(scope, diagnostics, inner)))
        }
        TypeExprKind::Function { params, ret } => {
            let ps = params
                .iter()
                .map(|p| resolve_type_expr(scope, diagnostics, p))
                .collect();
            let r = resolve_type_expr(scope, diagnostics, ret);
            Type::Function {
                params: ps,
                ret: Box::new(r),
            }
        }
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
            | CheckedStmtKind::Expr(value) => {
                if let Some(ok_t) = enc_ok {
                    patch_or_fail_in_expr(value, ok_t);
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
            CheckedStmtKind::MatchChoice { arms, .. } => {
                for arm in arms {
                    patch_block_return_type(&mut arm.body, ret_ty);
                }
            }
            CheckedStmtKind::MatchOptional {
                some_arm,
                none_arm,
                wildcard_arm,
                ..
            } => {
                if let Some((_, b)) = some_arm {
                    patch_block_return_type(b, ret_ty);
                }
                if let Some(b) = none_arm {
                    patch_block_return_type(b, ret_ty);
                }
                if let Some(b) = wildcard_arm {
                    patch_block_return_type(b, ret_ty);
                }
            }
            CheckedStmtKind::MatchResult {
                ok_arm,
                err_arm,
                wildcard_arm,
                ..
            } => {
                if let Some((_, b)) = ok_arm {
                    patch_block_return_type(b, ret_ty);
                }
                if let Some((_, b)) = err_arm {
                    patch_block_return_type(b, ret_ty);
                }
                if let Some(b) = wildcard_arm {
                    patch_block_return_type(b, ret_ty);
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
        CheckedExprKind::Call { args, .. } => {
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
        CheckedStmtKind::Return(_) => true,
        CheckedStmtKind::If {
            then_stmts,
            else_stmts: Some(else_stmts),
            ..
        } => block_always_returns(then_stmts) && block_always_returns(else_stmts),
        CheckedStmtKind::MatchChoice { arms, .. } => {
            !arms.is_empty() && arms.iter().all(|a| block_always_returns(&a.body))
        }
        CheckedStmtKind::MatchOptional {
            some_arm,
            none_arm,
            wildcard_arm,
            ..
        } => {
            let s = some_arm
                .as_ref()
                .map(|(_, b)| block_always_returns(b))
                .unwrap_or(true);
            let n = none_arm
                .as_ref()
                .map(|b| block_always_returns(b))
                .unwrap_or(true);
            let w = wildcard_arm
                .as_ref()
                .map(|b| block_always_returns(b))
                .unwrap_or(true);
            s && n && w && (wildcard_arm.is_some() || (some_arm.is_some() && none_arm.is_some()))
        }
        CheckedStmtKind::MatchResult {
            ok_arm,
            err_arm,
            wildcard_arm,
            ..
        } => {
            let o = ok_arm
                .as_ref()
                .map(|(_, b)| block_always_returns(b))
                .unwrap_or(true);
            let e = err_arm
                .as_ref()
                .map(|(_, b)| block_always_returns(b))
                .unwrap_or(true);
            let w = wildcard_arm
                .as_ref()
                .map(|b| block_always_returns(b))
                .unwrap_or(true);
            o && e && w && (wildcard_arm.is_some() || (ok_arm.is_some() && err_arm.is_some()))
        }
        _ => false,
    }
}
