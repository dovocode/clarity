use std::collections::{BTreeMap, BTreeSet};
use std::path::{Component, Path, PathBuf};

use crate::ast::{
    BinaryOp, ExternalCallableKind, StateCheckKind, Target, TsImportStyle, UnaryOp,
};
use crate::codegen::{
    GeneratedFile, GeneratedProject, escape_string_literal, expand_or_patterns, format_float,
    stmts_always_return, to_camel_case,
};
use crate::diagnostics::Span;
use crate::types::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TsEmitMode {
    /// Standard project build into `src/*.ts` (`clarity build` / `clarity check` / `clarity run`).
    ProjectBuild,
    /// In-place Node execution (`clarity transpile --in-place`):
    /// uses `"clarity:runtime"`, real relative `.clarity` module paths, and real relative `.ts`/`.js` paths.
    InPlace { auto_run_main: bool },
}

pub fn runtime_ts_source() -> &'static str {
    RUNTIME_TS
}

/// Emits every Clarity module in `program` as in-place TypeScript keyed by its canonical path on disk.
pub fn generate_in_place_modules(
    program: &CheckedProgram,
    auto_run_main: bool,
) -> Vec<(PathBuf, String)> {
    let mut out = Vec::with_capacity(program.modules.len());
    for (idx, module) in program.modules.iter().enumerate() {
        let is_entry = idx == program.entry_module_index;
        let mut emitter = TsModuleEmitter {
            program,
            module,
            is_entry,
            mode: TsEmitMode::InPlace { auto_run_main },
            in_test: false,
            in_async: false,
            tmp_counter: 0,
            out: String::new(),
            line_spans: BTreeMap::new(),
        };
        emitter.emit_module();
        let mod_key = if let Some(canonical) = &module.node_builtin {
            let short = canonical.strip_prefix("node:").unwrap_or(canonical);
            PathBuf::from(format!("clarity:builtin/{}", short))
        } else {
            module.source_path.clone()
        };
        out.push((mod_key, emitter.out));
    }
    out
}

pub fn generate(program: &CheckedProgram) -> GeneratedProject {
    let mut files = Vec::new();
    files.push(GeneratedFile::plain(
        PathBuf::from("package.json"),
        emit_package_json(program),
    ));
    let needs_decorators = program
        .modules
        .iter()
        .any(|m| !m.classes.is_empty() || !m.external_decorators.is_empty());
    let needs_allow_js = program.local_native_files.iter().any(|f| {
        f.target == Target::TypeScript
            && f.staged_path
                .extension()
                .and_then(|e| e.to_str())
                .is_some_and(|e| matches!(e, "js" | "mjs" | "cjs"))
    });
    let needs_jsx = program.local_native_files.iter().any(|f| {
        f.target == Target::TypeScript
            && f.staged_path
                .extension()
                .and_then(|e| e.to_str())
                .is_some_and(|e| e == "tsx")
    });
    files.push(GeneratedFile::plain(
        PathBuf::from("tsconfig.json"),
        emit_tsconfig_json(needs_decorators, needs_allow_js, needs_jsx),
    ));
    files.push(GeneratedFile::plain(
        PathBuf::from("src/_clarity_runtime.ts"),
        RUNTIME_TS.to_string(),
    ));

    for native in &program.local_native_files {
        if native.target == Target::TypeScript {
            files.push(GeneratedFile::plain(
                native.staged_path.clone(),
                native.content.clone(),
            ));
        }
    }

    for (idx, module) in program.modules.iter().enumerate() {
        let is_entry = idx == program.entry_module_index;
        let module_stem = if is_entry && program.has_main() {
            "main".to_string()
        } else {
            module.name.clone()
        };
        let filename = format!("src/{}.ts", module_stem);
        let mut emitter = TsModuleEmitter {
            program,
            module,
            is_entry,
            mode: TsEmitMode::ProjectBuild,
            in_test: false,
            in_async: false,
            tmp_counter: 0,
            out: String::new(),
            line_spans: BTreeMap::new(),
        };
        emitter.emit_module();
        files.push(GeneratedFile {
            relative_path: PathBuf::from(filename),
            content: emitter.out,
            line_spans: emitter.line_spans,
        });

        if !module.tests.is_empty() {
            let mut test_emitter = TsModuleEmitter {
                program,
                module,
                is_entry,
                mode: TsEmitMode::ProjectBuild,
                in_test: true,
                in_async: false,
                tmp_counter: 0,
                out: String::new(),
                line_spans: BTreeMap::new(),
            };
            test_emitter.emit_test_module(&module_stem);
            files.push(GeneratedFile {
                relative_path: PathBuf::from(format!("src/{}.test.ts", module_stem)),
                content: test_emitter.out,
                line_spans: test_emitter.line_spans,
            });
        }
    }

    GeneratedProject {
        target: Target::TypeScript,
        files,
    }
}

fn emit_package_json(program: &CheckedProgram) -> String {
    let mut deps: BTreeMap<String, String> = program.config.ts_dependencies.clone();
    let mut dev_deps: BTreeMap<String, String> = BTreeMap::new();
    dev_deps.insert("@types/node".to_string(), "^22.0.0".to_string());
    dev_deps.insert("typescript".to_string(), "^5.8.0".to_string());
    for (name, ver) in &program.config.ts_dev_dependencies {
        dev_deps.insert(name.clone(), ver.clone());
    }
    for module in &program.modules {
        for pkg in &module.external_packages {
            if pkg.target == Target::TypeScript && !pkg.is_local_native {
                if !pkg.package.starts_with("node:")
                    && let Some(ver) = &pkg.version
                {
                    deps.entry(pkg.package.clone())
                        .or_insert_with(|| ver.clone());
                }
                if let Some((types_pkg, types_ver)) = &pkg.ts_types_package {
                    dev_deps
                        .entry(types_pkg.clone())
                        .or_insert_with(|| types_ver.clone());
                }
            }
        }
    }

    let mut out = String::new();
    out.push_str("{\n");
    out.push_str(&format!(
        "  \"name\": {},\n",
        escape_string_literal(&program.config.ts_package_name)
    ));
    out.push_str(&format!(
        "  \"version\": {},\n",
        escape_string_literal(&program.config.version)
    ));
    out.push_str("  \"private\": true,\n");
    out.push_str("  \"type\": \"module\",\n");
    let has_tests = program.modules.iter().any(|m| !m.tests.is_empty());
    out.push_str("  \"scripts\": {\n");
    out.push_str("    \"build\": \"tsc\",\n");
    if has_tests {
        out.push_str("    \"test\": \"tsc && node --test dist/*.test.js\",\n");
    }
    if program.has_main() {
        out.push_str("    \"start\": \"node dist/main.js\"\n");
    } else {
        out.push_str(&format!(
            "    \"start\": \"node dist/{}.js\"\n",
            program.modules[program.entry_module_index].name
        ));
    }
    out.push_str("  },\n");
    if deps.is_empty() {
        out.push_str("  \"dependencies\": {},\n");
    } else {
        out.push_str("  \"dependencies\": {\n");
        for (idx, (name, ver)) in deps.iter().enumerate() {
            let comma = if idx + 1 < deps.len() { "," } else { "" };
            out.push_str(&format!(
                "    {}: {}{}\n",
                escape_string_literal(name),
                escape_string_literal(ver),
                comma
            ));
        }
        out.push_str("  },\n");
    }
    out.push_str("  \"devDependencies\": {\n");
    for (idx, (name, ver)) in dev_deps.iter().enumerate() {
        let comma = if idx + 1 < dev_deps.len() { "," } else { "" };
        out.push_str(&format!(
            "    {}: {}{}\n",
            escape_string_literal(name),
            escape_string_literal(ver),
            comma
        ));
    }
    out.push_str("  }\n");
    out.push_str("}\n");
    out
}

fn emit_tsconfig_json(needs_decorators: bool, needs_allow_js: bool, needs_jsx: bool) -> String {
    let dec_opts = if needs_decorators {
        "\n    \"experimentalDecorators\": true,\n    \"emitDecoratorMetadata\": true,"
    } else {
        ""
    };
    let js_opts = if needs_allow_js {
        "\n    \"allowJs\": true,"
    } else {
        ""
    };
    let jsx_opts = if needs_jsx {
        "\n    \"jsx\": \"react-jsx\","
    } else {
        ""
    };
    let mut includes = vec!["\"src/**/*.ts\""];
    if needs_jsx {
        includes.push("\"src/**/*.tsx\"");
    }
    if needs_allow_js {
        includes.push("\"src/**/*.js\"");
        includes.push("\"src/**/*.mjs\"");
        includes.push("\"src/**/*.cjs\"");
    }
    let include_list = includes.join(", ");
    format!(
        r#"{{
  "compilerOptions": {{
    "target": "ES2022",
    "module": "NodeNext",
    "moduleResolution": "NodeNext",
    "outDir": "dist",
    "rootDir": "src",
    "strict": true,
    "noImplicitReturns": true,
    "noFallthroughCasesInSwitch": true,{dec_opts}{js_opts}{jsx_opts}
    "esModuleInterop": true,
    "skipLibCheck": true,
    "forceConsistentCasingInFileNames": true
  }},
  "include": [{include_list}]
}}
"#
    )
}

const RUNTIME_TS: &str = r#"export class Ok<T, E> {
  readonly value: T;

  constructor(value: T) {
    this.value = value;
  }

  isOk(): this is Ok<T, E> {
    return true;
  }

  isErr(): this is Err<T, E> {
    return false;
  }

  map<U>(fn: (value: T) => U): Result<U, E> {
    return ok(fn(this.value));
  }

  andThen<U, F>(fn: (value: T) => Result<U, F>): Result<U, E | F> {
    return fn(this.value);
  }

  mapErr<F>(_fn: (error: E) => F): Result<T, F> {
    return ok(this.value);
  }

  orElse<U, F>(_fn: (error: E) => Result<U, F>): Result<T | U, F> {
    return ok(this.value);
  }

  unwrapOr<U>(_fallback: U): T {
    return this.value;
  }

  match<U>(onOk: (value: T) => U, _onErr: (error: E) => U): U {
    return onOk(this.value);
  }
}

export class Err<T, E> {
  readonly error: E;

  constructor(error: E) {
    this.error = error;
  }

  isOk(): this is Ok<T, E> {
    return false;
  }

  isErr(): this is Err<T, E> {
    return true;
  }

  map<U>(_fn: (value: T) => U): Result<U, E> {
    return err(this.error);
  }

  andThen<U, F>(_fn: (value: T) => Result<U, F>): Result<U, E | F> {
    return err(this.error);
  }

  mapErr<F>(fn: (error: E) => F): Result<T, F> {
    return err(fn(this.error));
  }

  orElse<U, F>(fn: (error: E) => Result<U, F>): Result<T | U, F> {
    return fn(this.error);
  }

  unwrapOr<U>(fallback: U): U {
    return fallback;
  }

  match<U>(_onOk: (value: T) => U, onErr: (error: E) => U): U {
    return onErr(this.error);
  }
}

export type Result<T, E> = Ok<T, E> | Err<T, E>;

export const Result = {
  combine<T, E>(items: readonly Result<T, E>[]): Result<T[], E> {
    const values: T[] = [];
    for (const item of items) {
      if (item.isErr()) {
        return err(item.error);
      }
      values.push(item.value);
    }
    return ok(values);
  },
};

export function ok<T, E = never>(value: T): Ok<T, E> {
  return new Ok<T, E>(value);
}

export function err<T = never, E = never>(error: E): Err<T, E> {
  return new Err<T, E>(error);
}

export function fromThrowable<Args extends readonly unknown[], R, E>(
  fn: (...args: Args) => R,
  onError: (cause: unknown) => E,
): (...args: Args) => Result<R, E> {
  return (...args: Args): Result<R, E> => {
    try {
      return ok(fn(...args));
    } catch (cause) {
      return err(onError(cause));
    }
  };
}

export type ClarityOption<T> =
  | { readonly some: true; readonly value: T }
  | { readonly some: false };

export function claritySome<T>(value: T): ClarityOption<T> {
  return { some: true, value };
}

export function clarityNone<T = never>(): ClarityOption<T> {
  return { some: false };
}

export function clarityOptionMap<T, U>(
  opt: ClarityOption<T>,
  fn: (value: T) => U,
): ClarityOption<U> {
  return opt.some ? claritySome(fn(opt.value)) : clarityNone();
}

export function clarityOptionAndThen<T, U>(
  opt: ClarityOption<T>,
  fn: (value: T) => ClarityOption<U>,
): ClarityOption<U> {
  return opt.some ? fn(opt.value) : clarityNone();
}

export function clarityOptionUnwrapOr<T>(opt: ClarityOption<T>, fallback: T): T {
  return opt.some ? opt.value : fallback;
}

export function clarityOptionOkOr<T, E>(opt: ClarityOption<T>, errorValue: E): Result<T, E> {
  return opt.some ? ok(opt.value) : err(errorValue);
}

export function clarityIntDiv(a: number, b: number): number {
  return Math.trunc(a / b);
}

export function claritySafeDivide(a: number, b: number): Result<number, string> {
  if (b === 0) {
    return err("Division by zero");
  }
  return ok(Math.trunc(a / b));
}

export function clarityParseWhole(text: string): Result<number, string> {
  const trimmed = text.trim();
  if (!/^-?\d+$/.test(trimmed)) {
    return err(`Invalid whole number: ${text}`);
  }
  const parsed = Number.parseInt(trimmed, 10);
  if (!Number.isSafeInteger(parsed)) {
    return err(`Whole number out of range: ${text}`);
  }
  return ok(parsed);
}

export function clarityParseDecimal(text: string): Result<number, string> {
  const trimmed = text.trim();
  if (trimmed.length === 0) {
    return err(`Invalid decimal number: ${text}`);
  }
  const parsed = Number(trimmed);
  if (!Number.isFinite(parsed)) {
    return err(`Invalid decimal number: ${text}`);
  }
  return ok(parsed);
}

export function clarityItemAt<T>(list: readonly T[], index: number): ClarityOption<T> {
  if (!Number.isInteger(index) || index < 0 || index >= list.length) {
    return clarityNone();
  }
  return claritySome(list[index] as T);
}

export function clarityValueAt<K, V>(map: ReadonlyMap<K, V>, key: K): ClarityOption<V> {
  return map.has(key) ? claritySome(map.get(key) as V) : clarityNone();
}

export function clarityTextLength(text: string): number {
  return Array.from(text).length;
}

export function clarityContainsList<T>(list: readonly T[], item: T): boolean {
  return list.some((entry) => clarityEquals(entry, item));
}

export function clarityKeysOf<K, V>(map: ReadonlyMap<K, V>): K[] {
  const keys = Array.from(map.keys());
  keys.sort((a, b) => {
    if (typeof a === "number" && typeof b === "number") {
      return a - b;
    }
    if (typeof a === "boolean" && typeof b === "boolean") {
      return Number(a) - Number(b);
    }
    const sa = String(a);
    const sb = String(b);
    return sa < sb ? -1 : sa > sb ? 1 : 0;
  });
  return keys;
}

export function clarityCloneList<T>(list: readonly T[]): T[] {
  return [...list];
}

export function clarityCloneMap<K, V>(map: ReadonlyMap<K, V>): Map<K, V> {
  return new Map(map);
}

export function clarityEquals(a: unknown, b: unknown): boolean {
  if (Object.is(a, b)) {
    return true;
  }
  if (typeof a !== "object" || typeof b !== "object" || a === null || b === null) {
    return false;
  }
  if (Array.isArray(a) && Array.isArray(b)) {
    if (a.length !== b.length) return false;
    return a.every((v, i) => clarityEquals(v, b[i]));
  }
  if (a instanceof Map && b instanceof Map) {
    if (a.size !== b.size) return false;
    for (const [k, v] of a.entries()) {
      if (!b.has(k) || !clarityEquals(v, b.get(k))) return false;
    }
    return true;
  }
  const ka = Object.keys(a as Record<string, unknown>);
  const kb = Object.keys(b as Record<string, unknown>);
  if (ka.length !== kb.length) return false;
  for (const k of ka) {
    if (!Object.prototype.hasOwnProperty.call(b, k)) return false;
    if (
      !clarityEquals(
        (a as Record<string, unknown>)[k],
        (b as Record<string, unknown>)[k],
      )
    ) {
      return false;
    }
  }
  return true;
}

export function clarityFormatError(cause: unknown): string {
  return cause instanceof Error ? cause.message : String(cause);
}

type ClarityCallable<A extends readonly unknown[], R> = (...args: A) => R;

export function clarityResolveDefault<A extends readonly unknown[], R>(
  mod: ClarityCallable<A, R> | { default: ClarityCallable<A, R> },
): ClarityCallable<A, R> {
  return typeof mod === "function" ? mod : mod.default;
}
"#;

struct TsModuleEmitter<'a> {
    program: &'a CheckedProgram,
    module: &'a CheckedModule,
    is_entry: bool,
    mode: TsEmitMode,
    in_test: bool,
    in_async: bool,
    tmp_counter: usize,
    out: String,
    line_spans: BTreeMap<usize, Span>,
}

impl<'a> TsModuleEmitter<'a> {
    fn is_in_place(&self) -> bool {
        matches!(self.mode, TsEmitMode::InPlace { .. })
    }

    fn resolve_pkg_specifier(&self, pkg: &str) -> String {
        if self.is_in_place()
            && let Some(target_path) = self.module.in_place_native_paths.get(pkg)
        {
            let from_dir = self
                .module
                .source_path
                .parent()
                .unwrap_or_else(|| Path::new("."));
            return relative_import_specifier(from_dir, target_path);
        }
        pkg.to_string()
    }

    fn resolve_local_fn_name<'b>(&'b self, module_id: usize, name: &'b str) -> &'b str {
        if module_id != self.module.id {
            if let Some(imp) = self.module.local_imports.iter().find(|imp| {
                imp.source_module_id == module_id
                    && imp.kind == ImportedSymbolKind::Function
                    && imp.symbol_name == name
            }) {
                return imp.local_name.as_str();
            }
        }
        name
    }

    fn resolve_clarity_module_specifier(&self, src_mod: &CheckedModule) -> String {
        if self.is_in_place() {
            if let Some(canonical) = &src_mod.node_builtin {
                let short = canonical.strip_prefix("node:").unwrap_or(canonical);
                return format!("clarity:builtin/{}", short);
            }
            let from_dir = self
                .module
                .source_path
                .parent()
                .unwrap_or_else(|| Path::new("."));
            return relative_import_specifier(from_dir, &src_mod.source_path);
        }
        format!("./{}.js", src_mod.name)
    }
    fn mark_span(&mut self, span: Span) {
        let line = self.out.bytes().filter(|&b| b == b'\n').count() + 1;
        self.line_spans.entry(line).or_insert(span);
    }

    fn fresh_tmp(&mut self, prefix: &str) -> String {
        self.tmp_counter += 1;
        format!("__{}_{}", prefix, self.tmp_counter)
    }

    fn emit_module(&mut self) {
        if let Some(canonical) = &self.module.node_builtin {
            self.out.push_str(&crate::node_compat::emit_ts_node_builtin(
                canonical,
                self.is_in_place(),
            ));
            return;
        }
        if let Some(wasm) = &self.module.wasm_artifact {
            self.out
                .push_str(&crate::wasm_bridge::emit_ts_wasm_module(wasm, self.is_in_place()));
            return;
        }
        if let Some(native) = &self.module.native_bridge {
            self.out.push_str(&crate::native_bridge::emit_ts_native_bridge_module(
                native,
                self.is_in_place(),
            ));
            return;
        }
        for pkg in &self.module.external_packages {
            if pkg.target == Target::TypeScript && pkg.side_effect {
                let spec = self.resolve_pkg_specifier(&pkg.package);
                self.out.push_str(&format!(
                    "import {};\n",
                    escape_string_literal(&spec)
                ));
            }
        }
        let runtime_spec = if self.is_in_place() {
            "clarity:runtime"
        } else {
            "./_clarity_runtime.js"
        };
        self.out.push_str(&format!(
            "import {{\n  ok,\n  err,\n  Result,\n  fromThrowable,\n  type ClarityOption,\n  claritySome,\n  clarityNone,\n  clarityOptionMap,\n  clarityOptionAndThen,\n  clarityOptionUnwrapOr,\n  clarityOptionOkOr,\n  clarityIntDiv,\n  claritySafeDivide,\n  clarityParseWhole,\n  clarityParseDecimal,\n  clarityItemAt,\n  clarityValueAt,\n  clarityTextLength,\n  clarityContainsList,\n  clarityKeysOf,\n  clarityCloneList,\n  clarityCloneMap,\n  clarityEquals,\n  clarityFormatError,\n  clarityResolveDefault,\n}} from {};\n",
            escape_string_literal(runtime_spec)
        ));

        // Local Clarity module imports grouped by source module, plus transitive types referenced in type annotations.
        let mut by_src: BTreeMap<usize, Vec<(String, String, bool)>> = BTreeMap::new();
        let mut already_imported: BTreeSet<(usize, String)> = BTreeSet::new();
        for imp in &self.module.local_imports {
            if imp.kind != ImportedSymbolKind::TypeAlias {
                let is_type = matches!(
                    imp.kind,
                    ImportedSymbolKind::Record
                        | ImportedSymbolKind::Choice
                        | ImportedSymbolKind::Capability
                );
                already_imported.insert((imp.source_module_id, imp.symbol_name.clone()));
                by_src.entry(imp.source_module_id).or_default().push((
                    imp.symbol_name.clone(),
                    imp.local_name.clone(),
                    is_type,
                ));
            }
        }
        let mut transitive_types: BTreeMap<usize, BTreeSet<String>> = BTreeMap::new();
        collect_module_external_local_types(self.module, &mut transitive_types);
        for (src_id, names) in transitive_types {
            for name in names {
                if !already_imported.contains(&(src_id, name.clone())) {
                    already_imported.insert((src_id, name.clone()));
                    by_src
                        .entry(src_id)
                        .or_default()
                        .push((name.clone(), name, true));
                }
            }
        }
        for (src_id, imps) in by_src {
            let src_mod = &self.program.modules[src_id];
            let mut specifiers = Vec::new();
            for (sym_raw, local_raw, is_type) in imps {
                let sym = ts_ident(&sym_raw);
                let local = ts_ident(&local_raw);
                let prefix = if is_type { "type " } else { "" };
                if sym == local {
                    specifiers.push(format!("{}{}", prefix, sym));
                } else {
                    specifiers.push(format!("{}{} as {}", prefix, sym, local));
                }
            }
            if !specifiers.is_empty() {
                let mod_spec = self.resolve_clarity_module_specifier(src_mod);
                self.out.push_str(&format!(
                    "import {{ {} }} from {};\n",
                    specifiers.join(", "),
                    escape_string_literal(&mod_spec)
                ));
            }
        }

        let export_for_tests =
            !self.module.tests.is_empty() && matches!(self.mode, TsEmitMode::ProjectBuild);
        if export_for_tests && self.is_entry && self.program.has_main() {
            self.out.push_str(
                "import { pathToFileURL as __clarityPathToFileUrl } from \"node:url\";\n",
            );
            self.out.push_str(
                "import { resolve as __clarityResolvePath } from \"node:path\";\n",
            );
        }

        // External TypeScript package imports.
        self.emit_external_imports_and_wrappers();

        // Type aliases (including generic aliases & template literal types)
        for alias in &self.module.type_aliases {
            self.out.push('\n');
            let kw = if alias.public || export_for_tests {
                "export type"
            } else {
                "type"
            };
            let tparams = format_ts_type_params(&alias.type_params);
            self.out.push_str(&format!(
                "{} {}{} = {};\n",
                kw,
                ts_ident(&alias.name),
                tparams,
                self.ts_type(&alias.target)
            ));
        }

        // Records
        for rec in &self.module.records {
            self.out.push('\n');
            let kw = if rec.public || export_for_tests {
                "export interface"
            } else {
                "interface"
            };
            let tparams = format_ts_type_params(&rec.type_params);
            self.out.push_str(&format!(
                "{} {}{} {{\n",
                kw,
                ts_ident(&rec.name),
                tparams
            ));
            for (fname, fty) in &rec.fields {
                self.out.push_str(&format!(
                    "  readonly {}: {};\n",
                    ts_ident(fname),
                    self.ts_type(fty)
                ));
            }
            self.out.push_str("}\n");
        }

        // Choices (discriminated unions)
        for ch in &self.module.choices {
            self.out.push('\n');
            let kw = if ch.public || export_for_tests {
                "export type"
            } else {
                "type"
            };
            let tparams = format_ts_type_params(&ch.type_params);
            self.out.push_str(&format!(
                "{} {}{} =\n",
                kw,
                ts_ident(&ch.name),
                tparams
            ));
            for (idx, var) in ch.variants.iter().enumerate() {
                let mut fields = vec![format!("readonly kind: {}", escape_string_literal(&var.name))];
                for (fname, fty) in &var.fields {
                    fields.push(format!(
                        "readonly {}: {}",
                        ts_ident(fname),
                        self.ts_type(fty)
                    ));
                }
                let term = if idx + 1 == ch.variants.len() { ";" } else { "" };
                self.out
                    .push_str(&format!("  | {{ {} }}{}\n", fields.join("; "), term));
            }
        }

        // Classes (with optional decorators and constructor dependency injection)
        for cls in &self.module.classes {
            self.out.push('\n');
            for dec in &cls.decorators {
                self.mark_span(dec.span);
                let d = self.emit_decorator(dec);
                self.out.push_str(&format!("{}\n", d));
            }
            self.mark_span(cls.span);
            let kw = if cls.public || export_for_tests {
                "export class"
            } else {
                "class"
            };
            let tparams = format_ts_type_params(&cls.type_params);
            self.out
                .push_str(&format!("{} {}{} {{\n", kw, ts_ident(&cls.name), tparams));
            if !cls.injected_fields.is_empty() {
                if let Some(first_f) = cls.injected_fields.first() {
                    self.mark_span(first_f.span);
                }
                let has_field_decorators = cls.injected_fields.iter().any(|f| !f.decorators.is_empty());
                if self.is_in_place() && !has_field_decorators {
                    let mut ctor_params = Vec::new();
                    for f in &cls.injected_fields {
                        let fname = ts_ident(&f.name);
                        let fty = self.ts_type(&f.ty);
                        self.out.push_str(&format!("  private readonly {}: {};\n", fname, fty));
                        ctor_params.push(format!("{}: {}", fname, fty));
                    }
                    self.out.push_str(&format!("  constructor({}) {{\n", ctor_params.join(", ")));
                    for f in &cls.injected_fields {
                        let fname = ts_ident(&f.name);
                        self.out.push_str(&format!("    this.{} = {};\n", fname, fname));
                    }
                    self.out.push_str("  }\n");
                } else {
                    let mut ctor_params = Vec::new();
                    for f in &cls.injected_fields {
                        let decs: Vec<String> = f.decorators.iter().map(|d| self.emit_decorator(d)).collect();
                        let dec_prefix = if decs.is_empty() {
                            String::new()
                        } else {
                            format!("{} ", decs.join(" "))
                        };
                        ctor_params.push(format!(
                            "{}private readonly {}: {}",
                            dec_prefix,
                            ts_ident(&f.name),
                            self.ts_type(&f.ty)
                        ));
                    }
                    self.out.push_str(&format!(
                        "  constructor({}) {{}}\n",
                        ctor_params.join(", ")
                    ));
                }
            }
            for meth in &cls.methods {
                self.out.push('\n');
                for dec in &meth.decorators {
                    self.mark_span(dec.span);
                    let d = self.emit_decorator(dec);
                    self.out.push_str(&format!("  {}\n", d));
                }
                self.mark_span(meth.span);
                let vis_kw = if meth.public { "" } else { "private " };
                let async_kw = if meth.is_async { "async " } else { "" };
                let gen_star = if meth.is_generator { "*" } else { "" };
                let params = meth
                    .params
                    .iter()
                    .map(|p| {
                        let decs: Vec<String> =
                            p.decorators.iter().map(|d| self.emit_decorator(d)).collect();
                        let dec_prefix = if decs.is_empty() {
                            String::new()
                        } else {
                            format!("{} ", decs.join(" "))
                        };
                        format!("{}{}: {}", dec_prefix, ts_ident(&p.name), self.ts_type(&p.ty))
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                let ret_ts = if meth.is_generator {
                    let item_ty = match &meth.return_type {
                        Type::Stream(t) => t.as_ref(),
                        other => other,
                    };
                    format!("AsyncGenerator<{}, void, void>", self.ts_type(item_ty))
                } else if meth.is_async {
                    format!("Promise<{}>", self.ts_type(&meth.return_type))
                } else {
                    self.ts_type(&meth.return_type)
                };
                self.out.push_str(&format!(
                    "  {}{}{}{}({}): {} {{\n",
                    vis_kw,
                    async_kw,
                    gen_star,
                    ts_ident(&meth.name),
                    params,
                    ret_ts
                ));
                self.emit_stmts(&meth.body, 2);
                self.out.push_str("  }\n");
            }
            self.out.push_str("}\n");
        }

        // Declarative verified state-machine models
        for model in &self.module.models {
            self.out.push('\n');
            self.mark_span(model.span);
            let kw = if model.public || export_for_tests {
                "export "
            } else {
                ""
            };
            let mname = crate::codegen::to_pascal_case(&model.name);
            let state_ty = format!("{}State", mname);
            let action_ty = format!("{}Action", mname);
            self.out.push_str(&format!("{}interface {} {{\n", kw, state_ty));
            for sf in &model.state_fields {
                self.out.push_str(&format!(
                    "  {}: {};\n",
                    ts_ident(&sf.name),
                    self.ts_type(&sf.ty)
                ));
            }
            self.out.push_str("}\n");
            let actions = if model.transitions.is_empty() {
                "never".to_string()
            } else {
                model
                    .transitions
                    .iter()
                    .map(|t| format!("{:?}", t.name))
                    .collect::<Vec<_>>()
                    .join(" | ")
            };
            self.out
                .push_str(&format!("{}type {} = {};\n", kw, action_ty, actions));
            self.out.push_str(&format!(
                "{}function create{}(): {} {{\n",
                kw, mname, state_ty
            ));
            let mut init_pre = Vec::new();
            let mut fields_str = Vec::new();
            for sf in &model.state_fields {
                let expr = self.emit_expr(&sf.initial, &mut init_pre);
                fields_str.push(format!("{}: {}", ts_ident(&sf.name), expr));
            }
            self.emit_prelude(&init_pre, 1);
            self.out
                .push_str(&format!("  return {{ {} }};\n}}\n", fields_str.join(", ")));
            self.out.push_str(&format!(
                "{}function step{}(state: {}, action: {}): Result<{}, string> {{\n",
                kw, mname, state_ty, action_ty, state_ty
            ));
            for sf in &model.state_fields {
                let n = ts_ident(&sf.name);
                self.out
                    .push_str(&format!("  let {n} = state.{n};\n"));
            }
            self.out.push_str("  switch (action) {\n");
            for tr in &model.transitions {
                self.out.push_str(&format!("    case {:?}: {{\n", tr.name));
                if let Some(guard) = &tr.guard {
                    let mut gpre = Vec::new();
                    let gexpr = self.emit_expr(guard, &mut gpre);
                    self.emit_prelude(&gpre, 3);
                    self.out.push_str(&format!(
                        "      if (!({})) {{ return err({:?}); }}\n",
                        gexpr,
                        format!("Guard failed for transition '{}'", tr.name)
                    ));
                }
                self.emit_stmts(&tr.body, 3);
                let ret_fields = model
                    .state_fields
                    .iter()
                    .map(|sf| ts_ident(&sf.name))
                    .collect::<Vec<_>>()
                    .join(", ");
                self.out
                    .push_str(&format!("      return ok({{ {} }});\n    }}\n", ret_fields));
            }
            self.out.push_str("  }\n}\n");
        }

        // Capabilities (typed runtime effect handler interfaces)
        let handled_caps = crate::codegen::program_handled_caps(self.program);
        for cap in &self.module.capabilities {
            if cap.methods.is_empty() {
                continue;
            }
            self.out.push('\n');
            self.mark_span(cap.span);
            let kw = if cap.public || export_for_tests {
                "export "
            } else {
                ""
            };
            self.out
                .push_str(&format!("{}interface {} {{\n", kw, ts_ident(&cap.name)));
            for m in &cap.methods {
                let ps = m
                    .params
                    .iter()
                    .map(|(n, t)| format!("{}: {}", ts_ident(n), self.ts_type(t)))
                    .collect::<Vec<_>>()
                    .join(", ");
                self.out.push_str(&format!(
                    "  {}({}): {};\n",
                    ts_ident(&m.name),
                    ps,
                    self.ts_type(&m.return_type)
                ));
            }
            self.out.push_str("}\n");

            if handled_caps.contains(&cap.name) {
                self.out.push_str(&format!(
                    "{}interface {}__EffectHandler<__R> {{\n",
                    kw,
                    ts_ident(&cap.name)
                ));
                for m in &cap.methods {
                    let mut ps: Vec<String> = m
                        .params
                        .iter()
                        .map(|(n, t)| format!("{}: {}", ts_ident(n), self.ts_type(t)))
                        .collect();
                    let resume_arg = if m.return_type == Type::Nothing {
                        "__resume: () => __R".to_string()
                    } else {
                        format!("__resume: (__v: {}) => __R", self.ts_type(&m.return_type))
                    };
                    ps.push(resume_arg);
                    self.out.push_str(&format!(
                        "  {}({}): __R;\n",
                        ts_ident(&m.name),
                        ps.join(", ")
                    ));
                }
                self.out.push_str("}\n");
            }
        }

        // Functions
        for func in &self.module.functions {
            self.out.push('\n');
            self.mark_span(func.span);
            let kw = if func.public || export_for_tests {
                "export "
            } else {
                ""
            };
            let async_kw = if func.is_async { "async " } else { "" };
            let gen_star = if func.is_generator { "*" } else { "" };
            let mut param_list: Vec<String> = func
                .params
                .iter()
                .map(|(n, t)| format!("{}: {}", ts_ident(n), self.ts_type(t)))
                .collect();
            for (cap_name, _) in &func.runtime_caps {
                param_list.push(format!(
                    "__cap_{}: {}",
                    cap_name.to_ascii_lowercase(),
                    ts_ident(cap_name)
                ));
            }
            let params = param_list.join(", ");
            let ret_ann = if func.is_generator {
                let item_ty = match &func.return_type {
                    Type::Stream(t) => t.as_ref(),
                    other => other,
                };
                format!(": AsyncGenerator<{}, void, void>", self.ts_type(item_ty))
            } else if func.inferred_return_type && matches!(func.return_type, Type::Host { .. }) {
                String::new()
            } else if func.is_async {
                format!(": Promise<{}>", self.ts_type(&func.return_type))
            } else {
                format!(": {}", self.ts_type(&func.return_type))
            };
            let tparams = format_ts_type_params(&func.type_params);
            self.out.push_str(&format!(
                "{}{}function{} {}{}({}){} {{\n",
                kw,
                async_kw,
                gen_star,
                ts_ident(&func.name),
                tparams,
                params,
                ret_ann
            ));
            let stmts = match &func.body {
                CheckedFunctionBody::Portable(s) => s,
                CheckedFunctionBody::TargetSpecific(map) => {
                    map.get(&Target::TypeScript).expect("ts target checked")
                }
            };
            let prev_async = self.in_async;
            self.in_async = func.is_async;
            self.emit_stmts(stmts, 1);
            self.in_async = prev_async;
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
                    .map(|(n, t)| format!("{}: {}", ts_ident(n), self.ts_type(t)))
                    .collect();
                for (cap_name, _) in &func.runtime_caps {
                    let cap_ty = if handled_caps.contains(cap_name) {
                        format!("{}__EffectHandler<__R>", ts_ident(cap_name))
                    } else {
                        ts_ident(cap_name)
                    };
                    cps_params.push(format!(
                        "__cap_{}: {}",
                        cap_name.to_ascii_lowercase(),
                        cap_ty
                    ));
                }
                let k_param = if func.return_type == Type::Nothing {
                    "__k: () => __R".to_string()
                } else {
                    format!("__k: (__v: {}) => __R", self.ts_type(&func.return_type))
                };
                cps_params.push(k_param);
                let cps_tparams = if func.type_params.is_empty() {
                    "<__R>".to_string()
                } else {
                    let inner: Vec<String> = func.type_params.iter().map(|t| ts_ident(t)).collect();
                    format!("<{}, __R>", inner.join(", "))
                };
                self.out.push_str(&format!(
                    "\n{}function {}__cps{}({}): __R {{\n",
                    kw,
                    ts_ident(&func.name),
                    cps_tparams,
                    cps_params.join(", ")
                ));
                let body_code = self.emit_cps_stmts_ts(
                    stmts,
                    &handled_caps,
                    "__k",
                    func.return_type == Type::Nothing,
                    false,
                );
                self.out.push_str(&format!("  {}\n", body_code));
                self.out.push_str("}\n");
            }
        }

        let should_auto_run_main = match self.mode {
            TsEmitMode::ProjectBuild => true,
            TsEmitMode::InPlace { auto_run_main } => auto_run_main,
        };
        if should_auto_run_main && self.is_entry && self.program.has_main() {
            let main_is_async = self
                .module
                .functions
                .iter()
                .any(|f| f.name == "main" && f.is_async);
            if export_for_tests {
                let call = if main_is_async { "void main();" } else { "main();" };
                self.out.push_str(&format!(
                    "\nif (process.argv[1] && import.meta.url === __clarityPathToFileUrl(__clarityResolvePath(process.argv[1])).href) {{\n  {call}\n}}\n"
                ));
            } else if main_is_async {
                self.out.push_str("\nvoid main();\n");
            } else {
                self.out.push_str("\nmain();\n");
            }
        }
    }

    fn emit_test_module(&mut self, module_stem: &str) {
        self.out
            .push_str("import { test as __clarityTest } from \"node:test\";\n");
        self.out.push_str(
            "import {\n  ok,\n  err,\n  Result,\n  fromThrowable,\n  type ClarityOption,\n  claritySome,\n  clarityNone,\n  clarityOptionMap,\n  clarityOptionAndThen,\n  clarityOptionUnwrapOr,\n  clarityOptionOkOr,\n  clarityIntDiv,\n  claritySafeDivide,\n  clarityParseWhole,\n  clarityParseDecimal,\n  clarityItemAt,\n  clarityValueAt,\n  clarityTextLength,\n  clarityContainsList,\n  clarityKeysOf,\n  clarityCloneList,\n  clarityCloneMap,\n  clarityEquals,\n  clarityFormatError,\n  clarityResolveDefault,\n} from \"./_clarity_runtime.js\";\n",
        );

        let mut by_src: BTreeMap<usize, Vec<(String, String, bool)>> = BTreeMap::new();
        let mut already_imported: BTreeSet<(usize, String)> = BTreeSet::new();
        for imp in &self.module.local_imports {
            if imp.kind != ImportedSymbolKind::TypeAlias {
                let is_type = matches!(
                    imp.kind,
                    ImportedSymbolKind::Record
                        | ImportedSymbolKind::Choice
                        | ImportedSymbolKind::Capability
                );
                already_imported.insert((imp.source_module_id, imp.symbol_name.clone()));
                by_src.entry(imp.source_module_id).or_default().push((
                    imp.symbol_name.clone(),
                    imp.local_name.clone(),
                    is_type,
                ));
            }
        }
        let mut transitive_types: BTreeMap<usize, BTreeSet<String>> = BTreeMap::new();
        collect_module_external_local_types(self.module, &mut transitive_types);
        for (src_id, names) in transitive_types {
            for name in names {
                if !already_imported.contains(&(src_id, name.clone())) {
                    already_imported.insert((src_id, name.clone()));
                    by_src
                        .entry(src_id)
                        .or_default()
                        .push((name.clone(), name, true));
                }
            }
        }
        for (src_id, imps) in by_src {
            let src_mod = &self.program.modules[src_id];
            let mut specifiers = Vec::new();
            for (sym_raw, local_raw, is_type) in imps {
                let sym = ts_ident(&sym_raw);
                let local = ts_ident(&local_raw);
                let prefix = if is_type { "type " } else { "" };
                if sym == local {
                    specifiers.push(format!("{}{}", prefix, sym));
                } else {
                    specifiers.push(format!("{}{} as {}", prefix, sym, local));
                }
            }
            if !specifiers.is_empty() {
                let mod_spec = self.resolve_clarity_module_specifier(src_mod);
                self.out.push_str(&format!(
                    "import {{ {} }} from {};\n",
                    specifiers.join(", "),
                    escape_string_literal(&mod_spec)
                ));
            }
        }

        // Import all symbols declared in the tested module itself.
        let mut self_specs = Vec::new();
        for alias in &self.module.type_aliases {
            self_specs.push(format!("type {}", ts_ident(&alias.name)));
        }
        for rec in &self.module.records {
            self_specs.push(format!("type {}", ts_ident(&rec.name)));
        }
        for ch in &self.module.choices {
            self_specs.push(format!("type {}", ts_ident(&ch.name)));
        }
        for cls in &self.module.classes {
            self_specs.push(ts_ident(&cls.name));
        }
        for model in &self.module.models {
            let mname = crate::codegen::to_pascal_case(&model.name);
            self_specs.push(format!("type {}State", mname));
            self_specs.push(format!("type {}Action", mname));
            self_specs.push(format!("create{}", mname));
            self_specs.push(format!("step{}", mname));
        }
        for cap in &self.module.capabilities {
            if !cap.methods.is_empty() {
                self_specs.push(format!("type {}", ts_ident(&cap.name)));
            }
        }
        for func in &self.module.functions {
            self_specs.push(ts_ident(&func.name));
        }
        if !self_specs.is_empty() {
            self.out.push_str(&format!(
                "import {{ {} }} from {};\n",
                self_specs.join(", "),
                escape_string_literal(&format!("./{}.js", module_stem))
            ));
        }

        self.emit_external_imports_and_wrappers();

        for test in &self.module.tests {
            self.out.push('\n');
            self.mark_span(test.span);
            let name_lit = escape_string_literal(&test.name);
            if test.skip {
                self.out
                    .push_str(&format!("__clarityTest({name_lit}, {{ skip: true }}, () => {{\n"));
            } else {
                self.out
                    .push_str(&format!("__clarityTest({name_lit}, () => {{\n"));
            }
            self.emit_stmts(&test.body, 1);
            self.out.push_str("});\n");
        }
    }

    fn emit_decorator(&mut self, dec: &CheckedDecoratorCall) -> String {
        let mut prelude = Vec::new();
        let args: Vec<String> = dec
            .args
            .iter()
            .map(|a| self.emit_expr(a, &mut prelude))
            .collect();
        format!("@{}({})", ts_ident(&dec.name), args.join(", "))
    }

    fn emit_external_imports_and_wrappers(&mut self) {
        let mut default_imports: BTreeMap<String, String> = BTreeMap::new();
        let mut namespace_imports: BTreeMap<String, String> = BTreeMap::new();
        let mut named_imports: BTreeMap<String, BTreeSet<(String, String)>> = BTreeMap::new();
        let mut type_only_imports: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        let mut pkg_idx = 0usize;

        for imp in &self.module.inferred_imports {
            if imp.target != Target::TypeScript {
                continue;
            }
            if imp.is_default {
                default_imports
                    .entry(imp.package.clone())
                    .or_insert_with(|| ts_ident(&imp.local_name));
            } else if imp.is_namespace {
                namespace_imports
                    .entry(imp.package.clone())
                    .or_insert_with(|| ts_ident(&imp.local_name));
            } else {
                let orig = imp.original_name.clone().unwrap_or_else(|| imp.local_name.clone());
                named_imports
                    .entry(imp.package.clone())
                    .or_default()
                    .insert((orig, ts_ident(&imp.local_name)));
            }
        }

        for dec in self.module.external_decorators.values() {
            if let Some((pkg, sym)) = dec.target_packages.get(&Target::TypeScript) {
                named_imports
                    .entry(pkg.clone())
                    .or_default()
                    .insert((sym.clone(), ts_ident(&dec.name)));
            }
        }

        // Collect declared namespace aliases first.
        for pkg in &self.module.external_packages {
            if pkg.target == Target::TypeScript
                && let Some(ns) = &pkg.ts_namespace
            {
                namespace_imports
                    .entry(pkg.package.clone())
                    .or_insert_with(|| format!("__ext_ns_{}", ns));
            }
        }

        // Collect external type imports as `import type` unless marked `global` or qualified.
        for ext_ty in self.module.external_types.values() {
            if let Some(spec) = ext_ty.target_types.get(&Target::TypeScript)
                && !spec.global
                && !spec.target_type.contains('.')
            {
                type_only_imports
                    .entry(spec.package.clone())
                    .or_default()
                    .insert(spec.target_type.clone());
            }
        }

        let mut wrappers = String::new();

        for ext in self.module.external_callables.values() {
            let Some(binding) = ext.bindings.get(&Target::TypeScript) else {
                continue;
            };
            let call_target = match binding.kind {
                ExternalCallableKind::Function | ExternalCallableKind::Constructor => {
                    match binding.ts_import_style {
                        TsImportStyle::Default => default_imports
                            .entry(binding.package.clone())
                            .or_insert_with(|| {
                                pkg_idx += 1;
                                format!("__ext_def_{}", pkg_idx)
                            })
                            .clone(),
                        TsImportStyle::Namespace => {
                            let ns = namespace_imports
                                .entry(binding.package.clone())
                                .or_insert_with(|| {
                                    pkg_idx += 1;
                                    format!("__ext_ns_{}", pkg_idx)
                                })
                                .clone();
                            format!("{}.{}", ns, binding.target_symbol)
                        }
                        TsImportStyle::Named => {
                            let local = format!("__ext_named_{}", ts_ident(&ext.name));
                            named_imports
                                .entry(binding.package.clone())
                                .or_default()
                                .insert((binding.target_symbol.clone(), local.clone()));
                            local
                        }
                    }
                }
                ExternalCallableKind::Method | ExternalCallableKind::Property => {
                    binding.target_symbol.clone()
                }
            };

            let param_list = ext
                .params
                .iter()
                .map(|(n, t)| format!("{}: {}", ts_ident(n), self.ts_type(t)))
                .collect::<Vec<_>>()
                .join(", ");
            let arg_names: Vec<String> = ext
                .params
                .iter()
                .enumerate()
                .map(|(i, (n, _))| {
                    let base = ts_ident(n);
                    if let Some(Some(cast)) = binding.param_casts.get(i) {
                        format!("({} as {})", base, cast)
                    } else {
                        base
                    }
                })
                .collect();

            let raw_ret_ts = if ext.is_async {
                format!("Promise<{}>", self.ts_type(&binding.raw_return_type))
            } else {
                self.ts_type(&binding.raw_return_type)
            };

            let param_types = ext
                .params
                .iter()
                .map(|(_, t)| self.ts_type(t))
                .collect::<Vec<_>>()
                .join(", ");
            let raw_expr = match binding.kind {
                ExternalCallableKind::Function => {
                    if binding.ts_import_style == TsImportStyle::Default {
                        // Type-checked ESM/CJS default interop under NodeNext (no `as unknown as`).
                        format!(
                            "clarityResolveDefault<[{pt}], {ret}>({t})({args})",
                            pt = param_types,
                            ret = raw_ret_ts,
                            t = call_target,
                            args = arg_names.join(", ")
                        )
                    } else {
                        format!("{}({})", call_target, arg_names.join(", "))
                    }
                }
                ExternalCallableKind::Constructor => {
                    format!("new {}({})", call_target, arg_names.join(", "))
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
                    format!("{}.{}({})", recv, call_target, rest.join(", "))
                }
                ExternalCallableKind::Property => {
                    let idx = binding.self_param_index.min(arg_names.len().saturating_sub(1));
                    let recv = &arg_names[idx];
                    format!("{}.{}", recv, call_target)
                }
            };

            let wrapper_name = format!("__clarity_ext_{}", ts_ident(&ext.name));

            if binding.fallible_text {
                if binding.raw_return_type == Type::Nothing {
                    wrappers.push_str(&format!(
                        "const {w} = fromThrowable(\n  ({params}): void => {{ {expr}; }},\n  clarityFormatError,\n);\n",
                        w = wrapper_name,
                        params = param_list,
                        expr = raw_expr
                    ));
                } else {
                    wrappers.push_str(&format!(
                        "const {w} = fromThrowable(\n  ({params}): {ret} => {expr},\n  clarityFormatError,\n);\n",
                        w = wrapper_name,
                        params = param_list,
                        ret = raw_ret_ts,
                        expr = raw_expr
                    ));
                }
            } else if binding.raw_return_type == Type::Nothing {
                wrappers.push_str(&format!(
                    "function {w}({params}): void {{\n  {expr};\n}}\n",
                    w = wrapper_name,
                    params = param_list,
                    expr = raw_expr
                ));
            } else {
                wrappers.push_str(&format!(
                    "function {w}({params}): {ret} {{\n  return {expr};\n}}\n",
                    w = wrapper_name,
                    params = param_list,
                    ret = raw_ret_ts,
                    expr = raw_expr
                ));
            }
        }

        for (pkg, local) in default_imports {
            let spec = self.resolve_pkg_specifier(&pkg);
            self.out.push_str(&format!(
                "import {} from {};\n",
                local,
                escape_string_literal(&spec)
            ));
        }
        for (pkg, ns) in namespace_imports {
            let spec = self.resolve_pkg_specifier(&pkg);
            self.out.push_str(&format!(
                "import * as {} from {};\n",
                ns,
                escape_string_literal(&spec)
            ));
        }
        for (pkg, syms) in named_imports {
            let spec = self.resolve_pkg_specifier(&pkg);
            let specs = syms
                .into_iter()
                .map(|(orig, local)| {
                    if orig == local {
                        orig
                    } else {
                        format!("{} as {}", orig, local)
                    }
                })
                .collect::<Vec<_>>()
                .join(", ");
            self.out.push_str(&format!(
                "import {{ {} }} from {};\n",
                specs,
                escape_string_literal(&spec)
            ));
        }
        for (pkg, syms) in type_only_imports {
            let spec = self.resolve_pkg_specifier(&pkg);
            let specs: Vec<String> = syms.into_iter().collect();
            if !specs.is_empty() {
                self.out.push_str(&format!(
                    "import type {{ {} }} from {};\n",
                    specs.join(", "),
                    escape_string_literal(&spec)
                ));
            }
        }

        if !wrappers.is_empty() {
            self.out.push('\n');
            self.out.push_str(&wrappers);
        }
    }

    fn ts_type(&self, ty: &Type) -> String {
        match ty {
            Type::Text => "string".to_string(),
            Type::TemplateLiteral(parts) => {
                let mut out = String::from("`");
                for part in parts {
                    match part {
                        CheckedTemplateTypePart::Literal(s) => {
                            out.push_str(&s.replace('\\', "\\\\").replace('`', "\\`").replace("${", "\\${"));
                        }
                        CheckedTemplateTypePart::Type(t) => {
                            out.push_str("${");
                            out.push_str(&self.ts_type(t));
                            out.push('}');
                        }
                    }
                }
                out.push('`');
                out
            }
            Type::Whole | Type::Decimal => "number".to_string(),
            Type::Flag => "boolean".to_string(),
            Type::Nothing => "void".to_string(),
            Type::ClassRef => "new (...args: never[]) => unknown".to_string(),
            Type::TypeParam(name) => name.clone(),
            Type::Future(inner) => format!("Promise<{}>", self.ts_type(inner)),
            Type::Stream(inner) => format!("AsyncIterable<{}>", self.ts_type(inner)),
            Type::List(inner) => format!("Array<{}>", self.ts_type(inner)),
            Type::Map(k, v) => format!("Map<{}, {}>", self.ts_type(k), self.ts_type(v)),
            Type::Optional(inner) => format!("ClarityOption<{}>", self.ts_type(inner)),
            Type::Result(ok_t, err_t) => {
                format!("Result<{}, {}>", self.ts_type(ok_t), self.ts_type(err_t))
            }
            Type::Record { name, type_args, .. }
            | Type::Choice { name, type_args, .. }
            | Type::Class { name, type_args, .. } => {
                let base = ts_ident(name);
                if type_args.is_empty() {
                    base
                } else {
                    let args: Vec<String> = type_args.iter().map(|t| self.ts_type(t)).collect();
                    format!("{}<{}>", base, args.join(", "))
                }
            }
            Type::External { module_id, name, type_args } => {
                let base = self
                    .program
                    .external_type_def(*module_id, name)
                    .and_then(|d| d.target_types.get(&Target::TypeScript))
                    .map(|spec| spec.target_type.clone())
                    .unwrap_or_else(|| ts_ident(name));
                if type_args.is_empty() {
                    base
                } else {
                    let args: Vec<String> = type_args.iter().map(|t| self.ts_type(t)).collect();
                    format!("{}<{}>", base, args.join(", "))
                }
            }
            Type::Function { params, ret } => {
                let ps = params
                    .iter()
                    .enumerate()
                    .map(|(i, t)| format!("p{}: {}", i, self.ts_type(t)))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("({}) => {}", ps, self.ts_type(ret))
            }
            Type::Host { .. } | Type::Unknown => "unknown".to_string(),
        }
    }

    // Capture arguments once, in source order, before registering cleanup or starting tasks.
    fn prepare_task(&mut self, call: &CheckedExpr, prelude: &mut Vec<String>) -> String {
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
            let value = self.emit_expr(a, prelude);

            prelude.push(format!("const {tmp} = {value};"));
            values.push(tmp);
        }
        let function = ts_ident(self.resolve_local_fn_name(*module_id, name));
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
        for (i, stmt) in stmts.iter().enumerate() {
            if let CheckedStmtKind::Always(call) = &stmt.kind {
                let mut prelude = vec![];
                let action = self.prepare_task(call, &mut prelude);
                self.emit_prelude(&prelude, indent);
                let pad = "  ".repeat(indent);
                self.out.push_str(&format!("{pad}try {{\n"));
                self.emit_stmts(&stmts[i + 1..], indent + 1);
                let wait = if matches!(call.ty, Type::Future(_)) {
                    "await "
                } else {
                    ""
                };
                self.out
                    .push_str(&format!("{pad}}} finally {{ {wait}{action}; }}\n"));
                return;
            }
            self.emit_stmt(stmt, indent);
        }
    }

    fn emit_prelude(&mut self, prelude: &[String], indent: usize) {
        let pad = "  ".repeat(indent);
        for line in prelude {
            self.out.push_str(&pad);
            self.out.push_str(line);
            self.out.push('\n');
        }
    }

    fn emit_stmt(&mut self, stmt: &CheckedStmt, indent: usize) {
        self.mark_span(stmt.span);
        let pad = "  ".repeat(indent);
        let mut prelude = Vec::new();
        match &stmt.kind {
            CheckedStmtKind::Let {
                name,
                mutable,
                ty,
                value,
            } => {
                let mut val = self.emit_expr(value, &mut prelude);
                val = self.clone_if_collection(val, ty);
                self.emit_prelude(&prelude, indent);
                if name == "_" {
                    self.out.push_str(&format!("{}void ({});\n", pad, val));
                } else {
                    let kw = if *mutable { "let" } else { "const" };
                    if matches!(ty, Type::Host { .. }) {
                        self.out
                            .push_str(&format!("{}{} {} = {};\n", pad, kw, ts_ident(name), val));
                    } else {
                        self.out.push_str(&format!(
                            "{}{} {}: {} = {};\n",
                            pad,
                            kw,
                            ts_ident(name),
                            self.ts_type(ty),
                            val
                        ));
                    }
                }
            }
            CheckedStmtKind::LetMatch {
                name,
                ty,
                match_stmt,
                ..
            } => {
                if matches!(ty, Type::Host { .. }) {
                    self.out.push_str(&format!("{}let {}!;\n", pad, ts_ident(name)));
                } else {
                    self.out.push_str(&format!(
                        "{}let {}!: {};\n",
                        pad,
                        ts_ident(name),
                        self.ts_type(ty)
                    ));
                }
                self.emit_stmt(match_stmt, indent);
            }
            CheckedStmtKind::LetOrReturn {
                name,
                mutable,
                ty,
                expr,
                fallback,
                is_option,
            } => {
                let raw = self.emit_expr(expr, &mut prelude);
                self.emit_prelude(&prelude, indent);
                let tmp = self.fresh_tmp("orRet");
                self.out.push_str(&format!("{}const {} = {};\n", pad, tmp, raw));
                if *is_option {
                    self.out.push_str(&format!("{}if (!{}.some) {{\n", pad, tmp));
                } else {
                    self.out.push_str(&format!("{}if ({}.isErr()) {{\n", pad, tmp));
                }
                let mut fb_prelude = Vec::new();
                let fb_val = self.emit_expr(fallback, &mut fb_prelude);
                self.emit_prelude(&fb_prelude, indent + 1);
                self.out
                    .push_str(&format!("{}  return {};\n", pad, fb_val));
                self.out.push_str(&format!("{}}}\n", pad));
                let kw = if *mutable { "let" } else { "const" };
                if matches!(ty, Type::Host { .. }) {
                    self.out.push_str(&format!(
                        "{}{} {} = {}.value;\n",
                        pad,
                        kw,
                        ts_ident(name),
                        tmp
                    ));
                } else {
                    self.out.push_str(&format!(
                        "{}{} {}: {} = {}.value;\n",
                        pad,
                        kw,
                        ts_ident(name),
                        self.ts_type(ty),
                        tmp
                    ));
                }
            }
            CheckedStmtKind::TargetBlock(map) => {
                if let Some(stmts) = map.get(&Target::TypeScript) {
                    self.emit_stmts(stmts, indent);
                }
            }
            CheckedStmtKind::Set { name, value } => {
                let val = self.emit_expr(value, &mut prelude);
                let val = self.clone_if_collection(val, &value.ty);
                self.emit_prelude(&prelude, indent);
                self.out
                    .push_str(&format!("{}{} = {};\n", pad, ts_ident(name), val));
            }
            CheckedStmtKind::Append { value, target, .. } => {
                let val = self.emit_expr(value, &mut prelude);
                self.emit_prelude(&prelude, indent);
                self.out
                    .push_str(&format!("{}{}.push({});\n", pad, ts_ident(target), val));
            }
            CheckedStmtKind::Put {
                value,
                key,
                target,
                is_list,
                ..
            } => {
                let k = self.emit_expr(key, &mut prelude);
                let v = self.emit_expr(value, &mut prelude);
                self.emit_prelude(&prelude, indent);
                if *is_list {
                    self.out.push_str(&format!(
                        "{}{}[{}] = {};\n",
                        pad,
                        ts_ident(target),
                        k,
                        v
                    ));
                } else {
                    self.out.push_str(&format!(
                        "{}{}.set({}, {});\n",
                        pad,
                        ts_ident(target),
                        k,
                        v
                    ));
                }
            }
            CheckedStmtKind::Remove { key, target, .. } => {
                let k = self.emit_expr(key, &mut prelude);
                self.emit_prelude(&prelude, indent);
                self.out
                    .push_str(&format!("{}{}.delete({});\n", pad, ts_ident(target), k));
            }
            CheckedStmtKind::If {
                condition,
                then_stmts,
                else_stmts,
            } => {
                let cond = self.emit_expr(condition, &mut prelude);
                self.emit_prelude(&prelude, indent);
                self.out.push_str(&format!("{}if ({}) {{\n", pad, cond));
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
                let l = self.emit_expr(list, &mut prelude);
                self.emit_prelude(&prelude, indent);
                self.out.push_str(&format!(
                    "{}for (const {} of {}) {{\n",
                    pad,
                    ts_ident(var),
                    l
                ));
                self.emit_stmts(body, indent + 1);
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedStmtKind::ForEachMap {
                key_var,
                val_var,
                map,
                body,
                ..
            } => {
                let m = self.emit_expr(map, &mut prelude);
                let tmp = self.fresh_tmp("map");
                self.emit_prelude(&prelude, indent);
                self.out
                    .push_str(&format!("{}const {} = {};\n", pad, tmp, m));
                self.out.push_str(&format!(
                    "{}for (const {} of clarityKeysOf({})) {{\n",
                    pad,
                    ts_ident(key_var),
                    tmp
                ));
                self.out.push_str(&format!(
                    "{}  const {} = {}.get({})!;\n",
                    pad,
                    ts_ident(val_var),
                    tmp,
                    ts_ident(key_var)
                ));
                self.emit_stmts(body, indent + 1);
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
                let s = self.emit_expr(start, &mut prelude);
                let e = self.emit_expr(end, &mut prelude);
                let end_tmp = self.fresh_tmp("end");
                let cmp = if *inclusive { "<=" } else { "<" };
                let v = ts_ident(var);
                self.emit_prelude(&prelude, indent);
                self.out
                    .push_str(&format!("{}const {} = {};\n", pad, end_tmp, e));
                self.out.push_str(&format!(
                    "{}for (let {} = {}; {} {} {}; {}++) {{\n",
                    pad, v, s, v, cmp, end_tmp, v
                ));
                self.emit_stmts(body, indent + 1);
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedStmtKind::ForEachAwait {
                var, stream, body, ..
            } => {
                let s = self.emit_expr(stream, &mut prelude);
                self.emit_prelude(&prelude, indent);
                self.out.push_str(&format!(
                    "{}for await (const {} of {}) {{\n",
                    pad,
                    ts_ident(var),
                    s
                ));
                self.emit_stmts(body, indent + 1);
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedStmtKind::While {
                condition, body, ..
            } => {
                let cond = self.emit_expr(condition, &mut prelude);
                self.emit_prelude(&prelude, indent);
                self.out.push_str(&format!("{}while ({}) {{\n", pad, cond));
                self.emit_stmts(body, indent + 1);
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedStmtKind::Match { subject, arms } => {
                let subj = self.emit_expr(subject, &mut prelude);
                let tmp = self.fresh_tmp("match");
                let matched = self.fresh_tmp("matched");
                self.emit_prelude(&prelude, indent);
                self.out
                    .push_str(&format!("{}const {} = {};\n", pad, tmp, subj));
                self.out
                    .push_str(&format!("{}let {} = false;\n", pad, matched));
                for arm in arms {
                    for pat in expand_or_patterns(&arm.pattern) {
                        self.out
                            .push_str(&format!("{}if (!{}) {{\n", pad, matched));
                        self.emit_ts_pattern_step(
                            &pat,
                            &tmp,
                            &matched,
                            arm.guard.as_ref(),
                            &arm.body,
                            indent + 1,
                        );
                        self.out.push_str(&format!("{}}}\n", pad));
                    }
                }
                let all_return = !arms.is_empty() && arms.iter().all(|a| stmts_always_return(&a.body));
                if all_return {
                    self.out.push_str(&format!(
                        "{}throw new Error(\"Unreachable: exhaustive check\");\n",
                        pad
                    ));
                } else {
                    self.out.push_str(&format!(
                        "{}if (!{}) {{ throw new Error(\"Unreachable: exhaustive check\"); }}\n",
                        pad, matched
                    ));
                }
            }
            CheckedStmtKind::Return(opt_expr) => {
                if let Some(e) = opt_expr {
                    let val = self.emit_expr(e, &mut prelude);
                    self.emit_prelude(&prelude, indent);
                    self.out.push_str(&format!("{}return {};\n", pad, val));
                } else {
                    self.out.push_str(&format!("{}return;\n", pad));
                }
            }
            CheckedStmtKind::Throw(e) => {
                let val = self.emit_expr(e, &mut prelude);
                self.emit_prelude(&prelude, indent);
                if matches!(e.ty, Type::Text) {
                    self.out.push_str(&format!("{}throw new Error({});\n", pad, val));
                } else {
                    self.out.push_str(&format!("{}throw {};\n", pad, val));
                }
            }
            CheckedStmtKind::Yield(e) => {
                let val = self.emit_expr(e, &mut prelude);
                self.emit_prelude(&prelude, indent);
                self.out.push_str(&format!("{}yield {};\n", pad, val));
            }
            CheckedStmtKind::YieldAll(e) => {
                let val = self.emit_expr(e, &mut prelude);
                self.emit_prelude(&prelude, indent);
                self.out.push_str(&format!("{}yield* {};\n", pad, val));
            }
            CheckedStmtKind::Stop => {
                self.out.push_str(&format!("{}break;\n", pad));
            }
            CheckedStmtKind::Skip => {
                self.out.push_str(&format!("{}continue;\n", pad));
            }
            CheckedStmtKind::Always(_) => unreachable!("handled by emit_stmts"),
            CheckedStmtKind::Prove(e) => {
                if self.in_test {
                    let cond = self.emit_expr(e, &mut prelude);
                    self.emit_prelude(&prelude, indent);
                    self.out.push_str(&format!(
                        "{}if (!({})) {{ throw new Error(\"prove assertion failed\"); }}\n",
                        pad, cond
                    ));
                }
            }
            CheckedStmtKind::Provide { bindings, body, .. } => {
                self.out.push_str(&format!("{}{{\n", pad));
                let inner_pad = "  ".repeat(indent + 1);
                for binding in bindings {
                    if binding.handlers.is_empty() {
                        continue;
                    }
                    self.out.push_str(&format!(
                        "{}const __cap_{}: {} = {{\n",
                        inner_pad,
                        binding.capability.to_ascii_lowercase(),
                        ts_ident(&binding.capability)
                    ));
                    let method_pad = "  ".repeat(indent + 2);
                    for h in &binding.handlers {
                        let ps = h
                            .params
                            .iter()
                            .map(|(n, t)| format!("{}: {}", ts_ident(n), self.ts_type(t)))
                            .collect::<Vec<_>>()
                            .join(", ");
                        self.out.push_str(&format!(
                            "{}{}({}): {} {{\n",
                            method_pad,
                            ts_ident(&h.name),
                            ps,
                            self.ts_type(&h.return_type)
                        ));
                        self.emit_stmts(&h.body, indent + 3);
                        self.out.push_str(&format!("{}}},\n", method_pad));
                    }
                    self.out.push_str(&format!("{}}};\n", inner_pad));
                }
                self.emit_stmts(body, indent + 1);
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedStmtKind::Together(tasks) => {
                let calls = tasks
                    .iter()
                    .map(|(_, c)| self.prepare_task(c, &mut prelude))
                    .collect::<Vec<_>>()
                    .join(", ");
                self.emit_prelude(&prelude, indent);
                let names = tasks
                    .iter()
                    .map(|(n, _)| ts_ident(n))
                    .collect::<Vec<_>>()
                    .join(", ");
                let results = self.fresh_tmp("joined");
                self.out.push_str(&format!(
                    "{pad}const {results} = await Promise.allSettled([{calls}] as const);\n"
                ));
                for (i, _) in tasks.iter().enumerate() {
                    self.out.push_str(&format!("{pad}if ({results}[{i}].status === 'rejected') throw {results}[{i}].reason;\n"));
                }
                let values = (0..tasks.len())
                    .map(|i| format!("{results}[{i}].value"))
                    .collect::<Vec<_>>()
                    .join(", ");
                self.out
                    .push_str(&format!("{pad}const [{names}] = [{values}] as const;\n"));
            }
            CheckedStmtKind::Race {
                name,
                mutable,
                ty,
                branches,
            } => {
                let kw = if *mutable { "let" } else { "const" };
                let ts_ty = self.ts_type(ty);
                let has_futures = branches.iter().any(|(_, e)| matches!(e.ty, Type::Future(_)));
                let mut rendered = Vec::with_capacity(branches.len());
                for (_, expr) in branches {
                    let mut bp = Vec::new();
                    let val = self.emit_expr(expr, &mut bp);
                    let code = if bp.is_empty() {
                        val
                    } else {
                        format!("(() => {{ {}; return {}; }})()", bp.join("; "), val)
                    };
                    rendered.push(code);
                }
                if self.in_async && has_futures {
                    let promises = rendered
                        .iter()
                        .map(|c| format!("Promise.resolve().then(() => {c})"))
                        .collect::<Vec<_>>()
                        .join(", ");
                    self.out.push_str(&format!(
                        "{pad}{kw} {}: {ts_ty} = await Promise.race([{promises}]);\n",
                        ts_ident(name)
                    ));
                } else {
                    let thunks = rendered
                        .iter()
                        .map(|c| format!("() => {c}"))
                        .collect::<Vec<_>>()
                        .join(", ");
                    let first = rendered.first().cloned().unwrap_or_else(|| "undefined as any".to_string());
                    self.out.push_str(&format!(
                        "{pad}{kw} {}: {ts_ty} = ((): {ts_ty} => {{ const __st = (globalThis as any).__clarityAsyncState; if (__st && __st.det) {{ const __t0: number = __st.clock; let __bestD = Infinity; let __bestV!: {ts_ty}; for (const __fn of [{thunks}]) {{ __st.clock = __t0; const __v = __fn(); const __d = __st.clock - __t0; if (__d < __bestD) {{ __bestD = __d; __bestV = __v; }} }} __st.clock = __t0 + __bestD; return __bestV; }} return {first}; }})();\n",
                        ts_ident(name)
                    ));
                }
            }
            CheckedStmtKind::Discard(e) | CheckedStmtKind::Consume(e) => {
                let val = self.emit_expr(e, &mut prelude);
                self.emit_prelude(&prelude, indent);
                self.out.push_str(&format!("{}void ({});\n", pad, val));
            }
            CheckedStmtKind::Expr(e) => {
                let val = self.emit_expr(e, &mut prelude);
                self.emit_prelude(&prelude, indent);
                self.out.push_str(&format!("{}{};\n", pad, val));
            }
        }
    }

    fn emit_ts_pattern_step(
        &mut self,
        pat: &CheckedPattern,
        target: &str,
        matched: &str,
        guard: Option<&CheckedExpr>,
        body: &[CheckedStmt],
        indent: usize,
    ) {
        let queue = vec![(pat.clone(), target.to_string())];
        self.emit_ts_pattern_queue(&queue, matched, guard, body, indent);
    }

    fn emit_ts_pattern_queue(
        &mut self,
        queue: &[(CheckedPattern, String)],
        matched: &str,
        guard: Option<&CheckedExpr>,
        body: &[CheckedStmt],
        indent: usize,
    ) {
        let pad = "  ".repeat(indent);
        let Some(((pat, target), rest)) = queue.split_first() else {
            if let Some(g) = guard {
                let mut g_prelude = Vec::new();
                let g_expr = self.emit_expr(g, &mut g_prelude);
                self.emit_prelude(&g_prelude, indent);
                self.out.push_str(&format!("{}if ({}) {{\n", pad, g_expr));
                self.out
                    .push_str(&format!("{}  {} = true;\n", pad, matched));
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
                self.emit_ts_pattern_queue(rest, matched, guard, body, indent);
            }
            CheckedPattern::Bind { name, .. } => {
                if name != "_" {
                    self.out.push_str(&format!(
                        "{}const {} = {};\n",
                        pad,
                        ts_ident(name),
                        target
                    ));
                }
                self.emit_ts_pattern_queue(rest, matched, guard, body, indent);
            }
            CheckedPattern::IntLit(v) => {
                self.out
                    .push_str(&format!("{}if ({} === {}) {{\n", pad, target, v));
                self.emit_ts_pattern_queue(rest, matched, guard, body, indent + 1);
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedPattern::DecimalLit(v) => {
                self.out.push_str(&format!(
                    "{}if ({} === {}) {{\n",
                    pad,
                    target,
                    format_float(*v)
                ));
                self.emit_ts_pattern_queue(rest, matched, guard, body, indent + 1);
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedPattern::BoolLit(b) => {
                self.out.push_str(&format!(
                    "{}if ({} === {}) {{\n",
                    pad,
                    target,
                    if *b { "true" } else { "false" }
                ));
                self.emit_ts_pattern_queue(rest, matched, guard, body, indent + 1);
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedPattern::StringLit(s) => {
                self.out.push_str(&format!(
                    "{}if ({} === {}) {{\n",
                    pad,
                    target,
                    escape_string_literal(s)
                ));
                self.emit_ts_pattern_queue(rest, matched, guard, body, indent + 1);
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedPattern::None => {
                self.out
                    .push_str(&format!("{}if (!{}.some) {{\n", pad, target));
                self.emit_ts_pattern_queue(rest, matched, guard, body, indent + 1);
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedPattern::Some(inner) => {
                self.out
                    .push_str(&format!("{}if ({}.some) {{\n", pad, target));
                let next_var = self.fresh_tmp("p");
                self.out.push_str(&format!(
                    "{}  const {} = {}.value;\n",
                    pad, next_var, target
                ));
                let mut next_q = vec![((**inner).clone(), next_var)];
                next_q.extend_from_slice(rest);
                self.emit_ts_pattern_queue(&next_q, matched, guard, body, indent + 1);
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedPattern::Ok(inner) => {
                self.out
                    .push_str(&format!("{}if ({}.isOk()) {{\n", pad, target));
                let next_var = self.fresh_tmp("p");
                self.out.push_str(&format!(
                    "{}  const {} = {}.value;\n",
                    pad, next_var, target
                ));
                let mut next_q = vec![((**inner).clone(), next_var)];
                next_q.extend_from_slice(rest);
                self.emit_ts_pattern_queue(&next_q, matched, guard, body, indent + 1);
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedPattern::Error(inner) => {
                self.out
                    .push_str(&format!("{}if ({}.isErr()) {{\n", pad, target));
                let next_var = self.fresh_tmp("p");
                self.out.push_str(&format!(
                    "{}  const {} = {}.error;\n",
                    pad, next_var, target
                ));
                let mut next_q = vec![((**inner).clone(), next_var)];
                next_q.extend_from_slice(rest);
                self.emit_ts_pattern_queue(&next_q, matched, guard, body, indent + 1);
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedPattern::Variant {
                variant_name,
                fields,
                ..
            } => {
                self.out.push_str(&format!(
                    "{}if ({}.kind === {}) {{\n",
                    pad,
                    target,
                    escape_string_literal(variant_name)
                ));
                let mut next_q = Vec::with_capacity(fields.len() + rest.len());
                for (fname, _, fpat) in fields {
                    if matches!(fpat, CheckedPattern::Wildcard) {
                        continue;
                    }
                    let fv = self.fresh_tmp("p");
                    self.out.push_str(&format!(
                        "{}  const {} = {}.{};\n",
                        pad,
                        fv,
                        target,
                        ts_ident(fname)
                    ));
                    next_q.push((fpat.clone(), fv));
                }
                next_q.extend_from_slice(rest);
                self.emit_ts_pattern_queue(&next_q, matched, guard, body, indent + 1);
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
                        "{}const {} = {}.{};\n",
                        pad,
                        fv,
                        target,
                        ts_ident(fname)
                    ));
                    next_q.push((fpat.clone(), fv));
                }
                next_q.extend_from_slice(rest);
                self.emit_ts_pattern_queue(&next_q, matched, guard, body, indent);
            }
            CheckedPattern::List {
                elem_ty,
                elements,
                rest: rest_bind,
            } => {
                let cmp = if rest_bind.is_some() { ">=" } else { "===" };
                self.out.push_str(&format!(
                    "{}if ({}.length {} {}) {{\n",
                    pad,
                    target,
                    cmp,
                    elements.len()
                ));
                let elem_ts = self.ts_type(elem_ty);
                let mut next_q = Vec::with_capacity(elements.len() + rest.len());
                for (i, epat) in elements.iter().enumerate() {
                    if matches!(epat, CheckedPattern::Wildcard) {
                        continue;
                    }
                    let ev = self.fresh_tmp("p");
                    self.out.push_str(&format!(
                        "{}  const {}: {} = {}[{}]!;
",
                        pad, ev, elem_ts, target, i
                    ));
                    next_q.push((epat.clone(), ev));
                }
                if let Some(rname) = rest_bind
                    && rname != "_"
                {
                    self.out.push_str(&format!(
                        "{}  const {} = {}.slice({});\n",
                        pad,
                        ts_ident(rname),
                        target,
                        elements.len()
                    ));
                }
                next_q.extend_from_slice(rest);
                self.emit_ts_pattern_queue(&next_q, matched, guard, body, indent + 1);
                self.out.push_str(&format!("{}}}\n", pad));
            }
            CheckedPattern::Or(alts) => {
                for alt in alts {
                    let mut next_q = vec![(alt.clone(), target.clone())];
                    next_q.extend_from_slice(rest);
                    self.emit_ts_pattern_queue(&next_q, matched, guard, body, indent);
                }
            }
        }
    }

    fn clone_if_collection(&self, expr: String, ty: &Type) -> String {
        match ty {
            Type::List(_) => format!("clarityCloneList({})", expr),
            Type::Map(_, _) => format!("clarityCloneMap({})", expr),
            _ => expr,
        }
    }

    fn emit_expr(&mut self, expr: &CheckedExpr, prelude: &mut Vec<String>) -> String {
        match &expr.kind {
            CheckedExprKind::IntLit(v) => v.to_string(),
            CheckedExprKind::DecimalLit(v) => format_float(*v),
            CheckedExprKind::BoolLit(v) => if *v { "true" } else { "false" }.to_string(),
            CheckedExprKind::StringLit(s) => escape_string_literal(s),
            CheckedExprKind::InterpolatedString(parts) => {
                let mut out = String::from("`");
                for p in parts {
                    match p {
                        CheckedStringPart::Literal(lit) => {
                            for ch in lit.chars() {
                                match ch {
                                    '\\' => out.push_str("\\\\"),
                                    '`' => out.push_str("\\`"),
                                    '$' => out.push_str("\\$"),
                                    '\n' => out.push_str("\\n"),
                                    '\r' => out.push_str("\\r"),
                                    '\t' => out.push_str("\\t"),
                                    c => out.push(c),
                                }
                            }
                        }
                        CheckedStringPart::Expr(e) => {
                            let v = self.emit_expr(e, prelude);
                            out.push_str("${");
                            out.push_str(&v);
                            out.push('}');
                        }
                    }
                }
                out.push('`');
                out
            }
            CheckedExprKind::LocalVar(name) => ts_ident(name),
            CheckedExprKind::SelfField(name) => format!("this.{}", ts_ident(name)),
            CheckedExprKind::ClassRef { name, .. } => ts_ident(name),
            CheckedExprKind::ClassMethodCall {
                receiver,
                method_name,
                args,
                ..
            } => {
                let recv = self.emit_expr(receiver, prelude);
                let ra: Vec<String> = args.iter().map(|a| self.emit_expr(a, prelude)).collect();
                format!("{}.{}({})", recv, ts_ident(method_name), ra.join(", "))
            }
            CheckedExprKind::Await(inner) => {
                format!("(await {})", self.emit_expr(inner, prelude))
            }
            CheckedExprKind::ObjectLit(fields) => {
                let fs: Vec<String> = fields
                    .iter()
                    .map(|(k, v)| format!("{}: {}", ts_ident(k), self.emit_expr(v, prelude)))
                    .collect();
                format!("({{ {} }})", fs.join(", "))
            }
            CheckedExprKind::TargetCast {
                expr: inner,
                target_type,
            } => {
                format!("({} as {})", self.emit_expr(inner, prelude), target_type)
            }
            CheckedExprKind::HostSymbol { local_name, .. } => ts_ident(local_name),
            CheckedExprKind::HostMember {
                target_expr,
                member,
                ..
            } => {
                format!("{}.{}", self.emit_expr(target_expr, prelude), member)
            }
            CheckedExprKind::HostCall { callee, args, .. } => {
                let c = self.emit_expr(callee, prelude);
                let ra: Vec<String> = args.iter().map(|a| self.emit_expr(a, prelude)).collect();
                format!("{}({})", c, ra.join(", "))
            }
            CheckedExprKind::HostNew { callee, args, .. } => {
                let c = self.emit_expr(callee, prelude);
                let ra: Vec<String> = args.iter().map(|a| self.emit_expr(a, prelude)).collect();
                format!("new {}({})", c, ra.join(", "))
            }
            CheckedExprKind::FuncRef { module_id, name } => {
                ts_ident(self.resolve_local_fn_name(*module_id, name))
            }
            CheckedExprKind::ExternalFuncRef { name, .. } => {
                format!("__clarity_ext_{}", ts_ident(name))
            }
            CheckedExprKind::NoneLit => {
                if let Type::Optional(inner) = &expr.ty {
                    format!("clarityNone<{}>()", self.ts_type(inner))
                } else {
                    "clarityNone()".to_string()
                }
            }
            CheckedExprKind::ListLit(items) => {
                let vals: Vec<String> = items
                    .iter()
                    .map(|i| self.emit_expr(i, prelude))
                    .collect();
                format!("[{}]", vals.join(", "))
            }
            CheckedExprKind::MapLit(entries) => {
                let (k_ts, v_ts) = match &expr.ty {
                    Type::Map(k, v) => (self.ts_type(k), self.ts_type(v)),
                    _ => ("unknown".to_string(), "unknown".to_string()),
                };
                if entries.is_empty() {
                    format!("new Map<{}, {}>()", k_ts, v_ts)
                } else {
                    let pairs: Vec<String> = entries
                        .iter()
                        .map(|(k, v)| {
                            format!(
                                "[{}, {}]",
                                self.emit_expr(k, prelude),
                                self.emit_expr(v, prelude)
                            )
                        })
                        .collect();
                    format!("new Map<{}, {}>([{}])", k_ts, v_ts, pairs.join(", "))
                }
            }
            CheckedExprKind::RecordLit { fields, .. } => {
                let fs: Vec<String> = fields
                    .iter()
                    .map(|(n, e)| format!("{}: {}", ts_ident(n), self.emit_expr(e, prelude)))
                    .collect();
                format!("({{ {} }})", fs.join(", "))
            }
            CheckedExprKind::RecordUpdate { base, updates, .. } => {
                let b = self.emit_expr(base, prelude);
                let us: Vec<String> = updates
                    .iter()
                    .map(|(n, e)| format!("{}: {}", ts_ident(n), self.emit_expr(e, prelude)))
                    .collect();
                format!("({{ ...{}, {} }})", b, us.join(", "))
            }
            CheckedExprKind::ChoiceUnit { variant_name, .. } => {
                format!("({{ kind: {} }} as const)", escape_string_literal(variant_name))
            }
            CheckedExprKind::ChoiceConstruct {
                variant_name, args, ..
            } => {
                let mut fields = vec![format!("kind: {} as const", escape_string_literal(variant_name))];
                for (fname, fexpr) in args {
                    fields.push(format!("{}: {}", ts_ident(fname), self.emit_expr(fexpr, prelude)));
                }
                format!("({{ {} }})", fields.join(", "))
            }
            CheckedExprKind::FieldAccess { target, field } => {
                format!("{}.{}", self.emit_expr(target, prelude), ts_ident(field))
            }
            CheckedExprKind::CapabilityCall {
                capability,
                method,
                args,
                ..
            } => {
                let rendered_args: Vec<String> = args
                    .iter()
                    .map(|a| self.emit_expr(a, prelude))
                    .collect();
                format!(
                    "__cap_{}.{}({})",
                    capability.to_ascii_lowercase(),
                    ts_ident(method),
                    rendered_args.join(", ")
                )
            }
            CheckedExprKind::Call { callee, args } => {
                let mut rendered_args: Vec<String> = args
                    .iter()
                    .map(|a| self.emit_expr(a, prelude))
                    .collect();
                match callee {
                    CallTarget::ModuleFunc { module_id, name } => {
                        let call_name = self.resolve_local_fn_name(*module_id, name);
                        if let Some(target_fn) = self.program.modules[*module_id]
                            .functions
                            .iter()
                            .find(|f| f.name == *name)
                        {
                            for (cap_name, _) in &target_fn.runtime_caps {
                                rendered_args
                                    .push(format!("__cap_{}", cap_name.to_ascii_lowercase()));
                            }
                        }
                        format!("{}({})", ts_ident(call_name), rendered_args.join(", "))
                    }
                    CallTarget::External { name, .. } => {
                        format!("__clarity_ext_{}({})", ts_ident(name), rendered_args.join(", "))
                    }
                    CallTarget::CExtern {
                        library, symbol, ..
                    } => {
                        format!(
                            "(() => {{ throw new Error('C FFI {}::{} requires clarity compile'); }})()",
                            library, symbol
                        )
                    }
                    CallTarget::Indirect(e) => {
                        let f = self.emit_expr(e, prelude);
                        format!("({})({})", f, rendered_args.join(", "))
                    }
                    CallTarget::Builtin(b) => match b {
                        BuiltinFunc::Print => format!("console.log({})", rendered_args[0]),
                        BuiltinFunc::ReadFile => format!(
                            "((p: string) => {{ try {{ return require('node:fs').readFileSync(p, 'utf8'); }} catch {{ return ''; }} }})({})",
                            rendered_args[0]
                        ),
                        BuiltinFunc::WriteFile => format!(
                            "require('node:fs').writeFileSync({}, {}, 'utf8')",
                            rendered_args[0], rendered_args[1]
                        ),
                        BuiltinFunc::ClockMs => "Date.now()".to_string(),
                        BuiltinFunc::ServeHttpOnce => format!(
                            "((port: number, body: string) => {{ const net = require('node:net'); const resp = `HTTP/1.1 200 OK\\r\\nContent-Length: ${{Buffer.byteLength(body)}}\\r\\nConnection: close\\r\\n\\r\\n${{body}}`; const srv = net.createServer((sock: any) => {{ sock.once('data', () => {{ sock.end(resp, () => srv.close()); }}); }}); srv.listen(port, '127.0.0.1'); return Buffer.byteLength(resp); }})({}, {})",
                            rendered_args[0], rendered_args[1]
                        ),
                        BuiltinFunc::CReadI64
                        | BuiltinFunc::CWriteI64
                        | BuiltinFunc::CReadF64
                        | BuiltinFunc::CWriteF64
                        | BuiltinFunc::CReadU8
                        | BuiltinFunc::CWriteU8
                        | BuiltinFunc::CReadCStr => {
                            "(() => { throw new Error('C memory intrinsics require clarity compile'); })()".to_string()
                        }
                        BuiltinFunc::ToText => format!("String({})", rendered_args[0]),
                        BuiltinFunc::JsonEscape => {
                            format!("JSON.stringify({})", rendered_args[0])
                        }
                        BuiltinFunc::SqlEscape => {
                            format!("(\"'\" + String({}).replace(/'/g, \"''\") + \"'\")", rendered_args[0])
                        }
                        BuiltinFunc::ParseWhole => {
                            format!("clarityParseWhole({})", rendered_args[0])
                        }
                        BuiltinFunc::ParseDecimal => {
                            format!("clarityParseDecimal({})", rendered_args[0])
                        }
                        BuiltinFunc::SafeDivide => {
                            format!("claritySafeDivide({}, {})", rendered_args[0], rendered_args[1])
                        }
                        BuiltinFunc::Contains => match args[0].ty {
                            Type::Text => {
                                format!("({}).includes({})", rendered_args[0], rendered_args[1])
                            }
                            Type::List(_) => format!(
                                "clarityContainsList({}, {})",
                                rendered_args[0], rendered_args[1]
                            ),
                            Type::Map(_, _) => {
                                format!("({}).has({})", rendered_args[0], rendered_args[1])
                            }
                            _ => "false".to_string(),
                        },
                        BuiltinFunc::KeysOf => format!("clarityKeysOf({})", rendered_args[0]),
                        BuiltinFunc::Combine => format!("Result.combine({})", rendered_args[0]),
                        BuiltinFunc::Ok => {
                            if let Type::Result(ok_t, err_t) = &expr.ty
                                && !ok_t.contains_unknown()
                                && !err_t.contains_unknown()
                            {
                                format!(
                                    "ok<{}, {}>({})",
                                    self.ts_type(ok_t),
                                    self.ts_type(err_t),
                                    rendered_args[0]
                                )
                            } else {
                                format!("ok({})", rendered_args[0])
                            }
                        }
                        BuiltinFunc::Error => {
                            if let Type::Result(ok_t, err_t) = &expr.ty
                                && !ok_t.contains_unknown()
                                && !err_t.contains_unknown()
                            {
                                format!(
                                    "err<{}, {}>({})",
                                    self.ts_type(ok_t),
                                    self.ts_type(err_t),
                                    rendered_args[0]
                                )
                            } else {
                                format!("err({})", rendered_args[0])
                            }
                        }
                        BuiltinFunc::Some => format!("claritySome({})", rendered_args[0]),
                    },
                }
            }
            CheckedExprKind::Combinator {
                receiver,
                kind,
                arg,
            } => {
                let r = self.emit_expr(receiver, prelude);
                let a = self.emit_expr(arg, prelude);
                match kind {
                    CombinatorKind::ResultMap => format!("({}).map({})", r, a),
                    CombinatorKind::ResultAndThen => format!("({}).andThen({})", r, a),
                    CombinatorKind::ResultMapError => format!("({}).mapErr({})", r, a),
                    CombinatorKind::ResultOrElse => format!("({}).orElse({})", r, a),
                    CombinatorKind::ResultUnwrapOr => format!("({}).unwrapOr({})", r, a),
                    CombinatorKind::OptionMap => format!("clarityOptionMap({}, {})", r, a),
                    CombinatorKind::OptionAndThen => format!("clarityOptionAndThen({}, {})", r, a),
                    CombinatorKind::OptionUnwrapOr => {
                        format!("clarityOptionUnwrapOr({}, {})", r, a)
                    }
                    CombinatorKind::OptionOkOr => format!("clarityOptionOkOr({}, {})", r, a),
                }
            }
            CheckedExprKind::Lambda {
                params,
                ret_ty,
                body,
                ..
            } => {
                let ps = params
                    .iter()
                    .map(|(n, t)| {
                        if matches!(t, Type::Host { .. } | Type::Unknown) {
                            ts_ident(n)
                        } else {
                            format!("{}: {}", ts_ident(n), self.ts_type(t))
                        }
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                let ret_ann = if matches!(ret_ty, Type::Host { .. } | Type::Unknown) {
                    String::new()
                } else {
                    format!(": {}", self.ts_type(ret_ty))
                };
                match body {
                    CheckedLambdaBody::Expr(e) => {
                        let mut body_prelude = Vec::new();
                        let val = self.emit_expr(e, &mut body_prelude);
                        if body_prelude.is_empty() {
                            format!("(({}){} => {})", ps, ret_ann, val)
                        } else {
                            let pre = body_prelude.join(" ");
                            format!("(({}){} => {{ {} return {}; }})", ps, ret_ann, pre, val)
                        }
                    }
                    CheckedLambdaBody::Block(stmts) => {
                        let saved = std::mem::take(&mut self.out);
                        self.emit_stmts(stmts, 2);
                        let body_code = std::mem::replace(&mut self.out, saved);
                        format!("(({}){} => {{\n{}}})", ps, ret_ann, body_code)
                    }
                }
            }
            CheckedExprKind::Unary { op, expr: inner } => {
                let v = self.emit_expr(inner, prelude);
                match op {
                    UnaryOp::Neg => format!("(-({}))", v),
                    UnaryOp::Not => format!("(!({}))", v),
                }
            }
            CheckedExprKind::Binary { op, left, right } => {
                let l = self.emit_expr(left, prelude);
                let r = self.emit_expr(right, prelude);
                match op {
                    BinaryOp::Add => format!("({} + {})", l, r),
                    BinaryOp::Sub => format!("({} - {})", l, r),
                    BinaryOp::Mul => format!("({} * {})", l, r),
                    BinaryOp::Div => {
                        if left.ty == Type::Whole {
                            format!("clarityIntDiv({}, {})", l, r)
                        } else {
                            format!("({} / {})", l, r)
                        }
                    }
                    BinaryOp::Mod => format!("({} % {})", l, r),
                    BinaryOp::JoinText => format!("({} + {})", l, r),
                    BinaryOp::Eq => {
                        if left.ty.is_printable_scalar() {
                            format!("({} === {})", l, r)
                        } else {
                            format!("clarityEquals({}, {})", l, r)
                        }
                    }
                    BinaryOp::Neq => {
                        if left.ty.is_printable_scalar() {
                            format!("({} !== {})", l, r)
                        } else {
                            format!("(!clarityEquals({}, {}))", l, r)
                        }
                    }
                    BinaryOp::Lt => format!("({} < {})", l, r),
                    BinaryOp::Gt => format!("({} > {})", l, r),
                    BinaryOp::Lte => format!("({} <= {})", l, r),
                    BinaryOp::Gte => format!("({} >= {})", l, r),
                    BinaryOp::And => format!("({} && {})", l, r),
                    BinaryOp::Or => format!("({} || {})", l, r),
                }
            }
            CheckedExprKind::StateCheck { expr: inner, check } => {
                let v = self.emit_expr(inner, prelude);
                match check {
                    StateCheckKind::IsOk => format!("({}).isOk()", v),
                    StateCheckKind::IsError => format!("({}).isErr()", v),
                    StateCheckKind::IsSome => format!("({}).some", v),
                    StateCheckKind::IsNone => format!("(!({}).some)", v),
                }
            }
            CheckedExprKind::OrFail {
                expr: inner,
                in_generator,
                ..
            } => {
                let v = self.emit_expr(inner, prelude);
                let tmp = self.fresh_tmp("try");
                prelude.push(format!("const {} = {};", tmp, v));
                if *in_generator {
                    prelude.push(format!(
                        "if ({}.isErr()) {{ yield err({}.error); return; }}",
                        tmp, tmp
                    ));
                } else {
                    prelude.push(format!(
                        "if ({}.isErr()) {{ return err({}.error); }}",
                        tmp, tmp
                    ));
                }
                format!("{}.value", tmp)
            }
            CheckedExprKind::OrDefault {
                expr: inner,
                fallback,
                is_result,
            } => {
                let v = self.emit_expr(inner, prelude);
                let fb = self.emit_expr(fallback, prelude);
                if *is_result {
                    format!("({}).unwrapOr({})", v, fb)
                } else {
                    format!("clarityOptionUnwrapOr({}, {})", v, fb)
                }
            }
            CheckedExprKind::LengthOf(inner) => {
                let v = self.emit_expr(inner, prelude);
                match inner.ty {
                    Type::Text => format!("clarityTextLength({})", v),
                    Type::Map(_, _) => format!("({}).size", v),
                    _ => format!("({}).length", v),
                }
            }
            CheckedExprKind::ItemAt { index, list } => {
                let l = self.emit_expr(list, prelude);
                let i = self.emit_expr(index, prelude);
                format!("clarityItemAt({}, {})", l, i)
            }
            CheckedExprKind::ValueAt { key, map } => {
                let m = self.emit_expr(map, prelude);
                let k = self.emit_expr(key, prelude);
                format!("clarityValueAt({}, {})", m, k)
            }
            CheckedExprKind::Between {
                value,
                low,
                high,
                negated,
            } => {
                let v = self.emit_expr(value, prelude);
                let tmp = self.fresh_tmp("between");
                prelude.push(format!("const {} = {};", tmp, v));
                let l = self.emit_expr(low, prelude);
                let h = self.emit_expr(high, prelude);
                if *negated {
                    format!("(({0} < {1}) || ({0} > {2}))", tmp, l, h)
                } else {
                    format!("(({0} >= {1}) && ({0} <= {2}))", tmp, l, h)
                }
            }
            CheckedExprKind::Retry { call, policy } => {
                let action = self.prepare_task(call, prelude);
                let ty = self.ts_type(&expr.ty);
                let retries = policy.retries;
                let start = policy
                    .timeout
                    .as_ref()
                    .map(|(n, _)| format!("const __end = performance.now() + {n};"))
                    .unwrap_or_default();
                let deadline = policy
                    .timeout
                    .as_ref()
                    .map(|(_, failure)| {
                        format!(
                            "if (performance.now() >= __end) return {};",
                            self.emit_expr(failure, prelude)
                        )
                    })
                    .unwrap_or_default();
                let delay = if policy.timeout.is_some() {
                    format!("Math.min({}, __end - performance.now())", policy.wait_ms)
                } else {
                    policy.wait_ms.to_string()
                };
                let wait = if policy.wait_ms == 0 {
                    String::new()
                } else {
                    format!("await new Promise<void>(resolve => setTimeout(resolve, {delay}));")
                };
                format!(
                    "(await (async (): Promise<{ty}> => {{
                    {start}
                    for (let __attempt = 0;; __attempt++) {{
                        {deadline}
                        const __result = await {action};
                        {deadline}
                        if (__result.isOk() || __attempt >= {retries}) return __result;
                        {wait}
                    }}
                }})())"
                )
            }
            CheckedExprKind::Batch {
                list,
                item,
                call,
                limit,
            } => {
                let source = self.emit_expr(list, prelude);
                let ty = self.ts_type(&expr.ty);
                let v = ts_ident(item);
                let mut pre = vec![];
                let action = self.emit_expr(call, &mut pre);
                let args = pre.join(" ");
                format!("(await (async () => {{
                    const __src = {source};
                    const __out: {ty} = [];
                    for (let __i = 0; __i < __src.length; __i += {limit}) {{
                        const __batch = await Promise.allSettled(__src.slice(__i, __i + {limit}).map(async ({v}) => {{ {args} return {action}; }}));
                        for (const __r of __batch) {{
                            if (__r.status === 'rejected') throw __r.reason;
                            __out.push(__r.value);
                        }}
                    }}
                    return __out;
                }})())")
            }
            CheckedExprKind::Rows {
                list,
                filters,
                order,
                take,
            } => {
                let src = self.emit_expr(list, prelude);
                let limit = take
                    .as_ref()
                    .map(|t| self.emit_expr(t, prelude))
                    .unwrap_or_else(|| "Infinity".into());
                let v = ts_ident(crate::ast::QUERY_ROW);
                let ty = self.ts_type(&list.ty);
                let mut checks = String::new();
                for f in filters {
                    let mut pre = vec![];
                    let cond = self.emit_expr(f, &mut pre);
                    checks.push_str(&format!("{} if (!({cond})) continue; ", pre.join(" ")));
                }
                let mut finish = "return __rows;".to_string();
                let mut stop = "if (__rows.length >= __limit) break;";
                if let Some((field, desc)) = order {
                    let k = ts_ident(field);
                    let (a, b) = if *desc { ("b", "a") } else { ("a", "b") };
                    finish = format!(
                        "return __rows.sort((a,b) => {a}.{k} < {b}.{k} ? -1 : {a}.{k} > {b}.{k} ? 1 : 0).slice(0,__limit);"
                    );
                    stop = "";
                }
                format!(
                    "((__src:{ty}, __limit:number) => {{ const __rows:{ty} = []; if (__limit <= 0) return __rows; for (const {v} of __src) {{ {checks} __rows.push({v}); {stop} }} {finish} }})({src},{limit})"
                )
            }
            CheckedExprKind::Distinct(list) => {
                format!("Array.from(new Set({}))", self.emit_expr(list, prelude))
            }
            CheckedExprKind::OptionalField {
                target,
                field,
                flatten,
            } => {
                let op = if *flatten {
                    "clarityOptionAndThen"
                } else {
                    "clarityOptionMap"
                };
                format!(
                    "{op}({}, __v => __v.{})",
                    self.emit_expr(target, prelude),
                    ts_ident(field)
                )
            }
            CheckedExprKind::Clamp { value, low, high } => format!(
                "((x:number,l:number,h:number)=>Math.min(Math.max(x,l),h))({},{},{})",
                self.emit_expr(value, prelude),
                self.emit_expr(low, prelude),
                self.emit_expr(high, prelude)
            ),
            CheckedExprKind::Round(value) => {
                format!("Math.round({})", self.emit_expr(value, prelude))
            }
            CheckedExprKind::Percent {
                value,
                rate,
                subtract,
            } => {
                let op = if *subtract { "-" } else { "+" };
                format!(
                    "((n:bigint)=>Number((n + (n < 0n ? -49n : 50n)) / 100n))(BigInt({}) * (100n {op} BigInt({})))",
                    self.emit_expr(value, prelude),
                    self.emit_expr(rate, prelude)
                )
            }
            CheckedExprKind::LastOf(list) => {
                let l = self.emit_expr(list, prelude);
                let tmp = self.fresh_tmp("last");
                prelude.push(format!("const {} = {};", tmp, l));
                format!(
                    "({0}.length > 0 ? claritySome({0}[{0}.length - 1]!) : clarityNone())",
                    tmp
                )
            }
            CheckedExprKind::FilterList {
                item_var,
                list,
                predicate,
                ..
            } => {
                let l = self.emit_expr(list, prelude);
                let mut pred_pre = Vec::new();
                let p = self.emit_expr(predicate, &mut pred_pre);
                let v = ts_ident(item_var);
                if pred_pre.is_empty() {
                    format!("({}).filter(({}) => ({}))", l, v, p)
                } else {
                    format!(
                        "({}).filter(({}) => {{ {} return {}; }})",
                        l,
                        v,
                        pred_pre.join(" "),
                        p
                    )
                }
            }
            CheckedExprKind::MapList {
                item_var,
                list,
                transform,
                ..
            } => {
                let l = self.emit_expr(list, prelude);
                let mut tr_pre = Vec::new();
                let tr = self.emit_expr(transform, &mut tr_pre);
                let v = ts_ident(item_var);
                if tr_pre.is_empty() {
                    format!("({}).map(({}) => ({}))", l, v, tr)
                } else {
                    format!(
                        "({}).map(({}) => {{ {} return {}; }})",
                        l,
                        v,
                        tr_pre.join(" "),
                        tr
                    )
                }
            }
            CheckedExprKind::SumOf { list, .. } => {
                let l = self.emit_expr(list, prelude);
                format!("({}).reduce((__acc, __x) => __acc + __x, 0)", l)
            }
            CheckedExprKind::JoinText { list, sep } => {
                let l = self.emit_expr(list, prelude);
                let s = self.emit_expr(sep, prelude);
                format!("({}).join({})", l, s)
            }
            CheckedExprKind::IfExpr {
                condition,
                then_expr,
                else_expr,
            } => {
                let c = self.emit_expr(condition, prelude);
                let t = self.emit_expr(then_expr, prelude);
                let e = self.emit_expr(else_expr, prelude);
                format!("({} ? {} : {})", c, t, e)
            }
            CheckedExprKind::IfNarrow {
                subject,
                binding,
                is_result,
                guard,
                then_expr,
                else_expr,
            } => {
                let s = self.emit_expr(subject, prelude);
                let b = ts_ident(binding);
                let mut g_pre = Vec::new();
                let g_str = guard.as_ref().map(|g| self.emit_expr(g, &mut g_pre));
                let mut t_pre = Vec::new();
                let t = self.emit_expr(then_expr, &mut t_pre);
                let mut e_pre = Vec::new();
                let e = self.emit_expr(else_expr, &mut e_pre);
                let check_cond = if *is_result { "__s.isOk()" } else { "__s.some" };
                let inner_then = if let Some(g) = g_str {
                    format!(
                        "{} if ({}) {{ {} return {}; }}",
                        g_pre.join(" "),
                        g,
                        t_pre.join(" "),
                        t
                    )
                } else {
                    format!("{} return {};", t_pre.join(" "), t)
                };
                format!(
                    "((__s) => {{ if ({}) {{ const {} = __s.value; {} }} {} return {}; }})({})",
                    check_cond,
                    b,
                    inner_then,
                    e_pre.join(" "),
                    e,
                    s
                )
            }
            CheckedExprKind::Resume(arg) => {
                let a = self.emit_expr(arg, prelude);
                format!("__resume({})", a)
            }
            CheckedExprKind::Handle {
                capabilities,
                bindings,
                body,
            } => {
                let handled_caps: std::collections::BTreeSet<String> =
                    capabilities.iter().cloned().collect();
                let res_ty = self.ts_type(&expr.ty);
                let mut code = format!("((): {} => {{\n", res_ty);
                for binding in bindings {
                    if binding.handlers.is_empty() {
                        continue;
                    }
                    code.push_str(&format!(
                        "  const __cap_{}: {}__EffectHandler<{}> = {{\n",
                        binding.capability.to_ascii_lowercase(),
                        ts_ident(&binding.capability),
                        res_ty
                    ));
                    let cap_def = binding
                        .module_id
                        .and_then(|mid| {
                            self.program.modules[mid]
                                .capabilities
                                .iter()
                                .find(|c| c.name == binding.capability)
                        });
                    for h in &binding.handlers {
                        let op_ret = cap_def
                            .and_then(|c| c.methods.iter().find(|m| m.name == h.name))
                            .map(|m| m.return_type.clone())
                            .unwrap_or(Type::Unknown);
                        let mut ps: Vec<String> = h
                            .params
                            .iter()
                            .map(|(n, t)| format!("{}: {}", ts_ident(n), self.ts_type(t)))
                            .collect();
                        if op_ret == Type::Nothing {
                            ps.push(format!("__resume: () => {}", res_ty));
                        } else {
                            ps.push(format!(
                                "__resume: (__v: {}) => {}",
                                self.ts_type(&op_ret),
                                res_ty
                            ));
                        }
                        let saved_out = std::mem::take(&mut self.out);
                        self.emit_stmts(&h.body, 2);
                        let hbody_str = std::mem::replace(&mut self.out, saved_out);
                        code.push_str(&format!(
                            "    {}({}): {} {{\n{}    }},\n",
                            ts_ident(&h.name),
                            ps.join(", "),
                            res_ty,
                            hbody_str
                        ));
                    }
                    code.push_str("  };\n");
                }
                let id_k = if expr.ty == Type::Nothing {
                    "() => {}".to_string()
                } else {
                    format!("(__v: {}) => __v", res_ty)
                };
                let body_cps = self.emit_cps_stmts_ts(
                    body,
                    &handled_caps,
                    &id_k,
                    expr.ty == Type::Nothing,
                    true,
                );
                code.push_str(&format!("  {}\n}})()", body_cps));
                code
            }
        }
    }

    fn emit_cps_stmts_ts(
        &mut self,
        stmts: &[CheckedStmt],
        handled_caps: &std::collections::BTreeSet<String>,
        k_expr: &str,
        ret_is_void: bool,
        allow_tail_expr: bool,
    ) -> String {
        if stmts.is_empty() {
            return if ret_is_void {
                format!("return ({})();", k_expr)
            } else {
                format!("return ({})(undefined as never);", k_expr)
            };
        }
        let first = &stmts[0];
        let rest = &stmts[1..];
        match &first.kind {
            CheckedStmtKind::Return(Some(e)) => self.emit_cps_expr_ts(e, handled_caps, &|_, v| {
                format!("return ({})({});", k_expr, v)
            }),
            CheckedStmtKind::Return(None) => format!("return ({})();", k_expr),
            CheckedStmtKind::Let {
                name,
                mutable,
                value,
                ..
            } => {
                let kw = if *mutable { "let" } else { "const" };
                let is_discard = name == "_";
                let ident = ts_ident(name);
                self.emit_cps_expr_ts(value, handled_caps, &|this, v| {
                    let tail =
                        this.emit_cps_stmts_ts(rest, handled_caps, k_expr, ret_is_void, allow_tail_expr);
                    if is_discard {
                        format!("void ({}); {}", v, tail)
                    } else {
                        format!("{} {} = {}; {}", kw, ident, v, tail)
                    }
                })
            }
            CheckedStmtKind::Set { name, value } => {
                let ident = ts_ident(name);
                self.emit_cps_expr_ts(value, handled_caps, &|this, v| {
                    let tail =
                        this.emit_cps_stmts_ts(rest, handled_caps, k_expr, ret_is_void, allow_tail_expr);
                    format!("{} = {}; {}", ident, v, tail)
                })
            }
            CheckedStmtKind::If {
                condition,
                then_stmts,
                else_stmts,
            } => self.emit_cps_expr_ts(condition, handled_caps, &|this, c| {
                if rest.is_empty() {
                    let t = this.emit_cps_stmts_ts(
                        then_stmts,
                        handled_caps,
                        k_expr,
                        ret_is_void,
                        allow_tail_expr,
                    );
                    if let Some(es) = else_stmts {
                        let e = this.emit_cps_stmts_ts(
                            es,
                            handled_caps,
                            k_expr,
                            ret_is_void,
                            allow_tail_expr,
                        );
                        format!("if ({}) {{ {} }} else {{ {} }}", c, t, e)
                    } else {
                        format!("if ({}) {{ {} }}", c, t)
                    }
                } else {
                    let join = this.fresh_tmp("join");
                    let tail = this.emit_cps_stmts_ts(
                        rest,
                        handled_caps,
                        k_expr,
                        ret_is_void,
                        allow_tail_expr,
                    );
                    let t_cont = if crate::codegen::stmts_always_return(then_stmts) {
                        this.emit_cps_stmts_ts(then_stmts, handled_caps, k_expr, ret_is_void, false)
                    } else {
                        let mut merged = then_stmts.to_vec();
                        let _ = &mut merged;
                        this.emit_cps_branch_with_join_ts(
                            then_stmts,
                            handled_caps,
                            k_expr,
                            &join,
                        )
                    };
                    let e_cont = if let Some(es) = else_stmts {
                        if crate::codegen::stmts_always_return(es) {
                            this.emit_cps_stmts_ts(es, handled_caps, k_expr, ret_is_void, false)
                        } else {
                            this.emit_cps_branch_with_join_ts(es, handled_caps, k_expr, &join)
                        }
                    } else {
                        format!("return {}();", join)
                    };
                    format!(
                        "const {} = () => {{ {} }}; if ({}) {{ {} }} else {{ {} }}",
                        join, tail, c, t_cont, e_cont
                    )
                }
            }),
            CheckedStmtKind::Expr(e) if rest.is_empty() && allow_tail_expr && !ret_is_void => {
                self.emit_cps_expr_ts(e, handled_caps, &|_, v| {
                    format!("return ({})({});", k_expr, v)
                })
            }
            CheckedStmtKind::Expr(e)
            | CheckedStmtKind::Discard(e)
            | CheckedStmtKind::Consume(e) => {
                self.emit_cps_expr_ts(e, handled_caps, &|this, v| {
                    let tail =
                        this.emit_cps_stmts_ts(rest, handled_caps, k_expr, ret_is_void, allow_tail_expr);
                    format!("void ({}); {}", v, tail)
                })
            }
            _ => {
                let saved_out = std::mem::take(&mut self.out);
                self.emit_stmt(first, 0);
                let stmt_str = std::mem::replace(&mut self.out, saved_out);
                let tail =
                    self.emit_cps_stmts_ts(rest, handled_caps, k_expr, ret_is_void, allow_tail_expr);
                format!("{} {}", stmt_str.trim(), tail)
            }
        }
    }

    fn emit_cps_branch_with_join_ts(
        &mut self,
        stmts: &[CheckedStmt],
        handled_caps: &std::collections::BTreeSet<String>,
        k_expr: &str,
        join_fn: &str,
    ) -> String {
        if stmts.is_empty() {
            return format!("return {}();", join_fn);
        }
        let first = &stmts[0];
        let rest = &stmts[1..];
        match &first.kind {
            CheckedStmtKind::Return(Some(e)) => self.emit_cps_expr_ts(e, handled_caps, &|_, v| {
                format!("return ({})({});", k_expr, v)
            }),
            CheckedStmtKind::Return(None) => format!("return ({})();", k_expr),
            CheckedStmtKind::Let {
                name,
                mutable,
                value,
                ..
            } => {
                let kw = if *mutable { "let" } else { "const" };
                let is_discard = name == "_";
                let ident = ts_ident(name);
                self.emit_cps_expr_ts(value, handled_caps, &|this, v| {
                    let tail = this.emit_cps_branch_with_join_ts(rest, handled_caps, k_expr, join_fn);
                    if is_discard {
                        format!("void ({}); {}", v, tail)
                    } else {
                        format!("{} {} = {}; {}", kw, ident, v, tail)
                    }
                })
            }
            CheckedStmtKind::Set { name, value } => {
                let ident = ts_ident(name);
                self.emit_cps_expr_ts(value, handled_caps, &|this, v| {
                    let tail = this.emit_cps_branch_with_join_ts(rest, handled_caps, k_expr, join_fn);
                    format!("{} = {}; {}", ident, v, tail)
                })
            }
            CheckedStmtKind::Expr(e)
            | CheckedStmtKind::Discard(e)
            | CheckedStmtKind::Consume(e) => {
                self.emit_cps_expr_ts(e, handled_caps, &|this, v| {
                    let tail = this.emit_cps_branch_with_join_ts(rest, handled_caps, k_expr, join_fn);
                    format!("void ({}); {}", v, tail)
                })
            }
            _ => {
                let saved_out = std::mem::take(&mut self.out);
                self.emit_stmt(first, 0);
                let stmt_str = std::mem::replace(&mut self.out, saved_out);
                let tail = self.emit_cps_branch_with_join_ts(rest, handled_caps, k_expr, join_fn);
                format!("{} {}", stmt_str.trim(), tail)
            }
        }
    }

    fn emit_cps_expr_ts(
        &mut self,
        expr: &CheckedExpr,
        handled_caps: &std::collections::BTreeSet<String>,
        cont: &dyn Fn(&mut Self, String) -> String,
    ) -> String {
        if !crate::codegen::expr_needs_cps(self.program, expr, handled_caps) {
            let mut pre = Vec::new();
            let v = self.emit_expr(expr, &mut pre);
            let pre_s = if pre.is_empty() {
                String::new()
            } else {
                format!("{} ", pre.join(" "))
            };
            return format!("{}{}", pre_s, cont(self, v));
        }
        match &expr.kind {
            CheckedExprKind::CapabilityCall {
                capability,
                method,
                args,
                ..
            } => {
                let cap_lower = capability.to_ascii_lowercase();
                let mname = ts_ident(method);
                let res_var = self.fresh_tmp("eff");
                let res_ty = self.ts_type(&expr.ty);
                let is_void = expr.ty == Type::Nothing;
                self.emit_cps_args_ts(args, handled_caps, Vec::new(), &|this, mut vals| {
                    let cont_body = cont(this, res_var.clone());
                    let k_cb = if is_void {
                        format!("() => {{ {} }}", cont_body)
                    } else {
                        format!("({}: {}) => {{ {} }}", res_var, res_ty, cont_body)
                    };
                    vals.push(k_cb);
                    format!("return __cap_{}.{}({});", cap_lower, mname, vals.join(", "))
                })
            }
            CheckedExprKind::Call {
                callee: CallTarget::ModuleFunc { module_id, name },
                args,
            } => {
                let call_name = self.resolve_local_fn_name(*module_id, name).to_string();
                let runtime_caps: Vec<String> = self.program.modules[*module_id]
                    .functions
                    .iter()
                    .find(|f| f.name == *name)
                    .map(|f| f.runtime_caps.iter().map(|(c, _)| c.clone()).collect())
                    .unwrap_or_default();
                let res_var = self.fresh_tmp("eff");
                let res_ty = self.ts_type(&expr.ty);
                let is_void = expr.ty == Type::Nothing;
                self.emit_cps_args_ts(args, handled_caps, Vec::new(), &|this, mut vals| {
                    for c in &runtime_caps {
                        vals.push(format!("__cap_{}", c.to_ascii_lowercase()));
                    }
                    let cont_body = cont(this, res_var.clone());
                    let k_cb = if is_void {
                        format!("() => {{ {} }}", cont_body)
                    } else {
                        format!("({}: {}) => {{ {} }}", res_var, res_ty, cont_body)
                    };
                    vals.push(k_cb);
                    format!("return {}__cps({});", ts_ident(&call_name), vals.join(", "))
                })
            }
            CheckedExprKind::Binary { op, left, right } => {
                let op = *op;
                self.emit_cps_expr_ts(left, handled_caps, &|this, lhs| match op {
                    BinaryOp::And => {
                        let r_code = this.emit_cps_expr_ts(right, handled_caps, cont);
                        let f_code = cont(this, "false".to_string());
                        format!("if ({}) {{ {} }} else {{ {} }}", lhs, r_code, f_code)
                    }
                    BinaryOp::Or => {
                        let t_code = cont(this, "true".to_string());
                        let r_code = this.emit_cps_expr_ts(right, handled_caps, cont);
                        format!("if ({}) {{ {} }} else {{ {} }}", lhs, t_code, r_code)
                    }
                    _ => this.emit_cps_expr_ts(right, handled_caps, &|this2, rhs| {
                        let combined = match op {
                            BinaryOp::Add | BinaryOp::JoinText => format!("({} + {})", lhs, rhs),
                            BinaryOp::Sub => format!("({} - {})", lhs, rhs),
                            BinaryOp::Mul => format!("({} * {})", lhs, rhs),
                            BinaryOp::Div => format!("Math.trunc({} / {})", lhs, rhs),
                            BinaryOp::Mod => format!("({} % {})", lhs, rhs),
                            BinaryOp::Eq => format!("({} === {})", lhs, rhs),
                            BinaryOp::Neq => format!("({} !== {})", lhs, rhs),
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
                self.emit_cps_expr_ts(inner, handled_caps, &|this, v| {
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
            } => self.emit_cps_expr_ts(condition, handled_caps, &|this, cond| {
                let t = this.emit_cps_expr_ts(then_expr, handled_caps, cont);
                let e = this.emit_cps_expr_ts(else_expr, handled_caps, cont);
                format!("if ({}) {{ {} }} else {{ {} }}", cond, t, e)
            }),
            _ => {
                let mut pre = Vec::new();
                let v = self.emit_expr(expr, &mut pre);
                cont(self, v)
            }
        }
    }

    fn emit_cps_args_ts(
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
        self.emit_cps_expr_ts(first, handled_caps, &|this, v| {
            let mut next = acc.clone();
            next.push(v);
            this.emit_cps_args_ts(rest, handled_caps, next, cont)
        })
    }
}

fn collect_module_external_local_types(
    module: &CheckedModule,
    out: &mut BTreeMap<usize, BTreeSet<String>>,
) {
    let self_id = module.id;
    for rec in &module.records {
        for (_, t) in &rec.fields {
            collect_local_types_in_type(t, self_id, out);
        }
    }
    for ch in &module.choices {
        for v in &ch.variants {
            for (_, t) in &v.fields {
                collect_local_types_in_type(t, self_id, out);
            }
        }
    }
    for cls in &module.classes {
        for f in &cls.injected_fields {
            collect_local_types_in_type(&f.ty, self_id, out);
        }
        for m in &cls.methods {
            for p in &m.params {
                collect_local_types_in_type(&p.ty, self_id, out);
            }
            collect_local_types_in_type(&m.return_type, self_id, out);
            collect_local_types_in_stmts(&m.body, self_id, out);
        }
    }
    for cap in &module.capabilities {
        for m in &cap.methods {
            for (_, t) in &m.params {
                collect_local_types_in_type(t, self_id, out);
            }
            collect_local_types_in_type(&m.return_type, self_id, out);
        }
    }
    for func in &module.functions {
        for (_, t) in &func.params {
            collect_local_types_in_type(t, self_id, out);
        }
        for (cap_name, cap_mod_id) in &func.runtime_caps {
            if *cap_mod_id != self_id {
                out.entry(*cap_mod_id)
                    .or_default()
                    .insert(cap_name.clone());
            }
        }
        collect_local_types_in_type(&func.return_type, self_id, out);
        match &func.body {
            CheckedFunctionBody::Portable(s) => collect_local_types_in_stmts(s, self_id, out),
            CheckedFunctionBody::TargetSpecific(map) => {
                if let Some(s) = map.get(&Target::TypeScript) {
                    collect_local_types_in_stmts(s, self_id, out);
                }
            }
        }
    }
    for test in &module.tests {
        collect_local_types_in_stmts(&test.body, self_id, out);
    }
}

fn format_ts_type_params(params: &[String]) -> String {
    if params.is_empty() {
        String::new()
    } else {
        format!("<{}>", params.join(", "))
    }
}

fn collect_local_types_in_type(
    ty: &Type,
    self_id: usize,
    out: &mut BTreeMap<usize, BTreeSet<String>>,
) {
    match ty {
        Type::Record { module_id, name, type_args }
        | Type::Choice { module_id, name, type_args }
        | Type::Class { module_id, name, type_args } => {
            if *module_id != self_id {
                out.entry(*module_id).or_default().insert(name.clone());
            }
            for ta in type_args {
                collect_local_types_in_type(ta, self_id, out);
            }
        }
        Type::External { type_args, .. } => {
            for ta in type_args {
                collect_local_types_in_type(ta, self_id, out);
            }
        }
        Type::TemplateLiteral(parts) => {
            for p in parts {
                if let CheckedTemplateTypePart::Type(t) = p {
                    collect_local_types_in_type(t, self_id, out);
                }
            }
        }
        Type::List(t) | Type::Optional(t) | Type::Future(t) | Type::Stream(t) => {
            collect_local_types_in_type(t, self_id, out);
        }
        Type::Map(k, v) | Type::Result(k, v) => {
            collect_local_types_in_type(k, self_id, out);
            collect_local_types_in_type(v, self_id, out);
        }
        Type::Function { params, ret } => {
            for p in params {
                collect_local_types_in_type(p, self_id, out);
            }
            collect_local_types_in_type(ret, self_id, out);
        }
        _ => {}
    }
}

fn collect_local_types_in_stmts(
    stmts: &[CheckedStmt],
    self_id: usize,
    out: &mut BTreeMap<usize, BTreeSet<String>>,
) {
    for s in stmts {
        match &s.kind {
            CheckedStmtKind::Let { ty, value, .. } => {
                collect_local_types_in_type(ty, self_id, out);
                collect_local_types_in_expr(value, self_id, out);
            }
            CheckedStmtKind::LetMatch { ty, match_stmt, .. } => {
                collect_local_types_in_type(ty, self_id, out);
                collect_local_types_in_stmts(std::slice::from_ref(match_stmt.as_ref()), self_id, out);
            }
            CheckedStmtKind::Together(tasks) => {
                for (_, e) in tasks {
                    collect_local_types_in_expr(e, self_id, out);
                }
            }
            CheckedStmtKind::Race { ty, branches, .. } => {
                collect_local_types_in_type(ty, self_id, out);
                for (_, e) in branches {
                    collect_local_types_in_expr(e, self_id, out);
                }
            }
            CheckedStmtKind::LetOrReturn {
                ty, expr, fallback, ..
            } => {
                collect_local_types_in_type(ty, self_id, out);
                collect_local_types_in_expr(expr, self_id, out);
                collect_local_types_in_expr(fallback, self_id, out);
            }
            CheckedStmtKind::TargetBlock(map) => {
                if let Some(stmts) = map.get(&Target::TypeScript) {
                    collect_local_types_in_stmts(stmts, self_id, out);
                }
            }
            CheckedStmtKind::Set { value, .. }
            | CheckedStmtKind::Append { value, .. }
            | CheckedStmtKind::Always(value)
            | CheckedStmtKind::Prove(value)
            | CheckedStmtKind::Discard(value)
            | CheckedStmtKind::Consume(value)
            | CheckedStmtKind::Expr(value) => collect_local_types_in_expr(value, self_id, out),
            CheckedStmtKind::Provide { bindings, body, .. } => {
                for b in bindings {
                    if !b.handlers.is_empty()
                        && let Some(cap_mod_id) = b.module_id
                        && cap_mod_id != self_id
                    {
                        out.entry(cap_mod_id)
                            .or_default()
                            .insert(b.capability.clone());
                    }
                    for h in &b.handlers {
                        for (_, t) in &h.params {
                            collect_local_types_in_type(t, self_id, out);
                        }
                        collect_local_types_in_type(&h.return_type, self_id, out);
                        collect_local_types_in_stmts(&h.body, self_id, out);
                    }
                }
                collect_local_types_in_stmts(body, self_id, out);
            }
            CheckedStmtKind::Put { value, key, .. } => {
                collect_local_types_in_expr(value, self_id, out);
                collect_local_types_in_expr(key, self_id, out);
            }
            CheckedStmtKind::Remove { key, .. } => collect_local_types_in_expr(key, self_id, out),
            CheckedStmtKind::If {
                condition,
                then_stmts,
                else_stmts,
            } => {
                collect_local_types_in_expr(condition, self_id, out);
                collect_local_types_in_stmts(then_stmts, self_id, out);
                if let Some(es) = else_stmts {
                    collect_local_types_in_stmts(es, self_id, out);
                }
            }
            CheckedStmtKind::ForEachList { list, body, .. } => {
                collect_local_types_in_expr(list, self_id, out);
                collect_local_types_in_stmts(body, self_id, out);
            }
            CheckedStmtKind::ForEachMap { map, body, .. } => {
                collect_local_types_in_expr(map, self_id, out);
                collect_local_types_in_stmts(body, self_id, out);
            }
            CheckedStmtKind::ForRange {
                start, end, body, ..
            } => {
                collect_local_types_in_expr(start, self_id, out);
                collect_local_types_in_expr(end, self_id, out);
                collect_local_types_in_stmts(body, self_id, out);
            }
            CheckedStmtKind::While {
                condition, body, ..
            } => {
                collect_local_types_in_expr(condition, self_id, out);
                collect_local_types_in_stmts(body, self_id, out);
            }
            CheckedStmtKind::Match { subject, arms } => {
                collect_local_types_in_expr(subject, self_id, out);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        collect_local_types_in_expr(g, self_id, out);
                    }
                    collect_local_types_in_stmts(&arm.body, self_id, out);
                }
            }
            CheckedStmtKind::ForEachAwait { stream, body, .. } => {
                collect_local_types_in_expr(stream, self_id, out);
                collect_local_types_in_stmts(body, self_id, out);
            }
            CheckedStmtKind::Yield(e) | CheckedStmtKind::YieldAll(e) | CheckedStmtKind::Throw(e) => {
                collect_local_types_in_expr(e, self_id, out);
            }
            CheckedStmtKind::Return(opt) => {
                if let Some(e) = opt {
                    collect_local_types_in_expr(e, self_id, out);
                }
            }
            CheckedStmtKind::Stop | CheckedStmtKind::Skip => {}
        }
    }
}

fn collect_local_types_in_expr(
    expr: &CheckedExpr,
    self_id: usize,
    out: &mut BTreeMap<usize, BTreeSet<String>>,
) {
    collect_local_types_in_type(&expr.ty, self_id, out);
    match &expr.kind {
        CheckedExprKind::Lambda {
            params,
            body,
            ..
        } => {
            for (_, t) in params {
                collect_local_types_in_type(t, self_id, out);
            }
            match body {
                CheckedLambdaBody::Expr(e) => collect_local_types_in_expr(e, self_id, out),
                CheckedLambdaBody::Block(s) => collect_local_types_in_stmts(s, self_id, out),
            }
        }
        CheckedExprKind::Call { args, .. }
        | CheckedExprKind::CapabilityCall { args, .. }
        | CheckedExprKind::HostCall { args, .. }
        | CheckedExprKind::HostNew { args, .. } => {
            for a in args {
                collect_local_types_in_expr(a, self_id, out);
            }
        }
        CheckedExprKind::ClassMethodCall { receiver, args, .. } => {
            collect_local_types_in_expr(receiver, self_id, out);
            for a in args {
                collect_local_types_in_expr(a, self_id, out);
            }
        }
        CheckedExprKind::Combinator { receiver, arg, .. } => {
            collect_local_types_in_expr(receiver, self_id, out);
            collect_local_types_in_expr(arg, self_id, out);
        }
        CheckedExprKind::ListLit(items) => {
            for i in items {
                collect_local_types_in_expr(i, self_id, out);
            }
        }
        CheckedExprKind::MapLit(pairs) => {
            for (k, v) in pairs {
                collect_local_types_in_expr(k, self_id, out);
                collect_local_types_in_expr(v, self_id, out);
            }
        }
        CheckedExprKind::ObjectLit(fields)
        | CheckedExprKind::RecordLit { fields, .. }
        | CheckedExprKind::ChoiceConstruct { args: fields, .. } => {
            for (_, v) in fields {
                collect_local_types_in_expr(v, self_id, out);
            }
        }
        CheckedExprKind::RecordUpdate { base, updates, .. } => {
            collect_local_types_in_expr(base, self_id, out);
            for (_, v) in updates {
                collect_local_types_in_expr(v, self_id, out);
            }
        }
        CheckedExprKind::IfExpr {
            condition,
            then_expr,
            else_expr,
        } => {
            collect_local_types_in_expr(condition, self_id, out);
            collect_local_types_in_expr(then_expr, self_id, out);
            collect_local_types_in_expr(else_expr, self_id, out);
        }

        CheckedExprKind::Retry { call, .. } => collect_local_types_in_expr(call, self_id, out),
        CheckedExprKind::Batch { list, call, .. } => {
            collect_local_types_in_expr(list, self_id, out);
            collect_local_types_in_expr(call, self_id, out);
        }
        CheckedExprKind::Rows {
            list,
            filters,
            take,
            ..
        } => {
            collect_local_types_in_expr(list, self_id, out);
            for f in filters {
                collect_local_types_in_expr(f, self_id, out);
            }
            if let Some(t) = take {
                collect_local_types_in_expr(t, self_id, out);
            }
        }
        CheckedExprKind::Distinct(e)
        | CheckedExprKind::Round(e)
        | CheckedExprKind::OptionalField { target: e, .. } => {
            collect_local_types_in_expr(e, self_id, out)
        }
        CheckedExprKind::Percent { value, rate, .. } => {
            collect_local_types_in_expr(value, self_id, out);
            collect_local_types_in_expr(rate, self_id, out);
        }
        CheckedExprKind::Clamp { value, low, high }
        | CheckedExprKind::Between {
            value, low, high, ..
        } => {
            collect_local_types_in_expr(value, self_id, out);
            collect_local_types_in_expr(low, self_id, out);
            collect_local_types_in_expr(high, self_id, out);
        }
        CheckedExprKind::LastOf(list) | CheckedExprKind::SumOf { list, .. } => {
            collect_local_types_in_expr(list, self_id, out);
        }
        CheckedExprKind::FilterList {
            list, predicate, ..
        } => {
            collect_local_types_in_expr(list, self_id, out);
            collect_local_types_in_expr(predicate, self_id, out);
        }
        CheckedExprKind::MapList {
            list, transform, ..
        } => {
            collect_local_types_in_expr(list, self_id, out);
            collect_local_types_in_expr(transform, self_id, out);
        }
        CheckedExprKind::JoinText { list, sep } => {
            collect_local_types_in_expr(list, self_id, out);
            collect_local_types_in_expr(sep, self_id, out);
        }
        CheckedExprKind::IfNarrow {
            subject,
            guard,
            then_expr,
            else_expr,
            ..
        } => {
            collect_local_types_in_expr(subject, self_id, out);
            if let Some(g) = guard {
                collect_local_types_in_expr(g, self_id, out);
            }
            collect_local_types_in_expr(then_expr, self_id, out);
            collect_local_types_in_expr(else_expr, self_id, out);
        }
        CheckedExprKind::Resume(arg) => {
            collect_local_types_in_expr(arg, self_id, out);
        }
        CheckedExprKind::Handle { bindings, body, .. } => {
            for b in bindings {
                for h in &b.handlers {
                    collect_local_types_in_stmts(&h.body, self_id, out);
                }
            }
            collect_local_types_in_stmts(body, self_id, out);
        }
        CheckedExprKind::Binary { left, right, .. } => {
            collect_local_types_in_expr(left, self_id, out);
            collect_local_types_in_expr(right, self_id, out);
        }
        CheckedExprKind::OrDefault { expr: e, fallback, .. } => {
            collect_local_types_in_expr(e, self_id, out);
            collect_local_types_in_expr(fallback, self_id, out);
        }
        CheckedExprKind::ItemAt { index, list } => {
            collect_local_types_in_expr(index, self_id, out);
            collect_local_types_in_expr(list, self_id, out);
        }
        CheckedExprKind::ValueAt { key, map } => {
            collect_local_types_in_expr(key, self_id, out);
            collect_local_types_in_expr(map, self_id, out);
        }
        CheckedExprKind::Unary { expr: e, .. }
        | CheckedExprKind::Await(e)
        | CheckedExprKind::FieldAccess { target: e, .. }
        | CheckedExprKind::HostMember { target_expr: e, .. }
        | CheckedExprKind::TargetCast { expr: e, .. }
        | CheckedExprKind::StateCheck { expr: e, .. }
        | CheckedExprKind::OrFail { expr: e, .. }
        | CheckedExprKind::LengthOf(e) => collect_local_types_in_expr(e, self_id, out),
        CheckedExprKind::InterpolatedString(parts) => {
            for p in parts {
                if let CheckedStringPart::Expr(e) = p {
                    collect_local_types_in_expr(e, self_id, out);
                }
            }
        }
        _ => {}
    }
}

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

fn relative_import_specifier(from_dir: &Path, to_path: &Path) -> String {
    let from_comps: Vec<Component<'_>> = from_dir.components().collect();
    let to_comps: Vec<Component<'_>> = to_path.components().collect();
    let mut common = 0usize;
    while common < from_comps.len()
        && common < to_comps.len()
        && from_comps[common] == to_comps[common]
    {
        common += 1;
    }
    let mut parts: Vec<String> = Vec::new();
    for comp in &from_comps[common..] {
        if matches!(comp, Component::Normal(_)) {
            parts.push("..".to_string());
        }
    }
    for comp in &to_comps[common..] {
        match comp {
            Component::Normal(s) => parts.push(s.to_string_lossy().into_owned()),
            Component::ParentDir => parts.push("..".to_string()),
            _ => {}
        }
    }
    let joined = parts.join("/");
    if joined.starts_with("./") || joined.starts_with("../") {
        joined
    } else {
        format!("./{}", joined)
    }
}
