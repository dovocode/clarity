use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

use crate::ast::{BinaryOp, ExternalCallableKind, StateCheckKind, Target, UnaryOp};
use crate::codegen::{
    GeneratedFile, GeneratedProject, escape_string_literal, expand_or_patterns, format_float,
    stmts_always_return, to_camel_case, to_pascal_case,
};
use crate::diagnostics::Span;
use crate::types::*;

#[derive(Debug, Clone)]
pub struct GoModuleTarget {
    pub pkg_name: String,
    pub import_path: String,
}

#[derive(Debug, Clone)]
pub struct GoInPlaceLayout {
    pub runtime_import_path: String,
    pub module_targets: BTreeMap<usize, GoModuleTarget>,
    /// Maps staged local native Go import paths (from `LocalNativeFile.go_import_path`)
    /// to their real in-place Go import path in the host Go module.
    pub native_pkg_remap: BTreeMap<String, String>,
    pub skip_main: bool,
}

#[derive(Debug, Clone)]
pub struct InPlaceGoModule {
    pub module_id: usize,
    pub pkg_name: String,
    pub import_path: String,
    pub source_path: PathBuf,
    pub is_transpiled_source: bool,
    pub content: String,
}

pub fn runtime_go_source() -> &'static str {
    RUNTIME_GO
}

/// Emits every Clarity module in `program` using caller-supplied real Go package names and
/// import paths (for `clarity go` `-overlay` and `clarity transpile --target go --in-place`).
pub fn generate_in_place_modules(
    program: &CheckedProgram,
    layout: &GoInPlaceLayout,
) -> Vec<InPlaceGoModule> {
    let mut out = Vec::with_capacity(program.modules.len());
    for (idx, module) in program.modules.iter().enumerate() {
        let is_entry = idx == program.entry_module_index;
        let target = layout.module_targets.get(&idx).cloned().unwrap_or_else(|| {
            let pkg_name = if is_entry && program.has_main() && !layout.skip_main {
                "main".to_string()
            } else {
                module.name.clone()
            };
            let import_path = format!("{}/{}", program.config.go_module, module.name);
            GoModuleTarget {
                pkg_name,
                import_path,
            }
        });

        if let Some(canonical) = &module.node_builtin {
            out.push(InPlaceGoModule {
                module_id: idx,
                pkg_name: target.pkg_name.clone(),
                import_path: target.import_path,
                source_path: module.source_path.clone(),
                is_transpiled_source: true,
                content: crate::node_compat::emit_go_node_builtin(
                    canonical,
                    &target.pkg_name,
                    &layout.runtime_import_path,
                ),
            });
            continue;
        }
        if let Some(wasm) = &module.wasm_artifact {
            out.push(InPlaceGoModule {
                module_id: idx,
                pkg_name: target.pkg_name.clone(),
                import_path: target.import_path,
                source_path: module.source_path.clone(),
                is_transpiled_source: true,
                content: crate::wasm_bridge::emit_go_wasm_module(
                    wasm,
                    &target.pkg_name,
                    &layout.runtime_import_path,
                ),
            });
            continue;
        }
        if let Some(native) = &module.native_bridge {
            out.push(InPlaceGoModule {
                module_id: idx,
                pkg_name: target.pkg_name.clone(),
                import_path: target.import_path,
                source_path: module.source_path.clone(),
                is_transpiled_source: true,
                content: crate::native_bridge::emit_go_native_bridge_module(
                    native,
                    &target.pkg_name,
                    &layout.runtime_import_path,
                ),
            });
            continue;
        }

        let mut emitter = GoModuleEmitter {
            program,
            module,
            is_entry,
            pkg_name: target.pkg_name.clone(),
            current_import_path: Some(target.import_path.clone()),
            runtime_import_path: layout.runtime_import_path.clone(),
            in_place_layout: Some(layout),
            skip_main: layout.skip_main,
            in_test: false,
            tmp_counter: 0,
            imports: BTreeMap::new(),
            ext_pkg_aliases: BTreeMap::new(),
            body: String::new(),
            body_line_spans: BTreeMap::new(),
        };
        emitter.emit_module();
        let (content, _) = emitter.finish();
        out.push(InPlaceGoModule {
            module_id: idx,
            pkg_name: target.pkg_name,
            import_path: target.import_path,
            source_path: module.source_path.clone(),
            is_transpiled_source: module.is_transpiled_source,
            content,
        });
    }
    out
}

pub fn generate(program: &CheckedProgram) -> GeneratedProject {
    let mut files = Vec::new();
    files.push(GeneratedFile::plain(
        PathBuf::from("go.mod"),
        emit_go_mod(program),
    ));
    files.push(GeneratedFile::plain(
        PathBuf::from("clarityrt/runtime.go"),
        RUNTIME_GO.to_string(),
    ));
    if program.has_wasm_modules() {
        files.push(GeneratedFile::plain(
            PathBuf::from("clarityrt/wasm.go"),
            crate::wasm_bridge::runtime_go_wasm_source().to_string(),
        ));
    }
    if program.has_native_bridges() {
        files.push(GeneratedFile::plain(
            PathBuf::from("clarityrt/native_bridge.go"),
            crate::native_bridge::runtime_go_native_bridge_source().to_string(),
        ));
    }

    for native in &program.local_native_files {
        if native.target == Target::Go {
            files.push(GeneratedFile::plain(
                native.staged_path.clone(),
                native.content.clone(),
            ));
        }
    }

    for (idx, module) in program.modules.iter().enumerate() {
        let is_entry = idx == program.entry_module_index;
        let (rel_path, pkg_name) = if is_entry && program.has_main() {
            (PathBuf::from("main.go"), "main".to_string())
        } else if is_entry {
            (
                PathBuf::from(format!("{}.go", module.name)),
                module.name.clone(),
            )
        } else {
            (
                PathBuf::from(format!("{}/{}.go", module.name, module.name)),
                module.name.clone(),
            )
        };

        if let Some(canonical) = &module.node_builtin {
            let rt_import = format!("{}/clarityrt", program.config.go_module);
            files.push(GeneratedFile::plain(
                rel_path,
                crate::node_compat::emit_go_node_builtin(canonical, &pkg_name, &rt_import),
            ));
            continue;
        }
        if let Some(wasm) = &module.wasm_artifact {
            let rt_import = format!("{}/clarityrt", program.config.go_module);
            files.push(GeneratedFile::plain(
                rel_path,
                crate::wasm_bridge::emit_go_wasm_module(wasm, &pkg_name, &rt_import),
            ));
            continue;
        }
        if let Some(native) = &module.native_bridge {
            let rt_import = format!("{}/clarityrt", program.config.go_module);
            files.push(GeneratedFile::plain(
                rel_path,
                crate::native_bridge::emit_go_native_bridge_module(native, &pkg_name, &rt_import),
            ));
            continue;
        }

        let pkg_name_for_tests = pkg_name.clone();
        let mut emitter = GoModuleEmitter {
            program,
            module,
            is_entry,
            pkg_name,
            current_import_path: None,
            runtime_import_path: format!("{}/clarityrt", program.config.go_module),
            in_place_layout: None,
            skip_main: false,
            in_test: false,
            tmp_counter: 0,
            imports: BTreeMap::new(),
            ext_pkg_aliases: BTreeMap::new(),
            body: String::new(),
            body_line_spans: BTreeMap::new(),
        };
        emitter.emit_module();
        let (content, line_spans) = emitter.finish();
        files.push(GeneratedFile {
            relative_path: rel_path.clone(),
            content,
            line_spans,
        });

        if !module.tests.is_empty() {
            let test_rel_path = if is_entry && program.has_main() {
                PathBuf::from("main_clarity_test.go")
            } else if is_entry {
                PathBuf::from(format!("{}_clarity_test.go", module.name))
            } else {
                PathBuf::from(format!("{}/{}_clarity_test.go", module.name, module.name))
            };
            let mut test_emitter = GoModuleEmitter {
                program,
                module,
                is_entry,
                pkg_name: pkg_name_for_tests,
                current_import_path: None,
                runtime_import_path: format!("{}/clarityrt", program.config.go_module),
                in_place_layout: None,
                skip_main: false,
                in_test: true,
                tmp_counter: 0,
                imports: BTreeMap::new(),
                ext_pkg_aliases: BTreeMap::new(),
                body: String::new(),
                body_line_spans: BTreeMap::new(),
            };
            test_emitter.emit_test_module();
            let (t_content, t_spans) = test_emitter.finish();
            files.push(GeneratedFile {
                relative_path: test_rel_path,
                content: t_content,
                line_spans: t_spans,
            });
        }
    }

    GeneratedProject {
        target: Target::Go,
        files,
    }
}

fn emit_go_mod(program: &CheckedProgram) -> String {
    let mut requires: BTreeMap<String, String> = program.config.go_dependencies.clone();
    if program.has_wasm_modules() {
        requires
            .entry(crate::wasm_bridge::WAZERO_GO_MODULE.to_string())
            .or_insert_with(|| crate::wasm_bridge::WAZERO_GO_VERSION.to_string());
    }
    for module in &program.modules {
        for pkg in &module.external_packages {
            if pkg.target == Target::Go
                && !pkg.is_local_native
                && let Some(ver) = &pkg.version
            {
                let mod_path = pkg
                    .go_module
                    .clone()
                    .unwrap_or_else(|| pkg.package.clone());
                requires.entry(mod_path).or_insert_with(|| ver.clone());
            }
        }
    }

    let mut out = format!("module {}\n\ngo 1.24\n", program.config.go_module);
    if !requires.is_empty() {
        out.push_str("\nrequire (\n");
        for (m, v) in requires {
            out.push_str(&format!("\t{} {}\n", m, v));
        }
        out.push_str(")\n");
    }
    out
}

const RUNTIME_GO: &str = r#"package clarityrt

import (
	"fmt"
	"net"
	"os"
	"reflect"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"
	"unicode/utf8"
)

type Option[T any] struct {
	hasValue bool
	value    T
}

func Some[T any](v T) Option[T] {
	return Option[T]{hasValue: true, value: v}
}

func None[T any]() Option[T] {
	return Option[T]{hasValue: false}
}

func (o Option[T]) IsSome() bool { return o.hasValue }
func (o Option[T]) IsNone() bool { return !o.hasValue }
func (o Option[T]) Value() T     { return o.value }
func (o Option[T]) UnwrapOr(fallback T) T {
	if o.hasValue {
		return o.value
	}
	return fallback
}

func OptionMap[T, U any](o Option[T], fn func(T) U) Option[U] {
	if !o.hasValue {
		return None[U]()
	}
	return Some(fn(o.value))
}

func OptionAndThen[T, U any](o Option[T], fn func(T) Option[U]) Option[U] {
	if !o.hasValue {
		return None[U]()
	}
	return fn(o.value)
}

func OptionOkOr[T, E any](o Option[T], errVal E) Result[T, E] {
	if o.hasValue {
		return Ok[T, E](o.value)
	}
	return Err[T, E](errVal)
}

type Result[T, E any] struct {
	isOk  bool
	value T
	err   E
}

func Ok[T, E any](v T) Result[T, E] {
	return Result[T, E]{isOk: true, value: v}
}

func Err[T, E any](e E) Result[T, E] {
	return Result[T, E]{isOk: false, err: e}
}

func (r Result[T, E]) IsOk() bool  { return r.isOk }
func (r Result[T, E]) IsErr() bool { return !r.isOk }
func (r Result[T, E]) Value() T    { return r.value }
func (r Result[T, E]) Err() E      { return r.err }
func (r Result[T, E]) UnwrapOr(fallback T) T {
	if r.isOk {
		return r.value
	}
	return fallback
}

func Map[T, U, E any](r Result[T, E], fn func(T) U) Result[U, E] {
	if !r.isOk {
		return Err[U, E](r.err)
	}
	return Ok[U, E](fn(r.value))
}

func AndThen[T, U, E any](r Result[T, E], fn func(T) Result[U, E]) Result[U, E] {
	if !r.isOk {
		return Err[U, E](r.err)
	}
	return fn(r.value)
}

func MapErr[T, E, F any](r Result[T, E], fn func(E) F) Result[T, F] {
	if r.isOk {
		return Ok[T, F](r.value)
	}
	return Err[T, F](fn(r.err))
}

func OrElse[T, E, F any](r Result[T, E], fn func(E) Result[T, F]) Result[T, F] {
	if r.isOk {
		return Ok[T, F](r.value)
	}
	return fn(r.err)
}

func Combine[T, E any](items []Result[T, E]) Result[[]T, E] {
	out := make([]T, 0, len(items))
	for _, item := range items {
		if !item.isOk {
			return Err[[]T, E](item.err)
		}
		out = append(out, item.value)
	}
	return Ok[[]T, E](out)
}

func ItemAt[T any](list []T, idx int64) Option[T] {
	if idx < 0 || int(idx) >= len(list) {
		return None[T]()
	}
	return Some(list[idx])
}

func ValueAt[K comparable, V any](m map[K]V, k K) Option[V] {
	v, ok := m[k]
	if !ok {
		return None[V]()
	}
	return Some(v)
}

func TextLen(s string) int64 {
	return int64(utf8.RuneCountInString(s))
}

func ContainsText(haystack, needle string) bool {
	return strings.Contains(haystack, needle)
}

func ContainsList[T any](list []T, item T) bool {
	for _, entry := range list {
		if reflect.DeepEqual(entry, item) {
			return true
		}
	}
	return false
}

func ContainsMap[K comparable, V any](m map[K]V, key K) bool {
	_, ok := m[key]
	return ok
}

func KeysOfString[V any](m map[string]V) []string {
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	return keys
}

func KeysOfInt64[V any](m map[int64]V) []int64 {
	keys := make([]int64, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Slice(keys, func(i, j int) bool { return keys[i] < keys[j] })
	return keys
}

func KeysOfBool[V any](m map[bool]V) []bool {
	keys := make([]bool, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Slice(keys, func(i, j int) bool { return !keys[i] && keys[j] })
	return keys
}

func ParseWhole(s string) Result[int64, string] {
	v, err := strconv.ParseInt(strings.TrimSpace(s), 10, 64)
	if err != nil {
		return Err[int64, string](fmt.Sprintf("Invalid whole number: %s", s))
	}
	return Ok[int64, string](v)
}

func ParseDecimal(s string) Result[float64, string] {
	v, err := strconv.ParseFloat(strings.TrimSpace(s), 64)
	if err != nil {
		return Err[float64, string](fmt.Sprintf("Invalid decimal number: %s", s))
	}
	return Ok[float64, string](v)
}

func SafeDivide(a, b int64) Result[int64, string] {
	if b == 0 {
		return Err[int64, string]("Division by zero")
	}
	return Ok[int64, string](a / b)
}

func ToText(v any) string {
	return fmt.Sprintf("%v", v)
}

func JsonEscape(s string) string {
	var b strings.Builder
	b.WriteByte('"')
	for _, r := range s {
		switch r {
		case '"':
			b.WriteString("\\\"")
		case '\\':
			b.WriteString("\\\\")
		case '\n':
			b.WriteString("\\n")
		case '\r':
			b.WriteString("\\r")
		case '\t':
			b.WriteString("\\t")
		default:
			if r < 0x20 {
				b.WriteString(fmt.Sprintf("\\u%04x", r))
			} else {
				b.WriteRune(r)
			}
		}
	}
	b.WriteByte('"')
	return b.String()
}

func SqlEscape(s string) string {
	return "'" + strings.ReplaceAll(s, "'", "''") + "'"
}

func ReadFile(path string) string {
	b, err := os.ReadFile(path)
	if err != nil {
		return ""
	}
	return string(b)
}

func WriteFile(path, content string) {
	_ = os.WriteFile(path, []byte(content), 0644)
}

func ClockMs() int64 {
	return time.Now().UnixMilli()
}

func ServeHttpOnce(port int64, body string) int64 {
	ln, err := net.Listen("tcp", fmt.Sprintf("127.0.0.1:%d", port))
	if err != nil {
		return -1
	}
	defer ln.Close()
	conn, err := ln.Accept()
	if err != nil {
		return -1
	}
	defer conn.Close()
	buf := make([]byte, 4096)
	_, _ = conn.Read(buf)
	resp := fmt.Sprintf("HTTP/1.1 200 OK\r\nContent-Length: %d\r\nConnection: close\r\n\r\n%s", len(body), body)
	n, _ := conn.Write([]byte(resp))
	return int64(n)
}

func Equals(a, b any) bool {
	return reflect.DeepEqual(a, b)
}

func CloneList[T any](list []T) []T {
	out := make([]T, len(list))
	copy(out, list)
	return out
}

func CloneMap[K comparable, V any](m map[K]V) map[K]V {
	out := make(map[K]V, len(m))
	for k, v := range m {
		out[k] = v
	}
	return out
}

type Stream[T any] func(yield func(T) bool)

var (
	httpBridgeMu sync.RWMutex
	httpBridge   any
	sqlBridgeMu  sync.RWMutex
	sqlBridge    any
)

func RegisterHTTPBridge(b any) {
	httpBridgeMu.Lock()
	httpBridge = b
	httpBridgeMu.Unlock()
}

func HTTPBridge() any {
	httpBridgeMu.RLock()
	b := httpBridge
	httpBridgeMu.RUnlock()
	return b
}

func RegisterSQLBridge(b any) {
	sqlBridgeMu.Lock()
	sqlBridge = b
	sqlBridgeMu.Unlock()
}

func SQLBridge() any {
	sqlBridgeMu.RLock()
	b := sqlBridge
	sqlBridgeMu.RUnlock()
	return b
}
"#;

struct GoModuleEmitter<'a> {
    program: &'a CheckedProgram,
    module: &'a CheckedModule,
    is_entry: bool,
    pkg_name: String,
    current_import_path: Option<String>,
    runtime_import_path: String,
    in_place_layout: Option<&'a GoInPlaceLayout>,
    skip_main: bool,
    in_test: bool,
    tmp_counter: usize,
    /// import_path -> optional explicit alias
    imports: BTreeMap<String, Option<String>>,
    /// external go package path -> generated safe alias (e.g. "ext_slug")
    ext_pkg_aliases: BTreeMap<String, String>,
    body: String,
    body_line_spans: BTreeMap<usize, Span>,
}

impl<'a> GoModuleEmitter<'a> {
    fn mark_span(&mut self, span: Span) {
        let line = self.body.bytes().filter(|&b| b == b'\n').count() + 1;
        self.body_line_spans.entry(line).or_insert(span);
    }

    fn fresh_tmp(&mut self, prefix: &str) -> String {
        self.tmp_counter += 1;
        format!("__{}_{}", prefix, self.tmp_counter)
    }

    fn use_rt(&mut self) -> &'static str {
        let rt_path = self.runtime_import_path.clone();
        self.imports.insert(rt_path, None);
        "clarityrt"
    }

    fn use_fmt(&mut self) {
        self.imports.insert("fmt".to_string(), None);
    }

    fn is_same_go_package(&self, module_id: usize) -> bool {
        if module_id == self.module.id {
            return true;
        }
        if let (Some(layout), Some(curr)) = (self.in_place_layout, self.current_import_path.as_deref())
            && let Some(target) = layout.module_targets.get(&module_id)
        {
            return target.import_path == curr;
        }
        false
    }

    fn resolve_ext_pkg(&self, pkg_path: &str) -> Option<String> {
        let resolved = self
            .in_place_layout
            .and_then(|l| l.native_pkg_remap.get(pkg_path))
            .map(String::as_str)
            .unwrap_or(pkg_path);
        if resolved.is_empty() {
            return None;
        }
        if self.current_import_path.as_deref() == Some(resolved) {
            return None;
        }
        Some(resolved.to_string())
    }

    fn use_local_module(&mut self, module_id: usize) -> String {
        let m = &self.program.modules[module_id];
        let import_path = self
            .in_place_layout
            .and_then(|l| l.module_targets.get(&module_id))
            .map(|t| t.import_path.clone())
            .unwrap_or_else(|| format!("{}/{}", self.program.config.go_module, m.name));
        let alias = format!("cmod_{}", m.name);
        self.imports.insert(import_path, Some(alias.clone()));
        alias
    }

    fn use_ext_pkg(&mut self, pkg_path: &str) -> String {
        if let Some(alias) = self.ext_pkg_aliases.get(pkg_path) {
            return alias.clone();
        }
        let base = pkg_path.rsplit('/').next().unwrap_or("pkg");
        let clean: String = base
            .chars()
            .filter(|c| c.is_ascii_alphanumeric() || *c == '_')
            .collect();
        let idx = self.ext_pkg_aliases.len() + 1;
        let alias = format!("ext_{}_{}", clean, idx);
        self.ext_pkg_aliases
            .insert(pkg_path.to_string(), alias.clone());
        self.imports
            .insert(pkg_path.to_string(), Some(alias.clone()));
        alias
    }

    fn finish(self) -> (String, BTreeMap<usize, Span>) {
        let mut out = format!("package {}\n", self.pkg_name);
        if !self.imports.is_empty() {
            out.push_str("\nimport (\n");
            for (path, alias) in self.imports {
                if let Some(a) = alias {
                    out.push_str(&format!("\t{} {}\n", a, escape_string_literal(&path)));
                } else {
                    out.push_str(&format!("\t{}\n", escape_string_literal(&path)));
                }
            }
            out.push_str(")\n");
        }
        out.push('\n');
        let header_lines = out.bytes().filter(|&b| b == b'\n').count();
        let line_spans = self
            .body_line_spans
            .into_iter()
            .map(|(line, span)| (line + header_lines, span))
            .collect();
        out.push_str(&self.body);
        (out, line_spans)
    }

    fn emit_test_module(&mut self) {
        self.imports.insert("testing".to_string(), None);
        for (idx, test) in self.module.tests.iter().enumerate() {
            self.mark_span(test.span);
            let mut clean = String::new();
            for ch in test.name.chars() {
                if ch.is_ascii_alphanumeric() {
                    clean.push(ch);
                } else if !clean.ends_with('_') {
                    clean.push('_');
                }
            }
            let clean = clean.trim_matches('_');
            let fn_name = if clean.is_empty() {
                format!("TestClarity_{}", idx)
            } else {
                format!("TestClarity_{}_{}", idx, clean)
            };
            self.body
                .push_str(&format!("func {}(t *testing.T) {{\n", fn_name));
            if test.skip {
                self.body.push_str(&format!(
                    "\tt.Skip({})\n",
                    escape_string_literal(&format!("skipped: {}", test.name))
                ));
            }
            self.body.push_str(
                "\tdefer func() {\n\t\tif r := recover(); r != nil {\n\t\t\tt.Fatalf(\"%v\", r)\n\t\t}\n\t}()\n",
            );
            self.emit_stmts(&test.body, 1);
            self.body.push_str("}\n\n");
        }
    }

    fn emit_module(&mut self) {
        // External Go package wrappers
        self.emit_external_wrappers();

        // Type aliases
        for alias in &self.module.type_aliases {
            let type_name = go_type_ident(&alias.name, alias.public);
            let tparams = format_go_type_params(&alias.type_params);
            let target = self.go_type(&alias.target);
            self.body
                .push_str(&format!("type {}{} = {}\n\n", type_name, tparams, target));
        }

        // Records
        for rec in &self.module.records {
            let type_name = go_type_ident(&rec.name, rec.public);
            let tparams = format_go_type_params(&rec.type_params);
            self.body
                .push_str(&format!("type {}{} struct {{\n", type_name, tparams));
            for (fname, fty) in &rec.fields {
                let gty = self.go_type(fty);
                self.body
                    .push_str(&format!("\t{} {}\n", to_pascal_case(fname), gty));
            }
            self.body.push_str("}\n\n");
        }

        // Choices (sealed interface + variant structs)
        for ch in &self.module.choices {
            let iface = go_type_ident(&ch.name, ch.public);
            let tparams = format_go_type_params(&ch.type_params);
            let targs = format_go_type_param_names(&ch.type_params);
            let marker = format!("isClarity_{}", ch.name);
            self.body.push_str(&format!(
                "type {}{} interface {{\n\t{}()\n}}\n\n",
                iface, tparams, marker
            ));
            for var in &ch.variants {
                let vstruct = go_variant_struct_name(&ch.name, &var.name, ch.public);
                if var.fields.is_empty() {
                    self.body
                        .push_str(&format!("type {}{} struct{{}}\n", vstruct, tparams));
                } else {
                    self.body
                        .push_str(&format!("type {}{} struct {{\n", vstruct, tparams));
                    for (fname, fty) in &var.fields {
                        let gty = self.go_type(fty);
                        self.body
                            .push_str(&format!("\t{} {}\n", to_pascal_case(fname), gty));
                    }
                    self.body.push_str("}\n");
                }
                self.body.push_str(&format!(
                    "func ({}{}) {}() {{}}\n\n",
                    vstruct, targs, marker
                ));
            }
        }

        // Declarative verified state-machine models
        for model in &self.module.models {
            self.mark_span(model.span);
            self.imports.insert("errors".into(), None);
            let mname = to_pascal_case(&model.name);
            let state_ty = go_type_ident(&format!("{}State", mname), model.public);
            let action_ty = go_type_ident(&format!("{}Action", mname), model.public);
            let create_fn = go_func_ident(&format!("create{}", mname), model.public);
            let step_fn = go_func_ident(&format!("step{}", mname), model.public);

            self.body.push_str(&format!("type {} struct {{\n", state_ty));
            for sf in &model.state_fields {
                let gty = self.go_type(&sf.ty);
                self.body.push_str(&format!(
                    "\t{} {}\n",
                    to_pascal_case(&sf.name),
                    gty
                ));
            }
            self.body.push_str("}\n\n");
            self.body.push_str(&format!("type {} string\n", action_ty));
            if !model.transitions.is_empty() {
                self.body.push_str("const (\n");
                for tr in &model.transitions {
                    let cname = format!("{}{}", action_ty, to_pascal_case(&tr.name));
                    self.body.push_str(&format!(
                        "\t{} {} = {:?}\n",
                        cname, action_ty, tr.name
                    ));
                }
                self.body.push_str(")\n\n");
            }

            self.body
                .push_str(&format!("func {}() {} {{\n", create_fn, state_ty));
            let mut init_pre = Vec::new();
            let mut inits = Vec::new();
            for sf in &model.state_fields {
                let expr = self.emit_expr(&sf.initial, &mut init_pre);
                inits.push(format!("\t\t{}: {},", to_pascal_case(&sf.name), expr));
            }
            self.emit_prelude(&init_pre, 1);
            self.body.push_str(&format!(
                "\treturn {}{{\n{}\n\t}}\n}}\n\n",
                state_ty,
                inits.join("\n")
            ));

            self.body.push_str(&format!(
                "func {}(state {}, action {}) ({}, error) {{\n",
                step_fn, state_ty, action_ty, state_ty
            ));
            for sf in &model.state_fields {
                let local = go_local_ident(&sf.name);
                let field = to_pascal_case(&sf.name);
                self.body
                    .push_str(&format!("\t{local} := state.{field}\n\t_ = {local}\n"));
            }
            self.body.push_str("\tswitch action {\n");
            for tr in &model.transitions {
                let cname = format!("{}{}", action_ty, to_pascal_case(&tr.name));
                self.body.push_str(&format!("\tcase {}:\n", cname));
                if let Some(guard) = &tr.guard {
                    let mut gpre = Vec::new();
                    let gexpr = self.emit_expr(guard, &mut gpre);
                    self.emit_prelude(&gpre, 2);
                    self.body.push_str(&format!(
                        "\t\tif !({}) {{\n\t\t\treturn state, errors.New({:?})\n\t\t}}\n",
                        gexpr,
                        format!("Guard failed for transition '{}'", tr.name)
                    ));
                }
                self.emit_stmts(&tr.body, 2);
                let assigns = model
                    .state_fields
                    .iter()
                    .map(|sf| format!("{}: {}", to_pascal_case(&sf.name), go_local_ident(&sf.name)))
                    .collect::<Vec<_>>()
                    .join(", ");
                self.body
                    .push_str(&format!("\t\treturn {}{{{}}}, nil\n", state_ty, assigns));
            }
            self.body.push_str(
                "\tdefault:\n\t\treturn state, errors.New(\"Unknown model action\")\n\t}\n}\n\n",
            );
        }

        // Capabilities (typed runtime effect handler structs)
        let handled_caps = crate::codegen::program_handled_caps(self.program);
        for cap in &self.module.capabilities {
            if cap.methods.is_empty() {
                continue;
            }
            self.mark_span(cap.span);
            let cname = go_type_ident(&cap.name, cap.public);
            self.body.push_str(&format!("type {} struct {{\n", cname));
            for m in &cap.methods {
                let mut ps = Vec::new();
                for (pname, pty) in &m.params {
                    ps.push(format!("{} {}", go_local_ident(pname), self.go_type(pty)));
                }
                let ret_sig = if m.return_type == Type::Nothing {
                    String::new()
                } else {
                    format!(" {}", self.go_type(&m.return_type))
                };
                self.body.push_str(&format!(
                    "\t{} func({}){}\n",
                    to_pascal_case(&m.name),
                    ps.join(", "),
                    ret_sig
                ));
            }
            self.body.push_str("}\n\n");

            if handled_caps.contains(&cap.name) {
                self.body
                    .push_str(&format!("type {}__EffectHandler[__R any] struct {{\n", cname));
                for m in &cap.methods {
                    let mut ps = Vec::new();
                    for (pname, pty) in &m.params {
                        ps.push(format!("{} {}", go_local_ident(pname), self.go_type(pty)));
                    }
                    if m.return_type == Type::Nothing {
                        ps.push("__resume func() __R".to_string());
                    } else {
                        ps.push(format!("__resume func({}) __R", self.go_type(&m.return_type)));
                    }
                    self.body.push_str(&format!(
                        "\t{} func({}) __R\n",
                        to_pascal_case(&m.name),
                        ps.join(", ")
                    ));
                }
                self.body.push_str("}\n\n");
            }
        }

        // Functions
        for func in &self.module.functions {
            if self.skip_main && self.is_entry && func.name == "main" {
                continue;
            }
            self.mark_span(func.span);
            let fn_name = if self.is_entry && func.name == "main" && self.pkg_name == "main" {
                "main".to_string()
            } else {
                go_func_ident(&func.name, func.public)
            };
            let tparams = format_go_type_params(&func.type_params);
            let mut params = Vec::new();
            for (pname, pty) in &func.params {
                let gty = self.go_type(pty);
                params.push(format!("{} {}", go_local_ident(pname), gty));
            }
            for (cap_name, cap_mod_id) in &func.runtime_caps {
                let cap_ty = self.go_capability_type(*cap_mod_id, cap_name);
                params.push(format!(
                    "__cap_{} {}",
                    cap_name.to_ascii_lowercase(),
                    cap_ty
                ));
            }
            let ret_sig = if func.return_type == Type::Nothing {
                String::new()
            } else {
                format!(" {}", self.go_type(&func.return_type))
            };
            self.body.push_str(&format!(
                "func {}{}({}){} {{\n",
                fn_name,
                tparams,
                params.join(", "),
                ret_sig
            ));
            let stmts = match &func.body {
                CheckedFunctionBody::Portable(s) => s,
                CheckedFunctionBody::TargetSpecific(map) => {
                    map.get(&Target::Go).expect("go target checked")
                }
            };
            if func.is_generator {
                let item_ty = match &func.return_type {
                    Type::Stream(t) => t.as_ref(),
                    other => other,
                };
                let item_gty = self.go_type_arg(item_ty);
                self.body.push_str(&format!(
                    "\treturn func(__yield func({}) bool) {{\n",
                    item_gty
                ));
                self.emit_stmts(stmts, 2);
                self.body.push_str("\t}\n");
            } else {
                self.emit_stmts(stmts, 1);
            }
            self.body.push_str("}\n\n");

            if !func.is_async
                && !func.is_generator
                && func
                    .runtime_caps
                    .iter()
                    .any(|(c, _)| handled_caps.contains(c))
            {
                let cps_tparams = if func.type_params.is_empty() {
                    "[__R any]".to_string()
                } else {
                    let inner: Vec<String> = func
                        .type_params
                        .iter()
                        .map(|t| format!("{} any", to_pascal_case(t)))
                        .collect();
                    format!("[{}, __R any]", inner.join(", "))
                };
                let mut cps_params = Vec::new();
                for (pname, pty) in &func.params {
                    cps_params.push(format!("{} {}", go_local_ident(pname), self.go_type(pty)));
                }
                for (cap_name, cap_mod_id) in &func.runtime_caps {
                    let base_ty = self.go_capability_type(*cap_mod_id, cap_name);
                    let cap_ty = if handled_caps.contains(cap_name) {
                        format!("{}__EffectHandler[__R]", base_ty)
                    } else {
                        base_ty
                    };
                    cps_params.push(format!(
                        "__cap_{} {}",
                        cap_name.to_ascii_lowercase(),
                        cap_ty
                    ));
                }
                if func.return_type == Type::Nothing {
                    cps_params.push("__k func() __R".to_string());
                } else {
                    cps_params.push(format!("__k func({}) __R", self.go_type(&func.return_type)));
                }
                self.body.push_str(&format!(
                    "func {}__cps{}({}) __R {{\n",
                    fn_name,
                    cps_tparams,
                    cps_params.join(", ")
                ));
                for (cap_name, _) in &func.runtime_caps {
                    self.body.push_str(&format!(
                        "\t_ = __cap_{}\n",
                        cap_name.to_ascii_lowercase()
                    ));
                }
                let body_code = self.emit_cps_stmts_go(
                    stmts,
                    &handled_caps,
                    "__k",
                    "__R",
                    func.return_type == Type::Nothing,
                    false,
                );
                self.body.push_str(&format!("\t{}\n", body_code));
                self.body.push_str("}\n\n");
            }
        }
    }

    fn emit_external_wrappers(&mut self) {
        let callables: Vec<CheckedExternalCallable> =
            self.module.external_callables.values().cloned().collect();
        for ext in callables {
            let Some(binding) = ext.bindings.get(&Target::Go) else {
                continue;
            };
            let wrapper_name = format!("clarityExt_{}", ext.name);
            let mut params = Vec::new();
            let mut arg_names = Vec::new();
            for (i, (pname, pty)) in ext.params.iter().enumerate() {
                let gty = self.go_type(pty);
                let gname = go_local_ident(pname);
                params.push(format!("{} {}", gname, gty));
                let call_arg = if let Some(Some(cast)) = binding.param_casts.get(i) {
                    format!("{}({})", cast, gname)
                } else {
                    gname
                };
                arg_names.push(call_arg);
            }
            let ret_sig = if ext.return_type == Type::Nothing {
                String::new()
            } else {
                format!(" {}", self.go_type(&ext.return_type))
            };
            let call_expr = match binding.kind {
                ExternalCallableKind::Function | ExternalCallableKind::Constructor => {
                    if let Some(pkg) = self.resolve_ext_pkg(&binding.package) {
                        let alias = self.use_ext_pkg(&pkg);
                        format!("{}.{}({})", alias, binding.target_symbol, arg_names.join(", "))
                    } else {
                        format!("{}({})", binding.target_symbol, arg_names.join(", "))
                    }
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

            self.body.push_str(&format!(
                "func {}({}){} {{\n",
                wrapper_name,
                params.join(", "),
                ret_sig
            ));
            if binding.fallible_text {
                let rt = self.use_rt();
                if binding.raw_return_type == Type::Nothing {
                    self.body.push_str(&format!("\t__err := {}\n", call_expr));
                    self.body.push_str("\tif __err != nil {\n");
                    self.body.push_str(&format!(
                        "\t\treturn {}.Err[struct{{}}, string](__err.Error())\n",
                        rt
                    ));
                    self.body.push_str("\t}\n");
                    self.body.push_str(&format!(
                        "\treturn {}.Ok[struct{{}}, string](struct{{}}{{}})\n",
                        rt
                    ));
                } else {
                    let ok_gty = self.go_type_arg(&binding.raw_return_type);
                    let ret_val = if binding.raw_return_type == Type::Whole {
                        "int64(__val)"
                    } else {
                        "__val"
                    };
                    self.body
                        .push_str(&format!("\t__val, __err := {}\n", call_expr));
                    self.body.push_str("\tif __err != nil {\n");
                    self.body.push_str(&format!(
                        "\t\treturn {}.Err[{}, string](__err.Error())\n",
                        rt, ok_gty
                    ));
                    self.body.push_str("\t}\n");
                    self.body.push_str(&format!(
                        "\treturn {}.Ok[{}, string]({})\n",
                        rt, ok_gty, ret_val
                    ));
                }
            } else if binding.raw_return_type == Type::Nothing {
                self.body.push_str(&format!("\t{}\n", call_expr));
            } else if binding.raw_return_type == Type::Whole {
                self.body.push_str(&format!("\treturn int64({})\n", call_expr));
            } else {
                self.body.push_str(&format!("\treturn {}\n", call_expr));
            }
            self.body.push_str("}\n\n");
        }
    }

    fn append_go_type_args(&mut self, base: String, type_args: &[Type]) -> String {
        if type_args.is_empty() {
            base
        } else {
            let args: Vec<String> = type_args.iter().map(|t| self.go_type_arg(t)).collect();
            format!("{}[{}]", base, args.join(", "))
        }
    }

    fn go_type_arg(&mut self, ty: &Type) -> String {
        if *ty == Type::Nothing {
            "struct{}".to_string()
        } else {
            self.go_type(ty)
        }
    }

    fn go_type(&mut self, ty: &Type) -> String {
        match ty {
            Type::Text | Type::TemplateLiteral(_) => "string".to_string(),
            Type::Whole => "int64".to_string(),
            Type::Decimal => "float64".to_string(),
            Type::Flag => "bool".to_string(),
            Type::Nothing => "".to_string(),
            Type::ClassRef => "any".to_string(),
            Type::TypeParam(name) => name.clone(),
            Type::Future(inner) => self.go_type(inner),
            Type::Stream(inner) => {
                let rt = self.use_rt();
                let it = self.go_type_arg(inner);
                format!("{}.Stream[{}]", rt, it)
            }
            Type::List(inner) => format!("[]{}", self.go_type_arg(inner)),
            Type::Map(k, v) => format!("map[{}]{}", self.go_type_arg(k), self.go_type_arg(v)),
            Type::Optional(inner) => {
                let rt = self.use_rt();
                let it = self.go_type_arg(inner);
                format!("{}.Option[{}]", rt, it)
            }
            Type::Result(ok_t, err_t) => {
                let rt = self.use_rt();
                let ot = self.go_type_arg(ok_t);
                let et = self.go_type_arg(err_t);
                format!("{}.Result[{}, {}]", rt, ot, et)
            }
            Type::Record { module_id, name, type_args } => {
                let rec = self.program.record_def(*module_id, name);
                let public = rec.map(|r| r.public).unwrap_or(true);
                let gname = go_type_ident(name, public);
                let base = if self.is_same_go_package(*module_id) {
                    gname
                } else {
                    let alias = self.use_local_module(*module_id);
                    format!("{}.{}", alias, gname)
                };
                self.append_go_type_args(base, type_args)
            }
            Type::Choice { module_id, name, type_args } => {
                let ch = self.program.choice_def(*module_id, name);
                let public = ch.map(|c| c.public).unwrap_or(true);
                let gname = go_type_ident(name, public);
                let base = if self.is_same_go_package(*module_id) {
                    gname
                } else {
                    let alias = self.use_local_module(*module_id);
                    format!("{}.{}", alias, gname)
                };
                self.append_go_type_args(base, type_args)
            }
            Type::Class { module_id, name, type_args } => {
                let cls = self.program.class_def(*module_id, name);
                let public = cls.map(|c| c.public).unwrap_or(true);
                let gname = go_type_ident(name, public);
                let base = if self.is_same_go_package(*module_id) {
                    format!("*{}", gname)
                } else {
                    let alias = self.use_local_module(*module_id);
                    format!("*{}.{}", alias, gname)
                };
                self.append_go_type_args(base, type_args)
            }
            Type::External { module_id, name, type_args } => {
                let Some(spec) = self
                    .program
                    .external_type_def(*module_id, name)
                    .and_then(|d| d.target_types.get(&Target::Go))
                    .cloned()
                else {
                    return self.append_go_type_args(to_pascal_case(name), type_args);
                };
                if spec.global || spec.package.is_empty() {
                    return self.append_go_type_args(spec.target_type, type_args);
                }
                let pkg_short = go_package_short_name(&spec.package);
                let needle = format!("{}.", pkg_short);
                let Some(resolved_pkg) = self.resolve_ext_pkg(&spec.package) else {
                    let base = spec.target_type.replacen(&needle, "", 1);
                    return self.append_go_type_args(base, type_args);
                };
                // Rewrite package qualifier (e.g. "*url.URL" -> "*ext_url_1.URL", "*chi.Mux" for ".../chi/v5",
                // or bare "PriceConfig" from local Go package -> "ext_pricing_1.PriceConfig").
                let alias = self.use_ext_pkg(&resolved_pkg);
                let base = if spec.target_type.contains(&needle) {
                    spec.target_type.replacen(&needle, &format!("{}.", alias), 1)
                } else if !spec.target_type.contains('.') {
                    if let Some(rest) = spec.target_type.strip_prefix('*') {
                        format!("*{}.{}", alias, rest)
                    } else {
                        format!("{}.{}", alias, spec.target_type)
                    }
                } else {
                    spec.target_type
                };
                self.append_go_type_args(base, type_args)
            }
            Type::Host { go_type, .. } => {
                if let Some(gt) = go_type {
                    self.resolve_qualified_go_type(gt)
                } else {
                    "any".to_string()
                }
            }
            Type::Function { params, ret } => {
                let ps: Vec<String> = params.iter().map(|t| self.go_type(t)).collect();
                let r = if **ret == Type::Nothing {
                    String::new()
                } else {
                    format!(" {}", self.go_type(ret))
                };
                format!("func({}){}", ps.join(", "), r)
            }
            Type::Unknown => "any".to_string(),
        }
    }

    fn resolve_qualified_go_type(&mut self, gt: &str) -> String {
        if let Some((pkg, raw_ty)) = gt.split_once("::") {
            if pkg.is_empty() {
                return raw_ty.to_string();
            }
            let pkg_short = go_package_short_name(pkg);
            let needle = format!("{}.", pkg_short);
            let Some(resolved_pkg) = self.resolve_ext_pkg(pkg) else {
                return raw_ty.replacen(&needle, "", 1);
            };
            let alias = self.use_ext_pkg(&resolved_pkg);
            if raw_ty.contains(&needle) {
                raw_ty.replacen(&needle, &format!("{}.", alias), 1)
            } else {
                raw_ty.to_string()
            }
        } else {
            gt.to_string()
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
            let ty = self.go_type(&a.ty);
            prelude.push(format!("var {tmp} {ty} = {value}"));
            values.push(tmp);
        }
        let function = self.qualified_func_name(*module_id, name);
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

    fn go_capability_type(&mut self, module_id: usize, name: &str) -> String {
        let public = self
            .program
            .capability_def(module_id, name)
            .map(|c| c.public)
            .unwrap_or(true);
        let gname = go_type_ident(name, public);
        if self.is_same_go_package(module_id) {
            gname
        } else {
            let alias = self.use_local_module(module_id);
            format!("{}.{}", alias, gname)
        }
    }

    fn emit_stmts(&mut self, stmts: &[CheckedStmt], indent: usize) {
        for stmt in stmts {
            self.emit_stmt(stmt, indent);
        }
    }

    fn emit_prelude(&mut self, prelude: &[String], indent: usize) {
        let pad = "\t".repeat(indent);
        for line in prelude {
            self.body.push_str(&pad);
            self.body.push_str(line);
            self.body.push('\n');
        }
    }

    fn emit_stmt(&mut self, stmt: &CheckedStmt, indent: usize) {
        self.mark_span(stmt.span);
        let pad = "\t".repeat(indent);
        let mut prelude = Vec::new();
        match &stmt.kind {
            CheckedStmtKind::Let {
                name, ty, value, ..
            } => {
                let mut val = self.emit_expr(value, &mut prelude);
                val = self.clone_if_collection(val, ty);
                self.emit_prelude(&prelude, indent);
                if name == "_" {
                    self.body.push_str(&format!("{}_ = {}\n", pad, val));
                } else {
                    let gname = go_local_ident(name);
                    if matches!(ty, Type::Host { go_type: None, .. }) {
                        self.body.push_str(&format!("{}{} := {}\n", pad, gname, val));
                    } else {
                        let gty = self.go_type(ty);
                        self.body
                            .push_str(&format!("{}var {} {} = {}\n", pad, gname, gty, val));
                    }
                    self.body.push_str(&format!("{}_ = {}\n", pad, gname));
                }
            }
            CheckedStmtKind::LetMatch {
                name,
                ty,
                match_stmt,
                ..
            } => {
                let gname = go_local_ident(name);
                let gty = self.go_type(ty);
                self.body.push_str(&format!("{}var {} {}\n", pad, gname, gty));
                self.emit_stmt(match_stmt, indent);
                self.body.push_str(&format!("{}_ = {}\n", pad, gname));
            }
            CheckedStmtKind::LetOrReturn {
                name,
                ty,
                expr,
                fallback,
                is_option,
                ..
            } => {
                let raw = self.emit_expr(expr, &mut prelude);
                self.emit_prelude(&prelude, indent);
                let tmp = self.fresh_tmp("orRet");
                self.body.push_str(&format!("{}{} := {}\n", pad, tmp, raw));
                if *is_option {
                    self.body
                        .push_str(&format!("{}if !{}.IsSome() {{\n", pad, tmp));
                } else {
                    self.body
                        .push_str(&format!("{}if !{}.IsOk() {{\n", pad, tmp));
                }
                let mut fb_prelude = Vec::new();
                let fb_val = self.emit_expr(fallback, &mut fb_prelude);
                self.emit_prelude(&fb_prelude, indent + 1);
                self.body.push_str(&format!("{}\treturn {}\n", pad, fb_val));
                self.body.push_str(&format!("{}}}\n", pad));
                let gname = go_local_ident(name);
                if matches!(ty, Type::Host { .. }) {
                    self.body
                        .push_str(&format!("{}{} := {}.Value()\n", pad, gname, tmp));
                } else {
                    let gty = self.go_type(ty);
                    self.body.push_str(&format!(
                        "{}var {} {} = {}.Value()\n",
                        pad, gname, gty, tmp
                    ));
                }
                self.body.push_str(&format!("{}_ = {}\n", pad, gname));
            }
            CheckedStmtKind::TargetBlock(map) => {
                if let Some(stmts) = map.get(&Target::Go) {
                    self.emit_stmts(stmts, indent);
                }
            }
            CheckedStmtKind::Set { name, value } => {
                let val = self.emit_expr(value, &mut prelude);
                let val = self.clone_if_collection(val, &value.ty);
                self.emit_prelude(&prelude, indent);
                self.body
                    .push_str(&format!("{}{} = {}\n", pad, go_local_ident(name), val));
            }
            CheckedStmtKind::Append { value, target, .. } => {
                let val = self.emit_expr(value, &mut prelude);
                let t = go_local_ident(target);
                self.emit_prelude(&prelude, indent);
                self.body
                    .push_str(&format!("{}{} = append({}, {})\n", pad, t, t, val));
            }
            CheckedStmtKind::Put {
                value, key, target, ..
            } => {
                let k = self.emit_expr(key, &mut prelude);
                let v = self.emit_expr(value, &mut prelude);
                self.emit_prelude(&prelude, indent);
                self.body.push_str(&format!(
                    "{}{}[{}] = {}\n",
                    pad,
                    go_local_ident(target),
                    k,
                    v
                ));
            }
            CheckedStmtKind::Remove { key, target, .. } => {
                let k = self.emit_expr(key, &mut prelude);
                self.emit_prelude(&prelude, indent);
                self.body.push_str(&format!(
                    "{}delete({}, {})\n",
                    pad,
                    go_local_ident(target),
                    k
                ));
            }
            CheckedStmtKind::If {
                condition,
                then_stmts,
                else_stmts,
            } => {
                let cond = self.emit_expr(condition, &mut prelude);
                self.emit_prelude(&prelude, indent);
                self.body.push_str(&format!("{}if {} {{\n", pad, cond));
                self.emit_stmts(then_stmts, indent + 1);
                if let Some(es) = else_stmts {
                    self.body.push_str(&format!("{}}} else {{\n", pad));
                    self.emit_stmts(es, indent + 1);
                }
                self.body.push_str(&format!("{}}}\n", pad));
            }
            CheckedStmtKind::ForEachList {
                var, list, body, ..
            } => {
                let l = self.emit_expr(list, &mut prelude);
                let v = go_local_ident(var);
                self.emit_prelude(&prelude, indent);
                self.body
                    .push_str(&format!("{}for _, {} := range {} {{\n", pad, v, l));
                self.body.push_str(&format!("{}\t_ = {}\n", pad, v));
                self.emit_stmts(body, indent + 1);
                self.body.push_str(&format!("{}}}\n", pad));
            }
            CheckedStmtKind::ForEachMap {
                key_var,
                val_var,
                key_ty,
                map,
                body,
                ..
            } => {
                let m = self.emit_expr(map, &mut prelude);
                let rt = self.use_rt();
                let keys_fn = match key_ty {
                    Type::Whole => "KeysOfInt64",
                    Type::Flag => "KeysOfBool",
                    _ => "KeysOfString",
                };
                let tmp = self.fresh_tmp("map");
                let kv = go_local_ident(key_var);
                let vv = go_local_ident(val_var);
                self.emit_prelude(&prelude, indent);
                self.body.push_str(&format!("{}{} := {}\n", pad, tmp, m));
                self.body.push_str(&format!(
                    "{}for _, {} := range {}.{}({}) {{\n",
                    pad, kv, rt, keys_fn, tmp
                ));
                self.body
                    .push_str(&format!("{}\t{} := {}[{}]\n", pad, vv, tmp, kv));
                self.body
                    .push_str(&format!("{}\t_, _ = {}, {}\n", pad, kv, vv));
                self.emit_stmts(body, indent + 1);
                self.body.push_str(&format!("{}}}\n", pad));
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
                let v = go_local_ident(var);
                let cmp = if *inclusive { "<=" } else { "<" };
                self.emit_prelude(&prelude, indent);
                self.body
                    .push_str(&format!("{}{} := {}\n", pad, end_tmp, e));
                self.body.push_str(&format!(
                    "{}for {} := {}; {} {} {}; {}++ {{\n",
                    pad, v, s, v, cmp, end_tmp, v
                ));
                self.body.push_str(&format!("{}\t_ = {}\n", pad, v));
                self.emit_stmts(body, indent + 1);
                self.body.push_str(&format!("{}}}\n", pad));
            }
            CheckedStmtKind::ForEachAwait {
                var, stream, body, ..
            } => {
                let s = self.emit_expr(stream, &mut prelude);
                let gvar = go_local_ident(var);
                self.emit_prelude(&prelude, indent);
                self.body
                    .push_str(&format!("{}for {} := range {} {{\n", pad, gvar, s));
                self.body.push_str(&format!("{}\t_ = {}\n", pad, gvar));
                self.emit_stmts(body, indent + 1);
                self.body.push_str(&format!("{}}}\n", pad));
            }
            CheckedStmtKind::While {
                condition, body, ..
            } => {
                let cond = self.emit_expr(condition, &mut prelude);
                self.emit_prelude(&prelude, indent);
                self.body.push_str(&format!("{}for {} {{\n", pad, cond));
                self.emit_stmts(body, indent + 1);
                self.body.push_str(&format!("{}}}\n", pad));
            }
            CheckedStmtKind::Match { subject, arms } => {
                let subj = self.emit_expr(subject, &mut prelude);
                let tmp = self.fresh_tmp("match");
                let matched = self.fresh_tmp("matched");
                self.emit_prelude(&prelude, indent);
                self.body.push_str(&format!("{}{} := {}\n", pad, tmp, subj));
                self.body.push_str(&format!("{}_ = {}\n", pad, tmp));
                self.body
                    .push_str(&format!("{}{} := false\n", pad, matched));
                for arm in arms {
                    for pat in expand_or_patterns(&arm.pattern) {
                        self.body
                            .push_str(&format!("{}if !{} {{\n", pad, matched));
                        self.emit_go_pattern_step(
                            &pat,
                            &tmp,
                            &matched,
                            arm.guard.as_ref(),
                            &arm.body,
                            indent + 1,
                        );
                        self.body.push_str(&format!("{}}}\n", pad));
                    }
                }
                let all_return = !arms.is_empty() && arms.iter().all(|a| stmts_always_return(&a.body));
                self.body.push_str(&format!(
                    "{}if !{} {{\n{}\tpanic(\"clarity: unreachable exhaustive check\")\n{}}}\n",
                    pad, matched, pad, pad
                ));
                if all_return {
                    self.body.push_str(&format!(
                        "{}panic(\"clarity: unreachable exhaustive check\")\n",
                        pad
                    ));
                }
            }
            CheckedStmtKind::Return(opt_expr) => {
                if let Some(e) = opt_expr {
                    let val = self.emit_expr(e, &mut prelude);
                    self.emit_prelude(&prelude, indent);
                    self.body.push_str(&format!("{}return {}\n", pad, val));
                } else {
                    self.body.push_str(&format!("{}return\n", pad));
                }
            }
            CheckedStmtKind::Throw(e) => {
                let val = self.emit_expr(e, &mut prelude);
                self.emit_prelude(&prelude, indent);
                self.body.push_str(&format!("{}panic({})\n", pad, val));
            }
            CheckedStmtKind::Yield(e) => {
                let val = self.emit_expr(e, &mut prelude);
                self.emit_prelude(&prelude, indent);
                self.body
                    .push_str(&format!("{}if !__yield({}) {{\n{}\treturn\n{}}}\n", pad, val, pad, pad));
            }
            CheckedStmtKind::YieldAll(e) => {
                let val = self.emit_expr(e, &mut prelude);
                let tmp = self.fresh_tmp("item");
                self.emit_prelude(&prelude, indent);
                self.body.push_str(&format!(
                    "{}for {} := range {} {{\n{}\tif !__yield({}) {{\n{}\t\treturn\n{}\t}}\n{}}}\n",
                    pad, tmp, val, pad, tmp, pad, pad, pad
                ));
            }
            CheckedStmtKind::Stop => {
                self.body.push_str(&format!("{}break\n", pad));
            }
            CheckedStmtKind::Skip => {
                self.body.push_str(&format!("{}continue\n", pad));
            }
            CheckedStmtKind::Always(call) => {
                let action = self.prepare_task(call, &mut prelude);
                self.emit_prelude(&prelude, indent);
                self.body.push_str(&format!("{pad}defer {action}\n"));
            }
            CheckedStmtKind::Prove(e) => {
                if self.in_test {
                    let cond = self.emit_expr(e, &mut prelude);
                    self.emit_prelude(&prelude, indent);
                    self.body.push_str(&format!(
                        "{}if !({}) {{\n{}\tpanic(\"prove assertion failed\")\n{}}}\n",
                        pad, cond, pad, pad
                    ));
                }
            }
            CheckedStmtKind::Provide { bindings, body, .. } => {
                self.body.push_str(&format!("{}{{\n", pad));
                let inner_pad = "\t".repeat(indent + 1);
                for binding in bindings {
                    if binding.handlers.is_empty() {
                        continue;
                    }
                    let cap_mod_id = binding.module_id.unwrap_or(self.module.id);
                    let cap_ty = self.go_capability_type(cap_mod_id, &binding.capability);
                    let cap_var = format!("__cap_{}", binding.capability.to_ascii_lowercase());
                    self.body
                        .push_str(&format!("{}{} := {}{{\n", inner_pad, cap_var, cap_ty));
                    let method_pad = "\t".repeat(indent + 2);
                    for h in &binding.handlers {
                        let mut ps = Vec::new();
                        for (pname, pty) in &h.params {
                            ps.push(format!("{} {}", go_local_ident(pname), self.go_type(pty)));
                        }
                        let ret_sig = if h.return_type == Type::Nothing {
                            String::new()
                        } else {
                            format!(" {}", self.go_type(&h.return_type))
                        };
                        self.body.push_str(&format!(
                            "{}{}: func({}){} {{\n",
                            method_pad,
                            to_pascal_case(&h.name),
                            ps.join(", "),
                            ret_sig
                        ));
                        self.emit_stmts(&h.body, indent + 3);
                        self.body.push_str(&format!("{}}},\n", method_pad));
                    }
                    self.body.push_str(&format!("{}}}\n", inner_pad));
                    self.body
                        .push_str(&format!("{}_ = {}\n", inner_pad, cap_var));
                }
                self.emit_stmts(body, indent + 1);
                self.body.push_str(&format!("{}}}\n", pad));
            }
            CheckedStmtKind::Together(tasks) => {
                self.imports.insert("sync".into(), None);
                let wg = self.fresh_tmp("group");
                let mut workers = String::new();
                for (name, call) in tasks {
                    let action = self.prepare_task(call, &mut prelude);
                    let n = go_local_ident(name);
                    let ty = self.go_type(&call.ty);
                    prelude.push(format!("var {n} {ty}; _ = {n}"));
                    workers.push_str(&format!(
                        "{pad}go func() {{defer {wg}.Done(); {n} = {action}}}()\n"
                    ));
                }
                self.emit_prelude(&prelude, indent);
                self.body.push_str(&format!(
                    "{pad}var {wg} sync.WaitGroup\n{pad}{wg}.Add({})\n{workers}{pad}{wg}.Wait()\n",
                    tasks.len()
                ));
            }
            CheckedStmtKind::Race {
                name,
                ty,
                branches,
                ..
            } => {
                let n = go_local_ident(name);
                let gty = self.go_type(ty);
                let async_mod_id = self
                    .program
                    .modules
                    .iter()
                    .position(|m| m.node_builtin.as_deref() == Some("clarity:async"));
                let mut branch_codes = Vec::with_capacity(branches.len());
                for (_, expr) in branches {
                    let mut bp = Vec::new();
                    let val = self.emit_expr(expr, &mut bp);
                    let body = if bp.is_empty() {
                        format!("return {val}")
                    } else {
                        format!("{}; return {val}", bp.join("; "))
                    };
                    branch_codes.push(body);
                }
                self.body.push_str(&format!("{pad}var {n} {gty}\n"));
                if let Some(mid) = async_mod_id {
                    let alias = self.use_local_module(mid);
                    let fns_lit = branch_codes
                        .iter()
                        .map(|b| format!("func() {gty} {{ {b} }}"))
                        .collect::<Vec<_>>()
                        .join(", ");
                    let ch = self.fresh_tmp("raceCh");
                    let t0 = self.fresh_tmp("t0");
                    let best = self.fresh_tmp("bestD");
                    let fnv = self.fresh_tmp("fn");
                    self.body.push_str(&format!(
                        "{pad}if {alias}.IsDeterministic() {{\n\
                         {pad}\t{t0} := {alias}.NowMs()\n\
                         {pad}\t{best} := int64(1 << 62)\n\
                         {pad}\tfor _, {fnv} := range []func() {gty}{{ {fns_lit} }} {{\n\
                         {pad}\t\t{alias}.SetClockMs({t0})\n\
                         {pad}\t\t__v := {fnv}()\n\
                         {pad}\t\t__d := {alias}.NowMs() - {t0}\n\
                         {pad}\t\tif __d < {best} {{ {best} = __d; {n} = __v }}\n\
                         {pad}\t}}\n\
                         {pad}\t{alias}.SetClockMs({t0} + {best})\n\
                         {pad}}} else {{\n\
                         {pad}\t{ch} := make(chan {gty}, {})\n",
                        branches.len()
                    ));
                    for b in &branch_codes {
                        self.body.push_str(&format!(
                            "{pad}\tgo func() {{ {ch} <- func() {gty} {{ {b} }}() }}()\n"
                        ));
                    }
                    self.body.push_str(&format!("{pad}\t{n} = <-{ch}\n{pad}}}\n"));
                } else {
                    let ch = self.fresh_tmp("raceCh");
                    self.body.push_str(&format!(
                        "{pad}{ch} := make(chan {gty}, {})\n",
                        branches.len()
                    ));
                    for b in &branch_codes {
                        self.body.push_str(&format!(
                            "{pad}go func() {{ {ch} <- func() {gty} {{ {b} }}() }}()\n"
                        ));
                    }
                    self.body.push_str(&format!("{pad}{n} = <-{ch}\n"));
                }
                self.body.push_str(&format!("{pad}_ = {n}\n"));
            }
            CheckedStmtKind::Discard(e) | CheckedStmtKind::Consume(e) => {
                let val = self.emit_expr(e, &mut prelude);
                self.emit_prelude(&prelude, indent);
                self.body.push_str(&format!("{}_ = {}\n", pad, val));
            }
            CheckedStmtKind::Expr(e) => {
                let val = self.emit_expr(e, &mut prelude);
                self.emit_prelude(&prelude, indent);
                self.body.push_str(&format!("{}{}\n", pad, val));
            }
        }
    }

    fn emit_go_pattern_step(
        &mut self,
        pat: &CheckedPattern,
        target: &str,
        matched: &str,
        guard: Option<&CheckedExpr>,
        body: &[CheckedStmt],
        indent: usize,
    ) {
        let queue = vec![(pat.clone(), target.to_string())];
        self.emit_go_pattern_queue(&queue, matched, guard, body, indent);
    }

    fn emit_go_pattern_queue(
        &mut self,
        queue: &[(CheckedPattern, String)],
        matched: &str,
        guard: Option<&CheckedExpr>,
        body: &[CheckedStmt],
        indent: usize,
    ) {
        let pad = "\t".repeat(indent);
        let Some(((pat, target), rest)) = queue.split_first() else {
            if let Some(g) = guard {
                let mut g_prelude = Vec::new();
                let g_expr = self.emit_expr(g, &mut g_prelude);
                self.emit_prelude(&g_prelude, indent);
                self.body.push_str(&format!("{}if {} {{\n", pad, g_expr));
                self.body
                    .push_str(&format!("{}\t{} = true\n", pad, matched));
                self.emit_stmts(body, indent + 1);
                self.body.push_str(&format!("{}}}\n", pad));
            } else {
                self.body.push_str(&format!("{}{} = true\n", pad, matched));
                self.emit_stmts(body, indent);
            }
            return;
        };

        match pat {
            CheckedPattern::Wildcard => {
                self.emit_go_pattern_queue(rest, matched, guard, body, indent);
            }
            CheckedPattern::Bind { name, .. } => {
                if name != "_" {
                    let gn = go_local_ident(name);
                    self.body
                        .push_str(&format!("{}{} := {}\n", pad, gn, target));
                    self.body.push_str(&format!("{}_ = {}\n", pad, gn));
                }
                self.emit_go_pattern_queue(rest, matched, guard, body, indent);
            }
            CheckedPattern::IntLit(v) => {
                self.body
                    .push_str(&format!("{}if {} == int64({}) {{\n", pad, target, v));
                self.emit_go_pattern_queue(rest, matched, guard, body, indent + 1);
                self.body.push_str(&format!("{}}}\n", pad));
            }
            CheckedPattern::DecimalLit(v) => {
                self.body.push_str(&format!(
                    "{}if {} == float64({}) {{\n",
                    pad,
                    target,
                    format_float(*v)
                ));
                self.emit_go_pattern_queue(rest, matched, guard, body, indent + 1);
                self.body.push_str(&format!("{}}}\n", pad));
            }
            CheckedPattern::BoolLit(b) => {
                self.body.push_str(&format!(
                    "{}if {} == {} {{\n",
                    pad,
                    target,
                    if *b { "true" } else { "false" }
                ));
                self.emit_go_pattern_queue(rest, matched, guard, body, indent + 1);
                self.body.push_str(&format!("{}}}\n", pad));
            }
            CheckedPattern::StringLit(s) => {
                self.body.push_str(&format!(
                    "{}if {} == {} {{\n",
                    pad,
                    target,
                    escape_string_literal(s)
                ));
                self.emit_go_pattern_queue(rest, matched, guard, body, indent + 1);
                self.body.push_str(&format!("{}}}\n", pad));
            }
            CheckedPattern::None => {
                self.body
                    .push_str(&format!("{}if !{}.IsSome() {{\n", pad, target));
                self.emit_go_pattern_queue(rest, matched, guard, body, indent + 1);
                self.body.push_str(&format!("{}}}\n", pad));
            }
            CheckedPattern::Some(inner) => {
                self.body
                    .push_str(&format!("{}if {}.IsSome() {{\n", pad, target));
                let nv = self.fresh_tmp("p");
                self.body
                    .push_str(&format!("{}\t{} := {}.Value()\n", pad, nv, target));
                self.body.push_str(&format!("{}\t_ = {}\n", pad, nv));
                let mut next_q = vec![((**inner).clone(), nv)];
                next_q.extend_from_slice(rest);
                self.emit_go_pattern_queue(&next_q, matched, guard, body, indent + 1);
                self.body.push_str(&format!("{}}}\n", pad));
            }
            CheckedPattern::Ok(inner) => {
                self.body
                    .push_str(&format!("{}if {}.IsOk() {{\n", pad, target));
                let nv = self.fresh_tmp("p");
                self.body
                    .push_str(&format!("{}\t{} := {}.Value()\n", pad, nv, target));
                self.body.push_str(&format!("{}\t_ = {}\n", pad, nv));
                let mut next_q = vec![((**inner).clone(), nv)];
                next_q.extend_from_slice(rest);
                self.emit_go_pattern_queue(&next_q, matched, guard, body, indent + 1);
                self.body.push_str(&format!("{}}}\n", pad));
            }
            CheckedPattern::Error(inner) => {
                self.body
                    .push_str(&format!("{}if !{}.IsOk() {{\n", pad, target));
                let nv = self.fresh_tmp("p");
                self.body
                    .push_str(&format!("{}\t{} := {}.Err()\n", pad, nv, target));
                self.body.push_str(&format!("{}\t_ = {}\n", pad, nv));
                let mut next_q = vec![((**inner).clone(), nv)];
                next_q.extend_from_slice(rest);
                self.emit_go_pattern_queue(&next_q, matched, guard, body, indent + 1);
                self.body.push_str(&format!("{}}}\n", pad));
            }
            CheckedPattern::Variant {
                module_id,
                choice_name,
                variant_name,
                fields,
            } => {
                let ch = self.program.choice_def(*module_id, choice_name);
                let public = ch.map(|c| c.public).unwrap_or(true);
                let mod_prefix = if self.is_same_go_package(*module_id) {
                    String::new()
                } else {
                    format!("{}.", self.use_local_module(*module_id))
                };
                let vstruct = go_variant_struct_name(choice_name, variant_name, public);
                let vv = self.fresh_tmp("v");
                let okv = self.fresh_tmp("ok");
                self.body.push_str(&format!(
                    "{}if {}, {} := {}.({}{}); {} {{\n",
                    pad, vv, okv, target, mod_prefix, vstruct, okv
                ));
                self.body.push_str(&format!("{}\t_ = {}\n", pad, vv));
                let mut next_q = Vec::with_capacity(fields.len() + rest.len());
                for (fname, _, fpat) in fields {
                    if matches!(fpat, CheckedPattern::Wildcard) {
                        continue;
                    }
                    let fv = self.fresh_tmp("p");
                    self.body.push_str(&format!(
                        "{}\t{} := {}.{}\n",
                        pad,
                        fv,
                        vv,
                        to_pascal_case(fname)
                    ));
                    self.body.push_str(&format!("{}\t_ = {}\n", pad, fv));
                    next_q.push((fpat.clone(), fv));
                }
                next_q.extend_from_slice(rest);
                self.emit_go_pattern_queue(&next_q, matched, guard, body, indent + 1);
                self.body.push_str(&format!("{}}}\n", pad));
            }
            CheckedPattern::Record { fields, .. } => {
                let mut next_q = Vec::with_capacity(fields.len() + rest.len());
                for (fname, _, fpat) in fields {
                    if matches!(fpat, CheckedPattern::Wildcard) {
                        continue;
                    }
                    let fv = self.fresh_tmp("p");
                    self.body.push_str(&format!(
                        "{}{} := {}.{}\n",
                        pad,
                        fv,
                        target,
                        to_pascal_case(fname)
                    ));
                    self.body.push_str(&format!("{}_ = {}\n", pad, fv));
                    next_q.push((fpat.clone(), fv));
                }
                next_q.extend_from_slice(rest);
                self.emit_go_pattern_queue(&next_q, matched, guard, body, indent);
            }
            CheckedPattern::List {
                elem_ty,
                elements,
                rest: rest_bind,
            } => {
                let cmp = if rest_bind.is_some() { ">=" } else { "==" };
                self.body.push_str(&format!(
                    "{}if int64(len({})) {} int64({}) {{\n",
                    pad,
                    target,
                    cmp,
                    elements.len()
                ));
                let mut next_q = Vec::with_capacity(elements.len() + rest.len());
                for (i, epat) in elements.iter().enumerate() {
                    if matches!(epat, CheckedPattern::Wildcard) {
                        continue;
                    }
                    let ev = self.fresh_tmp("p");
                    self.body
                        .push_str(&format!("{}\t{} := {}[{}]\n", pad, ev, target, i));
                    self.body.push_str(&format!("{}\t_ = {}\n", pad, ev));
                    next_q.push((epat.clone(), ev));
                }
                if let Some(rname) = rest_bind
                    && rname != "_"
                {
                    let gn = go_local_ident(rname);
                    let et = self.go_type(elem_ty);
                    self.body.push_str(&format!(
                        "{}\t{} := append([]{}(nil), {}[{}:]...)\n",
                        pad,
                        gn,
                        et,
                        target,
                        elements.len()
                    ));
                    self.body.push_str(&format!("{}\t_ = {}\n", pad, gn));
                }
                next_q.extend_from_slice(rest);
                self.emit_go_pattern_queue(&next_q, matched, guard, body, indent + 1);
                self.body.push_str(&format!("{}}}\n", pad));
            }
            CheckedPattern::Or(alts) => {
                for alt in alts {
                    let mut next_q = vec![(alt.clone(), target.clone())];
                    next_q.extend_from_slice(rest);
                    self.emit_go_pattern_queue(&next_q, matched, guard, body, indent);
                }
            }
        }
    }

    fn clone_if_collection(&mut self, expr: String, ty: &Type) -> String {
        match ty {
            Type::List(_) => {
                let rt = self.use_rt();
                format!("{}.CloneList({})", rt, expr)
            }
            Type::Map(_, _) => {
                let rt = self.use_rt();
                format!("{}.CloneMap({})", rt, expr)
            }
            _ => expr,
        }
    }

    fn emit_expr(&mut self, expr: &CheckedExpr, prelude: &mut Vec<String>) -> String {
        match &expr.kind {
            CheckedExprKind::IntLit(v) => format!("int64({})", v),
            CheckedExprKind::DecimalLit(v) => format!("float64({})", format_float(*v)),
            CheckedExprKind::BoolLit(v) => if *v { "true" } else { "false" }.to_string(),
            CheckedExprKind::StringLit(s) => escape_string_literal(s),
            CheckedExprKind::InterpolatedString(parts) => {
                self.use_fmt();
                let mut fmt_str = String::new();
                let mut fmt_args = Vec::new();
                for p in parts {
                    match p {
                        CheckedStringPart::Literal(lit) => {
                            fmt_str.push_str(&lit.replace('%', "%%"));
                        }
                        CheckedStringPart::Expr(e) => {
                            let v = self.emit_expr(e, prelude);
                            let spec = match e.ty {
                                Type::Text => "%s",
                                Type::Whole => "%d",
                                Type::Decimal => "%g",
                                Type::Flag => "%t",
                                _ => "%v",
                            };
                            fmt_str.push_str(spec);
                            fmt_args.push(v);
                        }
                    }
                }
                if fmt_args.is_empty() {
                    escape_string_literal(&fmt_str.replace("%%", "%"))
                } else {
                    format!(
                        "fmt.Sprintf({}, {})",
                        escape_string_literal(&fmt_str),
                        fmt_args.join(", ")
                    )
                }
            }
            CheckedExprKind::LocalVar(name) => go_local_ident(name),
            CheckedExprKind::SelfField(name) => format!("self.{}", go_local_ident(name)),
            CheckedExprKind::ClassRef { name, .. } => to_pascal_case(name),
            CheckedExprKind::ClassMethodCall {
                receiver,
                method_name,
                args,
                ..
            } => {
                let recv = self.emit_expr(receiver, prelude);
                let ra: Vec<String> = args.iter().map(|a| self.emit_expr(a, prelude)).collect();
                format!("{}.{}({})", recv, to_pascal_case(method_name), ra.join(", "))
            }
            CheckedExprKind::Await(inner) => self.emit_expr(inner, prelude),
            CheckedExprKind::ObjectLit(fields) => {
                let fs: Vec<String> = fields
                    .iter()
                    .map(|(k, v)| {
                        format!(
                            "{}: {}",
                            escape_string_literal(k),
                            self.emit_expr(v, prelude)
                        )
                    })
                    .collect();
                format!("map[string]any{{{}}}", fs.join(", "))
            }
            CheckedExprKind::TargetCast {
                expr: inner,
                target_type,
            } => {
                format!("{}({})", target_type, self.emit_expr(inner, prelude))
            }
            CheckedExprKind::HostSymbol {
                package,
                original_name,
                is_namespace,
                ..
            } => {
                if let Some(resolved_pkg) = self.resolve_ext_pkg(package) {
                    let alias = self.use_ext_pkg(&resolved_pkg);
                    if *is_namespace {
                        alias
                    } else {
                        let sym = original_name.as_deref().unwrap_or("");
                        format!("{}.{}", alias, sym)
                    }
                } else if *is_namespace {
                    String::new()
                } else {
                    original_name.clone().unwrap_or_default()
                }
            }
            CheckedExprKind::HostMember {
                target_expr,
                member,
                ..
            } => {
                let target = self.emit_expr(target_expr, prelude);
                if target.is_empty() {
                    member.clone()
                } else {
                    format!("{}.{}", target, member)
                }
            }
            CheckedExprKind::HostCall {
                callee,
                args,
                go_int_casts,
                go_returns_error,
                go_wrap_int64,
                ..
            } => {
                let c = self.emit_expr(callee, prelude);
                let ra: Vec<String> = args
                    .iter()
                    .enumerate()
                    .map(|(i, a)| {
                        let rendered = self.emit_expr(a, prelude);
                        if go_int_casts.get(i).copied().unwrap_or(false) {
                            format!("int({})", rendered)
                        } else {
                            rendered
                        }
                    })
                    .collect();
                let raw_call = format!("{}({})", c, ra.join(", "));
                if *go_returns_error {
                    let rt = self.use_rt();
                    let (ok_ty, is_nothing) = match &expr.ty {
                        Type::Result(ok, _) => {
                            (self.go_type_arg(ok), **ok == Type::Nothing)
                        }
                        _ => ("struct{}".to_string(), true),
                    };
                    if is_nothing {
                        format!(
                            "func() {rt}.Result[struct{{}}, string] {{ if __e := {call}; __e != nil {{ return {rt}.Err[struct{{}}, string](__e.Error()) }}; return {rt}.Ok[struct{{}}, string](struct{{}}{{}}) }}()",
                            rt = rt,
                            call = raw_call
                        )
                    } else {
                        let v_expr = if *go_wrap_int64 { "int64(__v)" } else { "__v" };
                        format!(
                            "func() {rt}.Result[{ok}, string] {{ __v, __e := {call}; if __e != nil {{ return {rt}.Err[{ok}, string](__e.Error()) }}; return {rt}.Ok[{ok}, string]({v}) }}()",
                            rt = rt,
                            ok = ok_ty,
                            call = raw_call,
                            v = v_expr
                        )
                    }
                } else if *go_wrap_int64 {
                    format!("int64({})", raw_call)
                } else {
                    raw_call
                }
            }
            CheckedExprKind::HostNew { callee, args, .. } => {
                let c = self.emit_expr(callee, prelude);
                let ra: Vec<String> = args.iter().map(|a| self.emit_expr(a, prelude)).collect();
                format!("{}({})", c, ra.join(", "))
            }
            CheckedExprKind::FuncRef { module_id, name } => {
                self.qualified_func_name(*module_id, name)
            }
            CheckedExprKind::ExternalFuncRef { name, .. } => {
                format!("clarityExt_{}", name)
            }
            CheckedExprKind::NoneLit => {
                let rt = self.use_rt();
                let inner = match &expr.ty {
                    Type::Optional(t) => self.go_type(t),
                    _ => "any".to_string(),
                };
                format!("{}.None[{}]()", rt, inner)
            }
            CheckedExprKind::ListLit(items) => {
                let gty = self.go_type(&expr.ty);
                let vals: Vec<String> = items
                    .iter()
                    .map(|i| self.emit_expr(i, prelude))
                    .collect();
                format!("{}{{{}}}", gty, vals.join(", "))
            }
            CheckedExprKind::MapLit(entries) => {
                let gty = self.go_type(&expr.ty);
                let pairs: Vec<String> = entries
                    .iter()
                    .map(|(k, v)| {
                        format!(
                            "{}: {}",
                            self.emit_expr(k, prelude),
                            self.emit_expr(v, prelude)
                        )
                    })
                    .collect();
                format!("{}{{{}}}", gty, pairs.join(", "))
            }
            CheckedExprKind::RecordLit {
                module_id: _,
                name: _,
                fields,
            } => {
                let rec_ty = self.go_type(&expr.ty);
                let fs: Vec<String> = fields
                    .iter()
                    .map(|(n, e)| format!("{}: {}", to_pascal_case(n), self.emit_expr(e, prelude)))
                    .collect();
                format!("{}{{{}}}", rec_ty, fs.join(", "))
            }
            CheckedExprKind::RecordUpdate {
                module_id: _,
                name: _,
                base,
                updates,
            } => {
                let b = self.emit_expr(base, prelude);
                let rec_ty = self.go_type(&expr.ty);
                let tmp = self.fresh_tmp("upd");
                let mut lines = vec![format!("{} := {}", tmp, b)];
                for (fname, fexpr) in updates {
                    let val = self.emit_expr(fexpr, prelude);
                    lines.push(format!("{}.{} = {}", tmp, to_pascal_case(fname), val));
                }
                lines.push(format!("return {}", tmp));
                format!("func() {} {{ {} }}()", rec_ty, lines.join("; "))
            }
            CheckedExprKind::ChoiceUnit {
                module_id,
                choice_name,
                variant_name,
            } => {
                let ch = self.program.choice_def(*module_id, choice_name);
                let public = ch.map(|c| c.public).unwrap_or(true);
                let vstruct = go_variant_struct_name(choice_name, variant_name, public);
                let iface = self.go_type(&expr.ty);
                let vtype_args = match &expr.ty {
                    Type::Choice { type_args, .. } => self.append_go_type_args(String::new(), type_args),
                    _ => String::new(),
                };
                if self.is_same_go_package(*module_id) {
                    format!("{}({}{}{{}})", iface, vstruct, vtype_args)
                } else {
                    let alias = self.use_local_module(*module_id);
                    format!("{}({}.{}{}{{}})", iface, alias, vstruct, vtype_args)
                }
            }
            CheckedExprKind::ChoiceConstruct {
                module_id,
                choice_name,
                variant_name,
                args,
            } => {
                let ch = self.program.choice_def(*module_id, choice_name);
                let public = ch.map(|c| c.public).unwrap_or(true);
                let vstruct = go_variant_struct_name(choice_name, variant_name, public);
                let iface = self.go_type(&expr.ty);
                let vtype_args = match &expr.ty {
                    Type::Choice { type_args, .. } => self.append_go_type_args(String::new(), type_args),
                    _ => String::new(),
                };
                let fs: Vec<String> = args
                    .iter()
                    .map(|(n, e)| format!("{}: {}", to_pascal_case(n), self.emit_expr(e, prelude)))
                    .collect();
                if self.is_same_go_package(*module_id) {
                    format!("{}({}{}{{{}}})", iface, vstruct, vtype_args, fs.join(", "))
                } else {
                    let alias = self.use_local_module(*module_id);
                    format!("{}({}.{}{}{{{}}})", iface, alias, vstruct, vtype_args, fs.join(", "))
                }
            }
            CheckedExprKind::FieldAccess { target, field } => {
                format!("{}.{}", self.emit_expr(target, prelude), to_pascal_case(field))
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
                    to_pascal_case(method),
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
                        let fname = self.qualified_func_name(*module_id, name);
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
                        format!("{}({})", fname, rendered_args.join(", "))
                    }
                    CallTarget::External { name, .. } => {
                        format!("clarityExt_{}({})", name, rendered_args.join(", "))
                    }
                    CallTarget::CExtern {
                        library, symbol, ..
                    } => {
                        format!(
                            "func() any {{ panic(\"C FFI {}::{} requires clarity compile\") }}()",
                            library, symbol
                        )
                    }
                    CallTarget::Indirect(e) => {
                        let f = self.emit_expr(e, prelude);
                        format!("({})({})", f, rendered_args.join(", "))
                    }
                    CallTarget::Builtin(b) => match b {
                        BuiltinFunc::Print => {
                            self.use_fmt();
                            format!("fmt.Println({})", rendered_args[0])
                        }
                        BuiltinFunc::ReadFile => {
                            let rt = self.use_rt();
                            format!("{}.ReadFile({})", rt, rendered_args[0])
                        }
                        BuiltinFunc::WriteFile => {
                            let rt = self.use_rt();
                            format!("{}.WriteFile({}, {})", rt, rendered_args[0], rendered_args[1])
                        }
                        BuiltinFunc::ClockMs => {
                            let rt = self.use_rt();
                            format!("{}.ClockMs()", rt)
                        }
                        BuiltinFunc::ServeHttpOnce => {
                            let rt = self.use_rt();
                            format!(
                                "{}.ServeHttpOnce({}, {})",
                                rt, rendered_args[0], rendered_args[1]
                            )
                        }
                        BuiltinFunc::CReadI64
                        | BuiltinFunc::CWriteI64
                        | BuiltinFunc::CReadF64
                        | BuiltinFunc::CWriteF64
                        | BuiltinFunc::CReadU8
                        | BuiltinFunc::CWriteU8
                        | BuiltinFunc::CReadCStr => {
                            "func() any { panic(\"C memory intrinsics require clarity compile\") }()"
                                .to_string()
                        }
                        BuiltinFunc::ToText => {
                            let rt = self.use_rt();
                            format!("{}.ToText({})", rt, rendered_args[0])
                        }
                        BuiltinFunc::JsonEscape => {
                            let rt = self.use_rt();
                            format!("{}.JsonEscape({})", rt, rendered_args[0])
                        }
                        BuiltinFunc::SqlEscape => {
                            let rt = self.use_rt();
                            format!("{}.SqlEscape({})", rt, rendered_args[0])
                        }
                        BuiltinFunc::ParseWhole => {
                            let rt = self.use_rt();
                            format!("{}.ParseWhole({})", rt, rendered_args[0])
                        }
                        BuiltinFunc::ParseDecimal => {
                            let rt = self.use_rt();
                            format!("{}.ParseDecimal({})", rt, rendered_args[0])
                        }
                        BuiltinFunc::SafeDivide => {
                            let rt = self.use_rt();
                            format!(
                                "{}.SafeDivide({}, {})",
                                rt, rendered_args[0], rendered_args[1]
                            )
                        }
                        BuiltinFunc::Contains => {
                            let rt = self.use_rt();
                            match args[0].ty {
                                Type::Text => format!(
                                    "{}.ContainsText({}, {})",
                                    rt, rendered_args[0], rendered_args[1]
                                ),
                                Type::List(_) => format!(
                                    "{}.ContainsList({}, {})",
                                    rt, rendered_args[0], rendered_args[1]
                                ),
                                Type::Map(_, _) => format!(
                                    "{}.ContainsMap({}, {})",
                                    rt, rendered_args[0], rendered_args[1]
                                ),
                                _ => "false".to_string(),
                            }
                        }
                        BuiltinFunc::KeysOf => {
                            let rt = self.use_rt();
                            let kfn = match &args[0].ty {
                                Type::Map(k, _) => match k.as_ref() {
                                    Type::Whole => "KeysOfInt64",
                                    Type::Flag => "KeysOfBool",
                                    _ => "KeysOfString",
                                },
                                _ => "KeysOfString",
                            };
                            format!("{}.{}({})", rt, kfn, rendered_args[0])
                        }
                        BuiltinFunc::Combine => {
                            let rt = self.use_rt();
                            format!("{}.Combine({})", rt, rendered_args[0])
                        }
                        BuiltinFunc::Ok => {
                            let rt = self.use_rt();
                            let (ot, et) = match &expr.ty {
                                Type::Result(o, e) => (self.go_type_arg(o), self.go_type_arg(e)),
                                _ => ("any".to_string(), "any".to_string()),
                            };
                            format!("{}.Ok[{}, {}]({})", rt, ot, et, rendered_args[0])
                        }
                        BuiltinFunc::Error => {
                            let rt = self.use_rt();
                            let (ot, et) = match &expr.ty {
                                Type::Result(o, e) => (self.go_type_arg(o), self.go_type_arg(e)),
                                _ => ("any".to_string(), "any".to_string()),
                            };
                            format!("{}.Err[{}, {}]({})", rt, ot, et, rendered_args[0])
                        }
                        BuiltinFunc::Some => {
                            let rt = self.use_rt();
                            format!("{}.Some({})", rt, rendered_args[0])
                        }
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
                    CombinatorKind::ResultMap => {
                        let rt = self.use_rt();
                        format!("{}.Map({}, {})", rt, r, a)
                    }
                    CombinatorKind::ResultAndThen => {
                        let rt = self.use_rt();
                        format!("{}.AndThen({}, {})", rt, r, a)
                    }
                    CombinatorKind::ResultMapError => {
                        let rt = self.use_rt();
                        format!("{}.MapErr({}, {})", rt, r, a)
                    }
                    CombinatorKind::ResultOrElse => {
                        let rt = self.use_rt();
                        format!("{}.OrElse({}, {})", rt, r, a)
                    }
                    CombinatorKind::ResultUnwrapOr => format!("({}).UnwrapOr({})", r, a),
                    CombinatorKind::OptionMap => {
                        let rt = self.use_rt();
                        format!("{}.OptionMap({}, {})", rt, r, a)
                    }
                    CombinatorKind::OptionAndThen => {
                        let rt = self.use_rt();
                        format!("{}.OptionAndThen({}, {})", rt, r, a)
                    }
                    CombinatorKind::OptionUnwrapOr => format!("({}).UnwrapOr({})", r, a),
                    CombinatorKind::OptionOkOr => {
                        let rt = self.use_rt();
                        format!("{}.OptionOkOr({}, {})", rt, r, a)
                    }
                }
            }
            CheckedExprKind::Lambda {
                params,
                ret_ty,
                body,
                ..
            } => {
                let mut ps = Vec::new();
                for (n, t) in params {
                    let gt = self.go_type(t);
                    ps.push(format!("{} {}", go_local_ident(n), gt));
                }
                let ret_s = if *ret_ty == Type::Nothing {
                    String::new()
                } else {
                    format!(" {}", self.go_type(ret_ty))
                };
                match body {
                    CheckedLambdaBody::Expr(e) => {
                        let mut b_pre = Vec::new();
                        let val = self.emit_expr(e, &mut b_pre);
                        let mut lines = b_pre;
                        if *ret_ty == Type::Nothing {
                            lines.push(val);
                        } else {
                            lines.push(format!("return {}", val));
                        }
                        format!("func({}){} {{ {} }}", ps.join(", "), ret_s, lines.join("; "))
                    }
                    CheckedLambdaBody::Block(stmts) => {
                        let saved = std::mem::take(&mut self.body);
                        self.emit_stmts(stmts, 2);
                        let block_code = std::mem::replace(&mut self.body, saved);
                        format!("func({}){} {{\n{}}}", ps.join(", "), ret_s, block_code)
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
                    BinaryOp::Div => format!("({} / {})", l, r),
                    BinaryOp::Mod => format!("({} % {})", l, r),
                    BinaryOp::JoinText => format!("({} + {})", l, r),
                    BinaryOp::Eq => {
                        if left.ty.is_printable_scalar() {
                            format!("({} == {})", l, r)
                        } else {
                            let rt = self.use_rt();
                            format!("{}.Equals({}, {})", rt, l, r)
                        }
                    }
                    BinaryOp::Neq => {
                        if left.ty.is_printable_scalar() {
                            format!("({} != {})", l, r)
                        } else {
                            let rt = self.use_rt();
                            format!("(!{}.Equals({}, {}))", rt, l, r)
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
                    StateCheckKind::IsOk => format!("({}).IsOk()", v),
                    StateCheckKind::IsError => format!("({}).IsErr()", v),
                    StateCheckKind::IsSome => format!("({}).IsSome()", v),
                    StateCheckKind::IsNone => format!("({}).IsNone()", v),
                }
            }
            CheckedExprKind::OrFail {
                expr: inner,
                err_ty,
                enclosing_ok_ty,
                in_generator,
                ..
            } => {
                let v = self.emit_expr(inner, prelude);
                let rt = self.use_rt();
                let enc_ok_gty = self.go_type_arg(enclosing_ok_ty);
                let err_gty = self.go_type_arg(err_ty);
                let tmp = self.fresh_tmp("try");
                prelude.push(format!("{} := {}", tmp, v));
                if *in_generator {
                    prelude.push(format!(
                        "if {}.IsErr() {{ __yield({}.Err[{}, {}]({}.Err())); return }}",
                        tmp, rt, enc_ok_gty, err_gty, tmp
                    ));
                } else {
                    prelude.push(format!(
                        "if {}.IsErr() {{ return {}.Err[{}, {}]({}.Err()) }}",
                        tmp, rt, enc_ok_gty, err_gty, tmp
                    ));
                }
                format!("{}.Value()", tmp)
            }
            CheckedExprKind::OrDefault {
                expr: inner,
                fallback,
                ..
            } => {
                let v = self.emit_expr(inner, prelude);
                let fb = self.emit_expr(fallback, prelude);
                format!("({}).UnwrapOr({})", v, fb)
            }
            CheckedExprKind::LengthOf(inner) => {
                let v = self.emit_expr(inner, prelude);
                match inner.ty {
                    Type::Text => {
                        let rt = self.use_rt();
                        format!("{}.TextLen({})", rt, v)
                    }
                    _ => format!("int64(len({}))", v),
                }
            }
            CheckedExprKind::ItemAt { index, list } => {
                let rt = self.use_rt();
                let l = self.emit_expr(list, prelude);
                let i = self.emit_expr(index, prelude);
                format!("{}.ItemAt({}, {})", rt, l, i)
            }
            CheckedExprKind::ValueAt { key, map } => {
                let rt = self.use_rt();
                let m = self.emit_expr(map, prelude);
                let k = self.emit_expr(key, prelude);
                format!("{}.ValueAt({}, {})", rt, m, k)
            }
            CheckedExprKind::Between {
                value,
                low,
                high,
                negated,
            } => {
                let v = self.emit_expr(value, prelude);
                let tmp = self.fresh_tmp("between");
                prelude.push(format!("{} := {}", tmp, v));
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
                let ty = self.go_type(&expr.ty);
                if policy.timeout.is_some() || policy.wait_ms > 0 {
                    self.imports.insert("time".into(), None);
                }
                let (start, deadline) = if let Some((n, failure)) = &policy.timeout {
                    let timeout = self.emit_expr(failure, prelude);
                    (
                        format!("__end := time.Now().Add({n}*time.Millisecond)"),
                        format!("if time.Until(__end) <= 0 {{return {timeout}}}"),
                    )
                } else {
                    (String::new(), String::new())
                };
                let delay = format!("{}*time.Millisecond", policy.wait_ms);
                let wait = match (policy.wait_ms, &policy.timeout) {
                    (0, _) => String::new(),
                    (_, Some(_)) => format!("time.Sleep(min({delay},time.Until(__end)))"),
                    _ => format!("time.Sleep({delay})"),
                };
                let retries = policy.retries;
                format!(
                    "func() {ty} {{
                    {start}
                    for __attempt:=0;;__attempt++ {{
                        {deadline}
                        __result := {action}
                        {deadline}
                        if __result.IsOk() || __attempt >= {retries} {{return __result}}
                        {wait}
                    }}
                }}()"
                )
            }
            CheckedExprKind::Batch {
                list,
                item,
                call,
                limit,
            } => {
                self.imports.insert("sync".into(), None);
                let source = self.emit_expr(list, prelude);
                let ty = self.go_type(&expr.ty);
                let v = go_local_ident(item);
                let mut pre = vec![];
                let action = self.emit_expr(call, &mut pre);
                let args = pre.join("\n");
                format!(
                    "func() {ty} {{
                    __src := {source}
                    __out := make({ty},len(__src))
                    var __wg sync.WaitGroup
                    for __i,{v} := range __src {{
                        _ = {v}
                        __wg.Add(1)
                        go func() {{
                            defer __wg.Done()
                            {args}
                            __out[__i] = {action}
                        }}()
                        if (__i+1)%{limit} == 0 {{__wg.Wait()}}
                    }}
                    __wg.Wait()
                    return __out
                }}()"
                )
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
                    .unwrap_or_else(|| "9223372036854775807".into());
                let v = go_local_ident(crate::ast::QUERY_ROW);
                let ty = self.go_type(&list.ty);
                let mut checks = String::new();
                for f in filters {
                    let mut pre = vec![];
                    let cond = self.emit_expr(f, &mut pre);
                    if !pre.is_empty() {
                        checks.push_str(&pre.join("; "));
                        checks.push_str("; ");
                    }
                    checks.push_str(&format!("if !({cond}) {{continue}}; "));
                }
                let mut finish = String::new();
                let mut stop = "if int64(len(__rows)) >= __limit {break}";
                if let Some((field, desc)) = order {
                    self.imports.insert("sort".into(), None);
                    let k = to_pascal_case(field);
                    let cmp = if *desc { ">" } else { "<" };
                    finish = format!(
                        "sort.SliceStable(__rows,func(i,j int) bool {{ return __rows[i].{k} {cmp} __rows[j].{k} }}); if int64(len(__rows))>__limit {{return __rows[:__limit]}}; "
                    );
                    stop = "";
                }
                format!(
                    "func(__src {ty}, __limit int64) {ty} {{ __rows:=make({ty},0); if __limit<=0 {{return __rows}}; for _,{v}:=range __src {{ {checks} __rows=append(__rows,{v}); {stop} }}; {finish}return __rows }}({src},{limit})"
                )
            }
            CheckedExprKind::Distinct(list) => {
                let ty = self.go_type(&list.ty);
                let Type::List(t) = &list.ty else {
                    unreachable!()
                };
                let elem = self.go_type(t);
                let src = self.emit_expr(list, prelude);
                format!(
                    "func() {ty} {{ __seen:=map[{elem}]bool{{}}; __out:=make({ty},0); for _,v:=range ({src}) {{ if !__seen[v] {{ __seen[v]=true; __out=append(__out,v) }} }}; return __out }}()"
                )
            }
            CheckedExprKind::OptionalField {
                target,
                field,
                flatten,
            } => {
                let Type::Optional(t) = &target.ty else {
                    unreachable!()
                };
                let Type::Optional(u) = &expr.ty else {
                    unreachable!()
                };
                let rt = self.use_rt();
                let op = if *flatten {
                    "OptionAndThen"
                } else {
                    "OptionMap"
                };
                format!(
                    "{rt}.{op}({},func(v {}) {} {{return v.{}}})",
                    self.emit_expr(target, prelude),
                    self.go_type(t),
                    self.go_type(if *flatten { &expr.ty } else { u }),
                    to_pascal_case(field)
                )
            }
            CheckedExprKind::Clamp { value, low, high } => format!(
                "min(max({},{}),{})",
                self.emit_expr(value, prelude),
                self.emit_expr(low, prelude),
                self.emit_expr(high, prelude)
            ),
            CheckedExprKind::Round(value) => {
                self.imports.insert("math".into(), None);
                format!(
                    "func(x float64) float64 {{ base:=math.Floor(x); if x-base>=0.5 {{return base+1}}; return base }}({})",
                    self.emit_expr(value, prelude)
                )
            }
            CheckedExprKind::Percent {
                value,
                rate,
                subtract,
            } => {
                self.imports.insert("math/big".into(), None);
                let op = if *subtract { "Sub" } else { "Add" };
                format!(
                    "func(v,r int64) int64 {{ n:=big.NewInt(100); n.{op}(n,big.NewInt(r)); n.Mul(n,big.NewInt(v)); n.Add(n,big.NewInt(50)); return n.Div(n,big.NewInt(100)).Int64() }}({},{})",
                    self.emit_expr(value, prelude),
                    self.emit_expr(rate, prelude)
                )
            }
            CheckedExprKind::LastOf(list) => {
                let rt = self.use_rt();
                let l = self.emit_expr(list, prelude);
                let elem_ty = match &expr.ty {
                    Type::Optional(inner) => self.go_type_arg(inner),
                    _ => "any".to_string(),
                };
                format!(
                    "func() {rt}.Option[{elem_ty}] {{ __l := {l}; if len(__l) == 0 {{ return {rt}.None[{elem_ty}]() }}; return {rt}.Some(__l[len(__l)-1]) }}()"
                )
            }
            CheckedExprKind::FilterList {
                item_var,
                item_ty,
                list,
                predicate,
            } => {
                let l = self.emit_expr(list, prelude);
                let elem_gty = self.go_type(item_ty);
                let v = go_local_ident(item_var);
                let mut pred_pre = Vec::new();
                let p = self.emit_expr(predicate, &mut pred_pre);
                let pre = if pred_pre.is_empty() {
                    String::new()
                } else {
                    format!("{}; ", pred_pre.join("; "))
                };
                format!(
                    "func() []{elem_gty} {{ __out := make([]{elem_gty}, 0); for _, {v} := range ({l}) {{ _ = {v}; {pre}if {p} {{ __out = append(__out, {v}) }} }}; return __out }}()"
                )
            }
            CheckedExprKind::MapList {
                item_var,
                list,
                transform,
                out_ty,
                ..
            } => {
                let l = self.emit_expr(list, prelude);
                let out_gty = self.go_type(out_ty);
                let v = go_local_ident(item_var);
                let mut tr_pre = Vec::new();
                let tr = self.emit_expr(transform, &mut tr_pre);
                let pre = if tr_pre.is_empty() {
                    String::new()
                } else {
                    format!("{}; ", tr_pre.join("; "))
                };
                format!(
                    "func() []{out_gty} {{ __src := ({l}); __out := make([]{out_gty}, 0, len(__src)); for _, {v} := range __src {{ _ = {v}; {pre}__out = append(__out, {tr}) }}; return __out }}()"
                )
            }
            CheckedExprKind::SumOf { list, is_float, .. } => {
                let l = self.emit_expr(list, prelude);
                let gty = if *is_float { "float64" } else { "int64" };
                format!(
                    "func() {gty} {{ var __sum {gty}; for _, __x := range ({l}) {{ __sum += __x }}; return __sum }}()"
                )
            }
            CheckedExprKind::JoinText { list, sep } => {
                self.imports.insert("strings".to_string(), None);
                let l = self.emit_expr(list, prelude);
                let s = self.emit_expr(sep, prelude);
                format!("strings.Join({}, {})", l, s)
            }
            CheckedExprKind::IfExpr {
                condition,
                then_expr,
                else_expr,
            } => {
                let c = self.emit_expr(condition, prelude);
                let t = self.emit_expr(then_expr, prelude);
                let e = self.emit_expr(else_expr, prelude);
                let gty = self.go_type(&expr.ty);
                format!(
                    "func() {} {{ if {} {{ return {} }}; return {} }}()",
                    gty, c, t, e
                )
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
                let b = go_local_ident(binding);
                let gty = self.go_type(&expr.ty);
                let mut g_pre = Vec::new();
                let g_str = guard.as_ref().map(|g| self.emit_expr(g, &mut g_pre));
                let mut t_pre = Vec::new();
                let t = self.emit_expr(then_expr, &mut t_pre);
                let mut e_pre = Vec::new();
                let e = self.emit_expr(else_expr, &mut e_pre);
                let check_cond = if *is_result { "__s.IsOk()" } else { "__s.IsSome()" };
                let t_pre_s = if t_pre.is_empty() {
                    String::new()
                } else {
                    format!("{}; ", t_pre.join("; "))
                };
                let e_pre_s = if e_pre.is_empty() {
                    String::new()
                } else {
                    format!("{}; ", e_pre.join("; "))
                };
                let inner_then = if let Some(g) = g_str {
                    let g_pre_s = if g_pre.is_empty() {
                        String::new()
                    } else {
                        format!("{}; ", g_pre.join("; "))
                    };
                    format!("{g_pre_s}if {g} {{ {t_pre_s}return {t} }}")
                } else {
                    format!("{t_pre_s}return {t}")
                };
                format!(
                    "func() {gty} {{ __s := {s}; if {check_cond} {{ {b} := __s.Value(); _ = {b}; {inner_then} }}; {e_pre_s}return {e} }}()"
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
                let res_ty = self.go_type(&expr.ty);
                let ret_sig = if expr.ty == Type::Nothing {
                    "struct{}".to_string()
                } else {
                    res_ty.clone()
                };
                let mut code = format!("func() {} {{\n", ret_sig);
                for binding in bindings {
                    if binding.handlers.is_empty() {
                        continue;
                    }
                    let cap_mod_id = binding.module_id.unwrap_or(self.module.id);
                    let base_ty = self.go_capability_type(cap_mod_id, &binding.capability);
                    let cap_var = format!("__cap_{}", binding.capability.to_ascii_lowercase());
                    code.push_str(&format!(
                        "\t{} := {}__EffectHandler[{}]{{\n",
                        cap_var, base_ty, ret_sig
                    ));
                    let cap_def = binding.module_id.and_then(|mid| {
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
                            .map(|(n, t)| format!("{} {}", go_local_ident(n), self.go_type(t)))
                            .collect();
                        if op_ret == Type::Nothing {
                            ps.push(format!("__resume func() {}", ret_sig));
                        } else {
                            ps.push(format!(
                                "__resume func({}) {}",
                                self.go_type(&op_ret),
                                ret_sig
                            ));
                        }
                        let saved_body = std::mem::take(&mut self.body);
                        self.emit_stmts(&h.body, 2);
                        let hbody_str = std::mem::replace(&mut self.body, saved_body);
                        code.push_str(&format!(
                            "\t\t{}: func({}) {} {{\n\t\t\t_ = __resume\n{}\t\t}},\n",
                            to_pascal_case(&h.name),
                            ps.join(", "),
                            ret_sig,
                            hbody_str
                        ));
                    }
                    code.push_str("\t}\n");
                    code.push_str(&format!("\t_ = {}\n", cap_var));
                }
                let id_k = if expr.ty == Type::Nothing {
                    "func() struct{} { return struct{}{} }".to_string()
                } else {
                    format!("func(__v {}) {} {{ return __v }}", ret_sig, ret_sig)
                };
                let body_cps = self.emit_cps_stmts_go(
                    body,
                    &handled_caps,
                    &id_k,
                    &ret_sig,
                    expr.ty == Type::Nothing,
                    true,
                );
                code.push_str(&format!("\t{}\n}}()", body_cps));
                code
            }
        }
    }

    fn emit_cps_stmts_go(
        &mut self,
        stmts: &[CheckedStmt],
        handled_caps: &std::collections::BTreeSet<String>,
        k_expr: &str,
        r_ty: &str,
        ret_is_void: bool,
        allow_tail_expr: bool,
    ) -> String {
        if stmts.is_empty() {
            return if ret_is_void {
                format!("return ({})()", k_expr)
            } else {
                format!("var __zero {}; return __zero", r_ty)
            };
        }
        let first = &stmts[0];
        let rest = &stmts[1..];
        match &first.kind {
            CheckedStmtKind::Return(Some(e)) => self.emit_cps_expr_go(e, handled_caps, r_ty, &|_, v| {
                format!("return ({})({})", k_expr, v)
            }),
            CheckedStmtKind::Return(None) => format!("return ({})()", k_expr),
            CheckedStmtKind::Let { name, value, .. } => {
                let is_discard = name == "_";
                let ident = go_local_ident(name);
                self.emit_cps_expr_go(value, handled_caps, r_ty, &|this, v| {
                    let tail = this.emit_cps_stmts_go(
                        rest,
                        handled_caps,
                        k_expr,
                        r_ty,
                        ret_is_void,
                        allow_tail_expr,
                    );
                    if is_discard {
                        format!("_ = {}; {}", v, tail)
                    } else {
                        format!("{} := {}; _ = {}; {}", ident, v, ident, tail)
                    }
                })
            }
            CheckedStmtKind::Set { name, value } => {
                let ident = go_local_ident(name);
                self.emit_cps_expr_go(value, handled_caps, r_ty, &|this, v| {
                    let tail = this.emit_cps_stmts_go(
                        rest,
                        handled_caps,
                        k_expr,
                        r_ty,
                        ret_is_void,
                        allow_tail_expr,
                    );
                    format!("{} = {}; {}", ident, v, tail)
                })
            }
            CheckedStmtKind::If {
                condition,
                then_stmts,
                else_stmts,
            } => self.emit_cps_expr_go(condition, handled_caps, r_ty, &|this, c| {
                if rest.is_empty() {
                    let t = this.emit_cps_stmts_go(
                        then_stmts,
                        handled_caps,
                        k_expr,
                        r_ty,
                        ret_is_void,
                        allow_tail_expr,
                    );
                    if let Some(es) = else_stmts {
                        let e = this.emit_cps_stmts_go(
                            es,
                            handled_caps,
                            k_expr,
                            r_ty,
                            ret_is_void,
                            allow_tail_expr,
                        );
                        format!("if {} {{ {} }} else {{ {} }}", c, t, e)
                    } else {
                        format!("if {} {{ {} }}; var __zero {}; return __zero", c, t, r_ty)
                    }
                } else {
                    let join = this.fresh_tmp("join");
                    let tail = this.emit_cps_stmts_go(
                        rest,
                        handled_caps,
                        k_expr,
                        r_ty,
                        ret_is_void,
                        allow_tail_expr,
                    );
                    let t_cont = if crate::codegen::stmts_always_return(then_stmts) {
                        this.emit_cps_stmts_go(then_stmts, handled_caps, k_expr, r_ty, ret_is_void, false)
                    } else {
                        this.emit_cps_branch_with_join_go(then_stmts, handled_caps, k_expr, r_ty, &join)
                    };
                    let e_cont = if let Some(es) = else_stmts {
                        if crate::codegen::stmts_always_return(es) {
                            this.emit_cps_stmts_go(es, handled_caps, k_expr, r_ty, ret_is_void, false)
                        } else {
                            this.emit_cps_branch_with_join_go(es, handled_caps, k_expr, r_ty, &join)
                        }
                    } else {
                        format!("return {}()", join)
                    };
                    format!(
                        "{} := func() {} {{ {} }}; if {} {{ {} }} else {{ {} }}",
                        join, r_ty, tail, c, t_cont, e_cont
                    )
                }
            }),
            CheckedStmtKind::Expr(e) if rest.is_empty() && allow_tail_expr && !ret_is_void => {
                self.emit_cps_expr_go(e, handled_caps, r_ty, &|_, v| {
                    format!("return ({})({})", k_expr, v)
                })
            }
            CheckedStmtKind::Expr(e)
            | CheckedStmtKind::Discard(e)
            | CheckedStmtKind::Consume(e) => {
                self.emit_cps_expr_go(e, handled_caps, r_ty, &|this, v| {
                    let tail = this.emit_cps_stmts_go(
                        rest,
                        handled_caps,
                        k_expr,
                        r_ty,
                        ret_is_void,
                        allow_tail_expr,
                    );
                    format!("_ = {}; {}", v, tail)
                })
            }
            _ => {
                let saved_body = std::mem::take(&mut self.body);
                self.emit_stmt(first, 0);
                let stmt_str = std::mem::replace(&mut self.body, saved_body);
                let tail = self.emit_cps_stmts_go(
                    rest,
                    handled_caps,
                    k_expr,
                    r_ty,
                    ret_is_void,
                    allow_tail_expr,
                );
                format!("{} {}", stmt_str.trim(), tail)
            }
        }
    }

    fn emit_cps_branch_with_join_go(
        &mut self,
        stmts: &[CheckedStmt],
        handled_caps: &std::collections::BTreeSet<String>,
        k_expr: &str,
        r_ty: &str,
        join_fn: &str,
    ) -> String {
        if stmts.is_empty() {
            return format!("return {}()", join_fn);
        }
        let first = &stmts[0];
        let rest = &stmts[1..];
        match &first.kind {
            CheckedStmtKind::Return(Some(e)) => self.emit_cps_expr_go(e, handled_caps, r_ty, &|_, v| {
                format!("return ({})({})", k_expr, v)
            }),
            CheckedStmtKind::Return(None) => format!("return ({})()", k_expr),
            CheckedStmtKind::Let { name, value, .. } => {
                let is_discard = name == "_";
                let ident = go_local_ident(name);
                self.emit_cps_expr_go(value, handled_caps, r_ty, &|this, v| {
                    let tail = this.emit_cps_branch_with_join_go(rest, handled_caps, k_expr, r_ty, join_fn);
                    if is_discard {
                        format!("_ = {}; {}", v, tail)
                    } else {
                        format!("{} := {}; _ = {}; {}", ident, v, ident, tail)
                    }
                })
            }
            CheckedStmtKind::Set { name, value } => {
                let ident = go_local_ident(name);
                self.emit_cps_expr_go(value, handled_caps, r_ty, &|this, v| {
                    let tail = this.emit_cps_branch_with_join_go(rest, handled_caps, k_expr, r_ty, join_fn);
                    format!("{} = {}; {}", ident, v, tail)
                })
            }
            CheckedStmtKind::Expr(e)
            | CheckedStmtKind::Discard(e)
            | CheckedStmtKind::Consume(e) => {
                self.emit_cps_expr_go(e, handled_caps, r_ty, &|this, v| {
                    let tail = this.emit_cps_branch_with_join_go(rest, handled_caps, k_expr, r_ty, join_fn);
                    format!("_ = {}; {}", v, tail)
                })
            }
            _ => {
                let saved_body = std::mem::take(&mut self.body);
                self.emit_stmt(first, 0);
                let stmt_str = std::mem::replace(&mut self.body, saved_body);
                let tail = self.emit_cps_branch_with_join_go(rest, handled_caps, k_expr, r_ty, join_fn);
                format!("{} {}", stmt_str.trim(), tail)
            }
        }
    }

    fn emit_cps_expr_go(
        &mut self,
        expr: &CheckedExpr,
        handled_caps: &std::collections::BTreeSet<String>,
        r_ty: &str,
        cont: &dyn Fn(&mut Self, String) -> String,
    ) -> String {
        if !crate::codegen::expr_needs_cps(self.program, expr, handled_caps) {
            let mut pre = Vec::new();
            let v = self.emit_expr(expr, &mut pre);
            let pre_s = if pre.is_empty() {
                String::new()
            } else {
                format!("{}; ", pre.join("; "))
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
                let mname = to_pascal_case(method);
                let res_var = self.fresh_tmp("eff");
                let res_ty = self.go_type(&expr.ty);
                let is_void = expr.ty == Type::Nothing;
                self.emit_cps_args_go(args, handled_caps, r_ty, Vec::new(), &|this, mut vals| {
                    let cont_body = cont(this, res_var.clone());
                    let k_cb = if is_void {
                        format!("func() {} {{ {} }}", r_ty, cont_body)
                    } else {
                        format!(
                            "func({} {}) {} {{ _ = {}; {} }}",
                            res_var, res_ty, r_ty, res_var, cont_body
                        )
                    };
                    vals.push(k_cb);
                    format!("return __cap_{}.{}({})", cap_lower, mname, vals.join(", "))
                })
            }
            CheckedExprKind::Call {
                callee: CallTarget::ModuleFunc { module_id, name },
                args,
            } => {
                let fname = self.qualified_func_name(*module_id, name);
                let runtime_caps: Vec<String> = self.program.modules[*module_id]
                    .functions
                    .iter()
                    .find(|f| f.name == *name)
                    .map(|f| f.runtime_caps.iter().map(|(c, _)| c.clone()).collect())
                    .unwrap_or_default();
                let res_var = self.fresh_tmp("eff");
                let res_ty = self.go_type(&expr.ty);
                let is_void = expr.ty == Type::Nothing;
                self.emit_cps_args_go(args, handled_caps, r_ty, Vec::new(), &|this, mut vals| {
                    for c in &runtime_caps {
                        vals.push(format!("__cap_{}", c.to_ascii_lowercase()));
                    }
                    let cont_body = cont(this, res_var.clone());
                    let k_cb = if is_void {
                        format!("func() {} {{ {} }}", r_ty, cont_body)
                    } else {
                        format!(
                            "func({} {}) {} {{ _ = {}; {} }}",
                            res_var, res_ty, r_ty, res_var, cont_body
                        )
                    };
                    vals.push(k_cb);
                    format!("return {}__cps[{}]({})", fname, r_ty, vals.join(", "))
                })
            }
            CheckedExprKind::Binary { op, left, right } => {
                let op = *op;
                self.emit_cps_expr_go(left, handled_caps, r_ty, &|this, lhs| match op {
                    BinaryOp::And => {
                        let r_code = this.emit_cps_expr_go(right, handled_caps, r_ty, cont);
                        let f_code = cont(this, "false".to_string());
                        format!("if {} {{ {} }} else {{ {} }}", lhs, r_code, f_code)
                    }
                    BinaryOp::Or => {
                        let t_code = cont(this, "true".to_string());
                        let r_code = this.emit_cps_expr_go(right, handled_caps, r_ty, cont);
                        format!("if {} {{ {} }} else {{ {} }}", lhs, t_code, r_code)
                    }
                    _ => this.emit_cps_expr_go(right, handled_caps, r_ty, &|this2, rhs| {
                        let combined = match op {
                            BinaryOp::Add | BinaryOp::JoinText => format!("({} + {})", lhs, rhs),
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
                self.emit_cps_expr_go(inner, handled_caps, r_ty, &|this, v| {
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
            } => self.emit_cps_expr_go(condition, handled_caps, r_ty, &|this, cond| {
                let t = this.emit_cps_expr_go(then_expr, handled_caps, r_ty, cont);
                let e = this.emit_cps_expr_go(else_expr, handled_caps, r_ty, cont);
                format!("if {} {{ {} }} else {{ {} }}", cond, t, e)
            }),
            _ => {
                let mut pre = Vec::new();
                let v = self.emit_expr(expr, &mut pre);
                cont(self, v)
            }
        }
    }

    fn emit_cps_args_go(
        &mut self,
        args: &[CheckedExpr],
        handled_caps: &std::collections::BTreeSet<String>,
        r_ty: &str,
        acc: Vec<String>,
        cont: &dyn Fn(&mut Self, Vec<String>) -> String,
    ) -> String {
        if args.is_empty() {
            return cont(self, acc);
        }
        let first = &args[0];
        let rest = &args[1..];
        self.emit_cps_expr_go(first, handled_caps, r_ty, &|this, v| {
            let mut next = acc.clone();
            next.push(v);
            this.emit_cps_args_go(rest, handled_caps, r_ty, next, cont)
        })
    }

    fn qualified_func_name(&mut self, module_id: usize, name: &str) -> String {
        let public = self.program.modules[module_id]
            .functions
            .iter()
            .find(|f| f.name == name)
            .map(|f| f.public)
            .unwrap_or(false);
        let gname = go_func_ident(name, public);
        if self.is_same_go_package(module_id) {
            gname
        } else {
            let alias = self.use_local_module(module_id);
            format!("{}.{}", alias, gname)
        }
    }
}

fn go_package_short_name(pkg_path: &str) -> &str {
    let mut parts = pkg_path.rsplit('/');
    let last = parts.next().unwrap_or(pkg_path);
    if last.starts_with('v')
        && last.len() > 1
        && last[1..].bytes().all(|b| b.is_ascii_digit())
    {
        parts.next().unwrap_or(last)
    } else {
        last
    }
}

fn format_go_type_params(params: &[String]) -> String {
    if params.is_empty() {
        String::new()
    } else {
        let ps: Vec<String> = params.iter().map(|p| format!("{} any", p)).collect();
        format!("[{}]", ps.join(", "))
    }
}

fn format_go_type_param_names(params: &[String]) -> String {
    if params.is_empty() {
        String::new()
    } else {
        format!("[{}]", params.join(", "))
    }
}

fn go_type_ident(name: &str, public: bool) -> String {
    let pascal = to_pascal_case(name);
    if public {
        pascal
    } else {
        let mut chars = pascal.chars();
        match chars.next() {
            Some(c) => format!("c_{}{}", c.to_ascii_lowercase(), chars.as_str()),
            None => "c_type".to_string(),
        }
    }
}

fn go_variant_struct_name(choice_name: &str, variant_name: &str, public: bool) -> String {
    let base = format!("{}_{}", to_pascal_case(choice_name), to_pascal_case(variant_name));
    if public {
        base
    } else {
        format!("c_{}", base)
    }
}

fn go_func_ident(name: &str, public: bool) -> String {
    if public {
        to_pascal_case(name)
    } else {
        let pascal = to_pascal_case(name);
        format!("fn_{}", pascal)
    }
}

fn go_local_ident(name: &str) -> String {
    if name == crate::ast::QUERY_ROW {
        return "__query_row".into();
    }
    let camel = to_camel_case(name);
    let reserved: BTreeSet<&str> = [
        "break", "case", "chan", "const", "continue", "default", "defer", "else", "fallthrough",
        "for", "func", "go", "goto", "if", "import", "interface", "map", "package", "range",
        "return", "select", "struct", "switch", "type", "var", "string", "int", "int64",
        "float64", "bool", "error", "len", "cap", "make", "new", "append", "copy", "delete",
        "close", "any", "true", "false", "nil",
    ]
    .into_iter()
    .collect();
    if reserved.contains(camel.as_str()) {
        format!("v_{}", camel)
    } else {
        camel
    }
}
