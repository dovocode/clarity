//! Zero-dependency Language Server Protocol (LSP) implementation for Clarity.
//!
//! Run with `clarity lsp` (communicates over stdio using JSON-RPC 2.0).
//! Provides:
//! - Live multi-file diagnostics (`textDocument/publishDiagnostics`)
//! - Rich hover docs (`textDocument/hover`)
//! - Same-file and cross-module Go to Definition (`textDocument/definition`)
//! - Hierarchical document outline (`textDocument/documentSymbol`)
//! - Context-aware completions (`textDocument/completion`)
//! - Transfer-error quick fixes (`textDocument/codeAction`)
//! - Semantic tokens (`textDocument/semanticTokens/full`)

pub mod json;

use std::collections::{HashMap, HashSet};
use std::fs;
use std::io::{self, BufRead, BufReader, BufWriter, Write};
use std::path::{Path, PathBuf};

use crate::ast::{
    Block, FunctionDecl, Module, Stmt, StmtKind, Target, TypeExpr, TypeExprKind,
};
use crate::checker;
use crate::diagnostics::{Diagnostic, FileId, SourceFile, SourceMap, Span};
use crate::lexer::{self, TokenKind};
use crate::parser;
use crate::project::{self, LoadedModule, LoadedProject, sanitize_snake};
use crate::types::CheckedProgram;

use self::json::{JsonValue, read_lsp_message, write_lsp_message};

const SEMANTIC_TOKEN_TYPES: &[&str] = &[
    "keyword",
    "type",
    "function",
    "variable",
    "string",
    "number",
    "operator",
    "property",
];

/// Runs the Clarity Language Server on stdin/stdout.
pub fn run_stdio() -> Result<(), String> {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = BufReader::new(stdin.lock());
    let mut writer = BufWriter::new(stdout.lock());
    let code = run_on_streams(&mut reader, &mut writer)
        .map_err(|e| format!("Clarity LSP I/O error: {}", e))?;
    if code == 0 {
        Ok(())
    } else {
        Err("Clarity LSP exited before shutdown".to_string())
    }
}

/// Runs the LSP message loop on arbitrary buffered streams (used by both stdio
/// and end-to-end integration tests).
pub fn run_on_streams<R: BufRead, W: Write>(reader: &mut R, writer: &mut W) -> io::Result<i32> {
    let mut server = LspServer::new();
    while let Some(msg) = read_lsp_message(reader)? {
        let method = msg.get("method").and_then(JsonValue::as_str);
        let id = msg.get("id").cloned();
        let params = msg.get("params");

        match method {
            Some("initialize") => {
                let result = server.handle_initialize();
                if let Some(req_id) = id {
                    send_response(writer, req_id, result)?;
                }
            }
            Some("initialized") => {}
            Some("shutdown") => {
                server.shutdown_requested = true;
                if let Some(req_id) = id {
                    send_response(writer, req_id, JsonValue::Null)?;
                }
            }
            Some("exit") => {
                return Ok(if server.shutdown_requested { 0 } else { 1 });
            }
            Some("textDocument/didOpen") => {
                if let Some(p) = params {
                    server.handle_did_open(p, writer)?;
                }
            }
            Some("textDocument/didChange") => {
                if let Some(p) = params {
                    server.handle_did_change(p, writer)?;
                }
            }
            Some("textDocument/didSave") => {
                if let Some(p) = params {
                    server.handle_did_save(p, writer)?;
                }
            }
            Some("textDocument/didClose") => {
                if let Some(p) = params {
                    server.handle_did_close(p, writer)?;
                }
            }
            Some("textDocument/hover") => {
                let result = params
                    .and_then(|p| server.handle_hover(p))
                    .unwrap_or(JsonValue::Null);
                if let Some(req_id) = id {
                    send_response(writer, req_id, result)?;
                }
            }
            Some("textDocument/definition") => {
                let result = params
                    .and_then(|p| server.handle_definition(p))
                    .unwrap_or(JsonValue::Null);
                if let Some(req_id) = id {
                    send_response(writer, req_id, result)?;
                }
            }
            Some("textDocument/documentSymbol") => {
                let result = params
                    .map(|p| server.handle_document_symbols(p))
                    .unwrap_or_else(|| JsonValue::Array(Vec::new()));
                if let Some(req_id) = id {
                    send_response(writer, req_id, result)?;
                }
            }
            Some("textDocument/completion") => {
                let result = params
                    .map(|p| server.handle_completion(p))
                    .unwrap_or_else(|| JsonValue::Array(Vec::new()));
                if let Some(req_id) = id {
                    send_response(writer, req_id, result)?;
                }
            }
            Some("textDocument/codeAction") => {
                let result = params
                    .map(|p| server.handle_code_action(p))
                    .unwrap_or_else(|| JsonValue::Array(Vec::new()));
                if let Some(req_id) = id {
                    send_response(writer, req_id, result)?;
                }
            }
            Some("textDocument/semanticTokens/full") => {
                let result = params
                    .map(|p| server.handle_semantic_tokens(p))
                    .unwrap_or_else(|| JsonValue::obj(vec![("data", JsonValue::Array(Vec::new()))]));
                if let Some(req_id) = id {
                    send_response(writer, req_id, result)?;
                }
            }
            Some(_) => {
                // Unknown request -> return MethodNotFound if it expects a response
                if let Some(req_id) = id {
                    let err = JsonValue::obj(vec![
                        ("jsonrpc", JsonValue::str("2.0")),
                        ("id", req_id),
                        (
                            "error",
                            JsonValue::obj(vec![
                                ("code", JsonValue::Int(-32601)),
                                ("message", JsonValue::str("Method not found")),
                            ]),
                        ),
                    ]);
                    write_lsp_message(writer, &err)?;
                }
            }
            None => {}
        }
    }
    Ok(0)
}

fn send_response<W: Write>(writer: &mut W, id: JsonValue, result: JsonValue) -> io::Result<()> {
    let resp = JsonValue::obj(vec![
        ("jsonrpc", JsonValue::str("2.0")),
        ("id", id),
        ("result", result),
    ]);
    write_lsp_message(writer, &resp)
}

fn send_notification<W: Write>(
    writer: &mut W,
    method: &str,
    params: JsonValue,
) -> io::Result<()> {
    let notif = JsonValue::obj(vec![
        ("jsonrpc", JsonValue::str("2.0")),
        ("method", JsonValue::str(method)),
        ("params", params),
    ]);
    write_lsp_message(writer, &notif)
}

struct LspServer {
    open_docs: HashMap<PathBuf, String>,
    published_uris: HashSet<String>,
    shutdown_requested: bool,
}

struct Analysis {
    sources: SourceMap,
    loaded: Option<LoadedProject>,
    checked: Option<CheckedProgram>,
    current_module: Option<(FileId, PathBuf, Module)>,
    diagnostics: Vec<Diagnostic>,
}

#[derive(Debug, Clone)]
struct IndexedSymbol {
    /// Display name (e.g. `LineItem`, `calculateSubtotal`).
    display_name: String,
    /// Canonical normalized lowercase key.
    norm_key: String,
    kind: SymbolKind,
    detail: String,
    hover_doc: String,
    uri: String,
    range: (u32, u32, u32, u32),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SymbolKind {
    Function,
    Record,
    Choice,
    Variant,
    Class,
    TypeAlias,
    Method,
}

impl SymbolKind {
    fn lsp_completion_kind(self) -> i64 {
        match self {
            SymbolKind::Function => 3,  // Function
            SymbolKind::Method => 2,    // Method
            SymbolKind::Record => 22,   // Struct
            SymbolKind::Choice => 13,   // Enum
            SymbolKind::Variant => 20,  // EnumMember
            SymbolKind::Class => 7,     // Class
            SymbolKind::TypeAlias => 8, // Interface
        }
    }
}

impl LspServer {
    fn new() -> Self {
        Self {
            open_docs: HashMap::new(),
            published_uris: HashSet::new(),
            shutdown_requested: false,
        }
    }

    fn handle_initialize(&self) -> JsonValue {
        let token_types: Vec<JsonValue> = SEMANTIC_TOKEN_TYPES
            .iter()
            .map(|t| JsonValue::str(*t))
            .collect();
        JsonValue::obj(vec![
            (
                "capabilities",
                JsonValue::obj(vec![
                    (
                        "textDocumentSync",
                        JsonValue::obj(vec![
                            ("openClose", JsonValue::Bool(true)),
                            ("change", JsonValue::Int(1)), // Full document sync
                            ("save", JsonValue::obj(vec![("includeText", JsonValue::Bool(true))])),
                        ]),
                    ),
                    ("hoverProvider", JsonValue::Bool(true)),
                    ("definitionProvider", JsonValue::Bool(true)),
                    ("documentSymbolProvider", JsonValue::Bool(true)),
                    ("codeActionProvider", JsonValue::Bool(true)),
                    (
                        "completionProvider",
                        JsonValue::obj(vec![(
                            "triggerCharacters",
                            JsonValue::Array(vec![
                                JsonValue::str("."),
                                JsonValue::str(":"),
                                JsonValue::str(" "),
                            ]),
                        )]),
                    ),
                    (
                        "semanticTokensProvider",
                        JsonValue::obj(vec![
                            (
                                "legend",
                                JsonValue::obj(vec![
                                    ("tokenTypes", JsonValue::Array(token_types)),
                                    ("tokenModifiers", JsonValue::Array(Vec::new())),
                                ]),
                            ),
                            ("full", JsonValue::Bool(true)),
                        ]),
                    ),
                ]),
            ),
            (
                "serverInfo",
                JsonValue::obj(vec![
                    ("name", JsonValue::str("clarity-lsp")),
                    ("version", JsonValue::str(env!("CARGO_PKG_VERSION"))),
                ]),
            ),
        ])
    }

    fn handle_did_open<W: Write>(&mut self, params: &JsonValue, writer: &mut W) -> io::Result<()> {
        let Some(td) = params.get("textDocument") else {
            return Ok(());
        };
        let Some(uri) = td.get("uri").and_then(JsonValue::as_str) else {
            return Ok(());
        };
        let Some(text) = td.get("text").and_then(JsonValue::as_str) else {
            return Ok(());
        };
        if let Some(path) = uri_to_canonical_path(uri) {
            self.open_docs.insert(path.clone(), text.to_string());
            self.publish_diagnostics_for(uri, &path, writer)?;
        }
        Ok(())
    }

    fn handle_did_change<W: Write>(
        &mut self,
        params: &JsonValue,
        writer: &mut W,
    ) -> io::Result<()> {
        let Some(uri) = params
            .get("textDocument")
            .and_then(|td| td.get("uri"))
            .and_then(JsonValue::as_str)
        else {
            return Ok(());
        };
        let Some(changes) = params.get("contentChanges").and_then(JsonValue::as_array) else {
            return Ok(());
        };
        let Some(text) = changes
            .last()
            .and_then(|c| c.get("text"))
            .and_then(JsonValue::as_str)
        else {
            return Ok(());
        };
        if let Some(path) = uri_to_canonical_path(uri) {
            self.open_docs.insert(path.clone(), text.to_string());
            self.publish_diagnostics_for(uri, &path, writer)?;
        }
        Ok(())
    }

    fn handle_did_save<W: Write>(&mut self, params: &JsonValue, writer: &mut W) -> io::Result<()> {
        let Some(uri) = params
            .get("textDocument")
            .and_then(|td| td.get("uri"))
            .and_then(JsonValue::as_str)
        else {
            return Ok(());
        };
        if let Some(path) = uri_to_canonical_path(uri) {
            if let Some(text) = params.get("text").and_then(JsonValue::as_str) {
                self.open_docs.insert(path.clone(), text.to_string());
            }
            self.publish_diagnostics_for(uri, &path, writer)?;
        }
        Ok(())
    }

    fn handle_did_close<W: Write>(
        &mut self,
        params: &JsonValue,
        writer: &mut W,
    ) -> io::Result<()> {
        let Some(uri) = params
            .get("textDocument")
            .and_then(|td| td.get("uri"))
            .and_then(JsonValue::as_str)
        else {
            return Ok(());
        };
        if let Some(path) = uri_to_canonical_path(uri) {
            self.open_docs.remove(&path);
        }
        self.published_uris.remove(uri);
        send_notification(
            writer,
            "textDocument/publishDiagnostics",
            JsonValue::obj(vec![
                ("uri", JsonValue::str(uri)),
                ("diagnostics", JsonValue::Array(Vec::new())),
            ]),
        )
    }

    fn analyze_document(&self, path: &Path) -> Analysis {
        let source_text = self
            .open_docs
            .get(path)
            .cloned()
            .or_else(|| fs::read_to_string(path).ok())
            .unwrap_or_default();

        // Try loading enclosing `clarity.toml` project first so cross-module imports work live.
        if let Some(project_root) = find_clarity_project_root(path) {
            match project::load_project_with_overlays(&project_root, &self.open_docs) {
                Ok(loaded) => {
                    let contains_current = loaded.modules.iter().any(|m| m.path == path);
                    if contains_current {
                        let (checked, diagnostics) =
                            match checker::check_project(&loaded, &Target::all()) {
                                Ok(prog) => (Some(prog), Vec::new()),
                                Err(diags) => (None, diags),
                            };
                        let current_module = loaded
                            .modules
                            .iter()
                            .find(|m| m.path == path)
                            .map(|m| (m.file, m.path.clone(), m.module.clone()));
                        let sources = loaded.sources.clone();
                        return Analysis {
                            sources,
                            loaded: Some(loaded),
                            checked,
                            current_module,
                            diagnostics,
                        };
                    }
                }
                Err((sources, diagnostics)) => {
                    // Still parse current file on its own if possible for outline/hover.
                    let current_module = parse_single_module(path, &source_text).ok();
                    return Analysis {
                        sources,
                        loaded: None,
                        checked: None,
                        current_module,
                        diagnostics,
                    };
                }
            }
        }

        // Standalone file mode (no `clarity.toml` or module not reachable from project entry)
        let mod_name = path
            .file_stem()
            .and_then(|s| s.to_str())
            .map(sanitize_snake)
            .unwrap_or_else(|| "main".to_string());
        match project::load_single_source(&mod_name, &source_text) {
            Ok(mut loaded) => {
                // Override path in loaded module and source map so URIs match the real file.
                let mut sources = SourceMap::new();
                let fid = sources.add_file(path.to_path_buf(), source_text.clone());
                if let Some(m) = loaded.modules.first_mut() {
                    m.path = path.to_path_buf();
                    m.file = fid;
                }
                loaded.sources = sources.clone();
                let (checked, diagnostics) = match checker::check_project(&loaded, &Target::all()) {
                    Ok(prog) => (Some(prog), Vec::new()),
                    Err(diags) => (None, diags),
                };
                let current_module = loaded
                    .modules
                    .first()
                    .map(|m| (m.file, m.path.clone(), m.module.clone()));
                Analysis {
                    sources,
                    loaded: Some(loaded),
                    checked,
                    current_module,
                    diagnostics,
                }
            }
            Err((_, diagnostics)) => {
                let mut sources = SourceMap::new();
                sources.add_file(path.to_path_buf(), source_text);
                Analysis {
                    sources,
                    loaded: None,
                    checked: None,
                    current_module: None,
                    diagnostics,
                }
            }
        }
    }

    fn publish_diagnostics_for<W: Write>(
        &mut self,
        active_uri: &str,
        active_path: &Path,
        writer: &mut W,
    ) -> io::Result<()> {
        let analysis = self.analyze_document(active_path);
        let mut by_uri: HashMap<String, Vec<JsonValue>> = HashMap::new();
        by_uri.insert(active_uri.to_string(), Vec::new());

        for diag in &analysis.diagnostics {
            let (uri, range_json) = if let Some(span) = diag.span
                && let Some(file) = analysis.sources.get(span.file)
            {
                let target_uri = if file.path == active_path {
                    active_uri.to_string()
                } else {
                    path_to_uri(&file.path)
                };
                (target_uri, span_to_lsp_range(file, span))
            } else {
                (active_uri.to_string(), zero_lsp_range())
            };

            let mut msg = diag.message.clone();
            if let Some(hint) = &diag.hint {
                msg.push_str(&format!("\nHint: {}", hint));
            }
            let lsp_diag = JsonValue::obj(vec![
                ("range", range_json),
                ("severity", JsonValue::Int(1)), // Error
                ("code", JsonValue::str(diag.code)),
                ("source", JsonValue::str("clarity")),
                ("message", JsonValue::str(msg)),
            ]);
            by_uri.entry(uri).or_default().push(lsp_diag);
        }

        // Clear previously published diagnostics for URIs that now have 0 errors
        let stale: Vec<String> = self
            .published_uris
            .iter()
            .filter(|u| !by_uri.contains_key(*u))
            .cloned()
            .collect();
        for u in stale {
            self.published_uris.remove(&u);
            send_notification(
                writer,
                "textDocument/publishDiagnostics",
                JsonValue::obj(vec![
                    ("uri", JsonValue::str(&u)),
                    ("diagnostics", JsonValue::Array(Vec::new())),
                ]),
            )?;
        }

        for (uri, diags) in by_uri {
            if !diags.is_empty() {
                self.published_uris.insert(uri.clone());
            } else {
                self.published_uris.remove(&uri);
            }
            send_notification(
                writer,
                "textDocument/publishDiagnostics",
                JsonValue::obj(vec![
                    ("uri", JsonValue::str(&uri)),
                    ("diagnostics", JsonValue::Array(diags)),
                ]),
            )?;
        }
        Ok(())
    }

    fn handle_hover(&self, params: &JsonValue) -> Option<JsonValue> {
        let (uri, path, line, character) = extract_text_doc_position(params)?;
        let text = self.get_doc_text(&path)?;
        let sf = SourceFile::new(path.clone(), text);
        let offset = sf.byte_offset_at_lsp(line, character);

        let analysis = self.analyze_document(&path);
        let symbols = collect_project_symbols(&analysis, &uri, &path, &sf);

        // 1. Check multi-word / single-word project symbols under cursor
        if let Some(sym) = find_symbol_at_cursor(&sf, offset, &symbols) {
            return Some(make_hover(&sym.hover_doc));
        }

        // 2. Check enclosing function parameters & local bindings
        if let Some((_, _, ref module)) = analysis.current_module {
            if let Some(local_hover) =
                find_local_hover(module, analysis.checked.as_ref(), &sf, offset)
            {
                return Some(make_hover(&local_hover));
            }
        }

        // 3. Built-in Clarity types, keywords, and plain-English phrases
        let word = word_at_offset(&sf.source, offset);
        if let Some(doc) = builtin_hover_doc(&word) {
            return Some(make_hover(doc));
        }

        None
    }

    fn handle_definition(&self, params: &JsonValue) -> Option<JsonValue> {
        let (uri, path, line, character) = extract_text_doc_position(params)?;
        let text = self.get_doc_text(&path)?;
        let sf = SourceFile::new(path.clone(), text);
        let offset = sf.byte_offset_at_lsp(line, character);

        let analysis = self.analyze_document(&path);

        // 1. If cursor is on an import path string (`from "./pricing" use { ... }`), jump to that file
        if let Some((_, _, ref module)) = analysis.current_module {
            for imp in &module.imports {
                if offset >= imp.span.start && offset <= imp.span.end {
                    // Check if cursor is specifically on an imported symbol first
                    let symbols = collect_project_symbols(&analysis, &uri, &path, &sf);
                    for item in &imp.items {
                        if offset >= item.span.start && offset <= item.span.end {
                            let norm = normalize_symbol_key(&item.name);
                            if let Some(sym) = symbols.iter().find(|s| s.norm_key == norm) {
                                return Some(make_location(&sym.uri, sym.range));
                            }
                        }
                    }
                    // Otherwise jump to top of imported module file
                    let mut target = path
                        .parent()
                        .unwrap_or_else(|| Path::new("."))
                        .join(&imp.path);
                    if target.extension().is_none() {
                        target.set_extension("clarity");
                    }
                    if let Ok(canon) = fs::canonicalize(&target) {
                        return Some(make_location(&path_to_uri(&canon), (0, 0, 0, 0)));
                    }
                }
            }
            // Jump to local native `.ts`/`.go`/`.rs` files imported via `from "./helper.ts" ...`
            if let Some(ref loaded) = analysis.loaded
                && let Some(lm) = loaded.modules.iter().find(|m| m.path == path)
            {
                for ext in &module.externals {
                    if offset >= ext.span.start
                        && offset <= ext.span.end
                        && let Some(resolved) = lm.resolved_native_imports.get(&ext.package)
                    {
                        return Some(make_location(
                            &path_to_uri(&resolved.source_path),
                            (0, 0, 0, 0),
                        ));
                    }
                }
            }
        }

        // 2. Match symbol under cursor (supports multi-word spaced names!)
        let symbols = collect_project_symbols(&analysis, &uri, &path, &sf);
        if let Some(sym) = find_symbol_at_cursor(&sf, offset, &symbols) {
            return Some(make_location(&sym.uri, sym.range));
        }

        None
    }

    fn handle_document_symbols(&self, params: &JsonValue) -> JsonValue {
        let Some(uri) = params
            .get("textDocument")
            .and_then(|td| td.get("uri"))
            .and_then(JsonValue::as_str)
        else {
            return JsonValue::Array(Vec::new());
        };
        let Some(path) = uri_to_canonical_path(uri) else {
            return JsonValue::Array(Vec::new());
        };
        let Some(text) = self.get_doc_text(&path) else {
            return JsonValue::Array(Vec::new());
        };
        let sf = SourceFile::new(path.clone(), text);
        let analysis = self.analyze_document(&path);
        let Some((_, _, ref module)) = analysis.current_module else {
            return JsonValue::Array(Vec::new());
        };

        let mut out = Vec::new();

        for alias in &module.aliases {
            let r = span_to_lsp_range(&sf, alias.span);
            out.push(make_doc_symbol(
                &display_ident(&alias.name),
                &format!("type = {}", format_type_expr(&alias.target)),
                26, // TypeParameter
                r.clone(),
                r,
                Vec::new(),
            ));
        }

        for rec in &module.records {
            let r = span_to_lsp_range(&sf, rec.span);
            let children: Vec<JsonValue> = rec
                .fields
                .iter()
                .map(|f| {
                    let fr = span_to_lsp_range(&sf, f.span);
                    make_doc_symbol(
                        &display_ident(&f.name),
                        &format_type_expr(&f.ty),
                        8, // Field
                        fr.clone(),
                        fr,
                        Vec::new(),
                    )
                })
                .collect();
            out.push(make_doc_symbol(
                &display_ident(&rec.name),
                "record",
                23, // Struct
                r.clone(),
                r,
                children,
            ));
        }

        for ch in &module.choices {
            let r = span_to_lsp_range(&sf, ch.span);
            let children: Vec<JsonValue> = ch
                .variants
                .iter()
                .map(|v| {
                    let vr = span_to_lsp_range(&sf, v.span);
                    let detail = if v.fields.is_empty() {
                        String::new()
                    } else {
                        let fs: Vec<String> = v
                            .fields
                            .iter()
                            .map(|f| format!("{}: {}", display_ident(&f.name), format_type_expr(&f.ty)))
                            .collect();
                        format!("({})", fs.join(", "))
                    };
                    make_doc_symbol(
                        &display_ident(&v.name),
                        &detail,
                        22, // EnumMember
                        vr.clone(),
                        vr,
                        Vec::new(),
                    )
                })
                .collect();
            out.push(make_doc_symbol(
                &display_ident(&ch.name),
                "choice",
                10, // Enum
                r.clone(),
                r,
                children,
            ));
        }

        for cls in &module.classes {
            let r = span_to_lsp_range(&sf, cls.span);
            let mut children = Vec::new();
            for dep in &cls.injected_fields {
                let dr = span_to_lsp_range(&sf, dep.span);
                children.push(make_doc_symbol(
                    &display_ident(&dep.name),
                    &format!("needs {}", format_type_expr(&dep.ty)),
                    8, // Field
                    dr.clone(),
                    dr,
                    Vec::new(),
                ));
            }
            for m in &cls.methods {
                let mr = span_to_lsp_range(&sf, m.span);
                children.push(make_doc_symbol(
                    &display_ident(&m.name),
                    &format!("returning {}", format_type_expr(&m.return_type)),
                    6, // Method
                    mr.clone(),
                    mr,
                    Vec::new(),
                ));
            }
            out.push(make_doc_symbol(
                &display_ident(&cls.name),
                "class",
                5, // Class
                r.clone(),
                r,
                children,
            ));
        }

        for func in &module.functions {
            let r = span_to_lsp_range(&sf, func.span);
            out.push(make_doc_symbol(
                &display_ident(&func.name),
                &format_fn_detail(func),
                12, // Function
                r.clone(),
                r,
                Vec::new(),
            ));
        }

        JsonValue::Array(out)
    }

    fn handle_completion(&self, params: &JsonValue) -> JsonValue {
        let Some((uri, path, line, character)) = extract_text_doc_position(params) else {
            return JsonValue::Array(Vec::new());
        };
        let Some(text) = self.get_doc_text(&path) else {
            return JsonValue::Array(Vec::new());
        };
        let sf = SourceFile::new(path.clone(), text);
        let offset = sf.byte_offset_at_lsp(line, character);
        let analysis = self.analyze_document(&path);
        let symbols = collect_project_symbols(&analysis, &uri, &path, &sf);

        let mut items = Vec::new();
        let mut seen = HashSet::new();

        // Check if cursor follows `<Receiver>.` for member / variant dot-completion
        let prefix_before_cursor = &sf.source[..offset.min(sf.source.len())];
        let trimmed_before = prefix_before_cursor.trim_end_matches(|c: char| c.is_ascii_alphanumeric() || c == '_');
        if let Some(before_dot) = trimmed_before.strip_suffix('.') {
            let line_prefix = before_dot.rsplit('\n').next().unwrap_or(before_dot).trim();
            // Extract trailing candidate type or variable name before `.`
            if let Some(module) = analysis.current_module.as_ref().map(|(_, _, m)| m) {
                // Match ChoiceName.<variant>
                let all_modules: Vec<&Module> = if let Some(ref loaded) = analysis.loaded {
                    loaded.modules.iter().map(|m| &m.module).collect()
                } else {
                    vec![module]
                };
                for m in &all_modules {
                    for ch in &m.choices {
                        let cname = display_ident(&ch.name);
                        if line_prefix.ends_with(&cname) {
                            for v in &ch.variants {
                                let vname = display_ident(&v.name);
                                if seen.insert(vname.clone()) {
                                    let detail = if v.fields.is_empty() {
                                        format!("variant of {}", cname)
                                    } else {
                                        let fs: Vec<String> = v
                                            .fields
                                            .iter()
                                            .map(|f| format!("{}: {}", display_ident(&f.name), format_type_expr(&f.ty)))
                                            .collect();
                                        format!("({}) — variant of {}", fs.join(", "), cname)
                                    };
                                    items.push(make_completion(&vname, 20, &detail));
                                }
                            }
                        }
                    }
                    // Also suggest fields of matching record type if variable name matches param/field
                    for rec in &m.records {
                        for f in &rec.fields {
                            let fname = display_ident(&f.name);
                            if seen.insert(fname.clone()) {
                                items.push(make_completion(
                                    &fname,
                                    5,
                                    &format!("{}: {} ({})", fname, format_type_expr(&f.ty), display_ident(&rec.name)),
                                ));
                            }
                        }
                    }
                }
            }
            if !items.is_empty() {
                return JsonValue::Array(items);
            }
        }

        // 1. Project symbols (actions, records, choices, classes, type aliases)
        for sym in &symbols {
            if seen.insert(sym.display_name.clone()) {
                items.push(make_completion(
                    &sym.display_name,
                    sym.kind.lsp_completion_kind(),
                    &sym.detail,
                ));
            }
        }

        // 2. Local params & bindings in enclosing function
        if let Some((_, _, ref module)) = analysis.current_module {
            for (name, detail) in collect_enclosing_locals(module, offset) {
                if seen.insert(name.clone()) {
                    items.push(make_completion(&name, 6, &detail)); // Variable
                }
            }
        }

        // 3. Built-in types
        for (ty, doc) in [
            ("Integer", "64-bit signed integer (i64 / int64 / number)"),
            ("Float", "64-bit floating-point number (f64 / float64 / number)"),
            ("Text", "UTF-8 string"),
            ("Boolean", "true or false"),
            ("Nothing", "Void / unit type"),
            ("List of ", "Ordered collection: List of T"),
            ("Map of ", "Key-value map: Map of K to V"),
            ("Stream of ", "Lazy async stream: Stream of T"),
            ("optional ", "Optional value: optional T"),
        ] {
            if seen.insert(ty.to_string()) {
                items.push(make_completion(ty, 25, doc));
            }
        }

        // 4. Plain-English keywords, operators, and built-in phrases
        for (kw, doc) in [
            ("public", "Export declaration across modules"),
            ("record", "Define a product record type"),
            ("choice", "Define a sum / tagged union type"),
            ("class", "Define a class with methods & DI"),
            ("function", "Declare a function"),
            ("async function", "Declare an async action"),
            ("stream function", "Declare a lazy async stream action"),
            ("returns", "Specify action return type"),
            ("emitting", "Specify stream element type"),
            ("or error", "Fallible Result return type"),
            ("return", "Return ok(value) from a fallible action"),
            ("fail with", "Return error(err) from a fallible action"),
            ("throw", "Throw an exception (backwards compatibility; prefer 'fail with')"),
            ("for any", "Declare generic type parameters on an action"),
            ("text like", "TypeScript-compatible template literal type"),
            ("or fail", "Propagate error from a fallible expression"),
            ("or fail with", "Convert none/error into a custom failure"),
            ("or default", "Provide fallback value for optional/Result"),
            ("or return", "Return fallback early on none/error"),
            ("check", "Exhaustive pattern match block"),
            ("when", "Pattern match arm"),
            ("otherwise", "Catch-all pattern arm"),
            ("variable", "Declare a mutable local binding"),
            ("let", "Bind an immutable value"),
            (
                "require",
                "Check a condition and specify what happens otherwise",
            ),
            ("where", "Keep rows that match a Boolean condition"),
            (
                "order by",
                "Sort by a record field, ascending or descending",
            ),
            ("take", "Keep at most this many rows"),
            ("select", "Choose the value for each row"),
            ("distinct", "Keep the first occurrence of each value"),
            ("sum", "Add a numeric expression across rows"),
            ("always", "Run cleanup on function exit, in reverse order"),
            (
                "together",
                "Start independent async calls and wait for all results",
            ),
            ("run up to", "Limit concurrent calls in a collection"),
            (
                "retryable async function",
                "Declare an async operation safe to repeat",
            ),
            (
                "retry up to",
                "Retry a failed operation a limited number of times",
            ),
            ("timeout after", "Set a deadline for all attempts"),
            ("clamp", "Limit a number to a range"),
            ("round", "Round a Float to nearest"),
            ("is positive", "Greater than zero"),
            ("is negative", "Less than zero"),
            ("for each", "Loop over list, map, or range"),
            ("wait for", "Await an async action"),
            ("wait for each", "Consume a lazy async stream"),
            ("is at least", "Greater than or equal (>=)"),
            ("is at most", "Less than or equal (<=)"),
            ("is above", "Greater than (>)"),
            ("is below", "Less than (<)"),
            ("is empty", "Check empty list, map, or text"),
            ("is not empty", "Check non-empty list, map, or text"),
            ("length of", "Number of elements / chars"),
            ("first of", "Optional first element of a list"),
            ("value for", "Optional map lookup: value for (k) in (map)"),
            ("keys of", "Sorted list of map keys"),
            ("parseInteger", "Parse Text into Integer or error Text"),
            ("all ok from", "Collect List of Result into Result of List"),
            ("print", "Write value to standard output"),
        ] {
            if seen.insert(kw.to_string()) {
                items.push(make_completion(kw, 14, doc)); // Keyword
            }
        }

        JsonValue::Array(items)
    }

    fn handle_code_action(&self, params: &JsonValue) -> JsonValue {
        let Some(uri) = params
            .get("textDocument")
            .and_then(|td| td.get("uri"))
            .and_then(JsonValue::as_str)
        else {
            return JsonValue::Array(Vec::new());
        };
        let Some(diags) = params
            .get("context")
            .and_then(|c| c.get("diagnostics"))
            .and_then(JsonValue::as_array)
        else {
            return JsonValue::Array(Vec::new());
        };

        let mut actions = Vec::new();
        for d in diags {
            let Some(msg) = d.get("message").and_then(JsonValue::as_str) else {
                continue;
            };
            let Some(range) = d.get("range").cloned() else {
                continue;
            };
            let replacement = if msg.contains("Unexpected '===' operator") {
                Some(("Replace with '=='", "=="))
            } else if msg.contains("Unexpected '!==' operator") {
                Some(("Replace with '!='", "!="))
            } else if msg.contains("Unexpected '!' operator") {
                Some(("Replace with 'not '", "not "))
            } else if msg.contains("Unexpected '&&' operator") {
                Some(("Replace with 'and'", "and"))
            } else if msg.contains("Unexpected '||' operator") {
                Some(("Replace with 'or'", "or"))
            } else if msg.contains("Unexpected '??' operator") {
                Some(("Replace with 'or default'", "or default"))
            } else if msg.contains("Unexpected '?' operator") {
                Some(("Replace with ' or fail'", " or fail"))
            } else if msg.contains("Unexpected '::' operator") {
                Some(("Replace with '.'", "."))
            } else {
                None
            };

            if let Some((title, new_text)) = replacement {
                let edit = JsonValue::obj(vec![(
                    "changes",
                    JsonValue::obj(vec![(
                        uri,
                        JsonValue::Array(vec![JsonValue::obj(vec![
                            ("range", range),
                            ("newText", JsonValue::str(new_text)),
                        ])]),
                    )]),
                )]);
                actions.push(JsonValue::obj(vec![
                    ("title", JsonValue::str(title)),
                    ("kind", JsonValue::str("quickfix")),
                    ("edit", edit),
                ]));
            }
        }
        JsonValue::Array(actions)
    }

    fn handle_semantic_tokens(&self, params: &JsonValue) -> JsonValue {
        let Some(uri) = params
            .get("textDocument")
            .and_then(|td| td.get("uri"))
            .and_then(JsonValue::as_str)
        else {
            return JsonValue::obj(vec![("data", JsonValue::Array(Vec::new()))]);
        };
        let Some(path) = uri_to_canonical_path(uri) else {
            return JsonValue::obj(vec![("data", JsonValue::Array(Vec::new()))]);
        };
        let Some(text) = self.get_doc_text(&path) else {
            return JsonValue::obj(vec![("data", JsonValue::Array(Vec::new()))]);
        };
        let sf = SourceFile::new(path, text.clone());
        let Ok(tokens) = lexer::lex(FileId(0), &text) else {
            return JsonValue::obj(vec![("data", JsonValue::Array(Vec::new()))]);
        };

        let mut data = Vec::new();
        let mut prev_line = 0u32;
        let mut prev_char = 0u32;

        for tok in tokens {
            let token_type: Option<u32> = match &tok.kind {
                TokenKind::Public
                | TokenKind::Record
                | TokenKind::Choice
                | TokenKind::Class
                | TokenKind::Async
                | TokenKind::Mutable
                | TokenKind::Set
                | TokenKind::If
                | TokenKind::Else
                | TokenKind::Check
                | TokenKind::When
                | TokenKind::While
                | TokenKind::Break
                | TokenKind::Continue
                | TokenKind::Return
                | TokenKind::Succeed
                | TokenKind::Fail
                | TokenKind::Emit
                | TokenKind::Wait
                | TokenKind::Ignore
                | TokenKind::Then
                | TokenKind::Do
                | TokenKind::Ask
                | TokenKind::Tell
                | TokenKind::True
                | TokenKind::False
                | TokenKind::None => Some(0), // keyword
                TokenKind::Is
                | TokenKind::And
                | TokenKind::Or
                | TokenKind::Contains
                | TokenKind::EqEq
                | TokenKind::BangEq
                | TokenKind::Lt
                | TokenKind::LtEq
                | TokenKind::Gt
                | TokenKind::GtEq
                | TokenKind::Arrow
                | TokenKind::FatArrow
                | TokenKind::Question
                | TokenKind::Bang
                | TokenKind::PlusEq
                | TokenKind::MinusEq
                | TokenKind::StarEq
                | TokenKind::SlashEq
                | TokenKind::DotDot
                | TokenKind::DotDotEq => Some(6), // operator
                TokenKind::StringLit(_)
                | TokenKind::StringStart(_)
                | TokenKind::StringMid(_)
                | TokenKind::StringEnd(_) => Some(4), // string
                TokenKind::IntLit(_) | TokenKind::DecimalLit(_) => Some(5), // number
                TokenKind::Ident(s) => {
                    if matches!(
                        s.as_str(),
                        "Int"
                            | "Float"
                            | "Bool"
                            | "Void"
                            | "Integer" | "Whole"
                            | "Decimal"
                            | "Text"
                            | "Boolean"
                            | "Nothing"
                            | "List"
                            | "Map"
                            | "Stream"
                            | "Future"
                            | "ClassRef"
                            | "optional"
                    ) || s.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                    {
                        Some(1) // type
                    } else if matches!(
                        s.as_str(),
                        "pub"
                            | "fn"
                            | "var"
                            | "match"
                            | "await"
                            | "to"
                            | "from"
                            | "use"
                            | "returns" | "variable" | "require" | "always" | "together" | "retryable" | "retry" | "timeout" | "distinct" | "select" | "order" | "take" | "sum" | "returning"
                            | "emitting"
                            | "with"
                            | "where"
                            | "each"
                            | "through"
                            | "stream"
                            | "type"
                            | "needs"
                            | "handling"
                            | "marked"
                            | "using"
                            | "add"
                            | "subtract"
                            | "increase"
                            | "decrease"
                            | "append"
                            | "remove"
                    ) {
                        Some(0) // keyword
                    } else {
                        None
                    }
                }
                _ => None,
            };

            let Some(ty_idx) = token_type else {
                continue;
            };
            let (s_line, s_char) = sf.lsp_position(tok.span.start);
            let (e_line, e_char) = sf.lsp_position(tok.span.end);
            // Semantic tokens must stay on a single line
            if s_line != e_line || e_char <= s_char {
                continue;
            }
            let len = e_char - s_char;
            let delta_line = s_line - prev_line;
            let delta_start = if delta_line == 0 {
                s_char - prev_char
            } else {
                s_char
            };
            data.push(JsonValue::Int(delta_line as i64));
            data.push(JsonValue::Int(delta_start as i64));
            data.push(JsonValue::Int(len as i64));
            data.push(JsonValue::Int(ty_idx as i64));
            data.push(JsonValue::Int(0));
            prev_line = s_line;
            prev_char = s_char;
        }

        JsonValue::obj(vec![("data", JsonValue::Array(data))])
    }

    fn get_doc_text(&self, path: &Path) -> Option<String> {
        self.open_docs
            .get(path)
            .cloned()
            .or_else(|| fs::read_to_string(path).ok())
    }
}

// ============================================================================
// Symbol Indexing, Hover, & Cursor Lookup
// ============================================================================

fn collect_project_symbols(
    analysis: &Analysis,
    active_uri: &str,
    active_path: &Path,
    active_sf: &SourceFile,
) -> Vec<IndexedSymbol> {
    let mut symbols = Vec::new();
    if let Some(ref loaded) = analysis.loaded {
        for lm in &loaded.modules {
            let uri = if lm.path == active_path {
                active_uri.to_string()
            } else {
                path_to_uri(&lm.path)
            };
            if let Some(sf) = loaded.sources.get(lm.file) {
                index_module_symbols(lm, sf, &uri, &mut symbols);
            }
        }
    } else if let Some((_, _, ref module)) = analysis.current_module {
        let dummy_lm = LoadedModule {
            id: 0,
            file: FileId(0),
            path: active_path.to_path_buf(),
            module: module.clone(),
            is_transpiled_source: false,
            transpile_meta: None,
            wasm_artifact: None,
            native_bridge: None,
            node_builtin: None,
            resolved_imports: HashMap::new(),
            resolved_native_imports: HashMap::new(),
        };
        index_module_symbols(&dummy_lm, active_sf, active_uri, &mut symbols);
    }
    symbols
}

fn index_module_symbols(
    lm: &LoadedModule,
    sf: &SourceFile,
    uri: &str,
    out: &mut Vec<IndexedSymbol>,
) {
    let m = &lm.module;

    for alias in &m.aliases {
        let name = display_ident(&alias.name);
        let vis = if alias.public { "public " } else { "" };
        let sig = format!("{}type {} = {}", vis, name, format_type_expr(&alias.target));
        out.push(IndexedSymbol {
            norm_key: normalize_symbol_key(&name),
            display_name: name,
            kind: SymbolKind::TypeAlias,
            detail: sig.clone(),
            hover_doc: format!("```clarity\n{}\n```", sig),
            uri: uri.to_string(),
            range: span_tuple(sf, alias.span),
        });
    }

    for rec in &m.records {
        let name = display_ident(&rec.name);
        let vis = if rec.public { "public " } else { "" };
        let mut doc = format!("```clarity\n{}record {} {{\n", vis, name);
        for f in &rec.fields {
            doc.push_str(&format!(
                "    {}: {}\n",
                display_ident(&f.name),
                format_type_expr(&f.ty)
            ));
        }
        doc.push_str("}\n```");
        out.push(IndexedSymbol {
            norm_key: normalize_symbol_key(&name),
            display_name: name.clone(),
            kind: SymbolKind::Record,
            detail: format!("{}record {}", vis, name),
            hover_doc: doc,
            uri: uri.to_string(),
            range: span_tuple(sf, rec.span),
        });
    }

    for ch in &m.choices {
        let name = display_ident(&ch.name);
        let vis = if ch.public { "public " } else { "" };
        let mut doc = format!("```clarity\n{}choice {} {{\n", vis, name);
        for v in &ch.variants {
            let vname = display_ident(&v.name);
            if v.fields.is_empty() {
                doc.push_str(&format!("    {}\n", vname));
            } else {
                let fs: Vec<String> = v
                    .fields
                    .iter()
                    .map(|f| format!("{}: {}", display_ident(&f.name), format_type_expr(&f.ty)))
                    .collect();
                doc.push_str(&format!("    {}({})\n", vname, fs.join(", ")));
            }
            let v_sig = if v.fields.is_empty() {
                format!("{}.{}", name, vname)
            } else {
                let fs: Vec<String> = v
                    .fields
                    .iter()
                    .map(|f| format!("{}: {}", display_ident(&f.name), format_type_expr(&f.ty)))
                    .collect();
                format!("{}.{}({})", name, vname, fs.join(", "))
            };
            out.push(IndexedSymbol {
                norm_key: normalize_symbol_key(&vname),
                display_name: vname,
                kind: SymbolKind::Variant,
                detail: format!("variant of {}", name),
                hover_doc: format!("```clarity\n{}\n```", v_sig),
                uri: uri.to_string(),
                range: span_tuple(sf, v.span),
            });
        }
        doc.push_str("}\n```");
        out.push(IndexedSymbol {
            norm_key: normalize_symbol_key(&name),
            display_name: name.clone(),
            kind: SymbolKind::Choice,
            detail: format!("{}choice {}", vis, name),
            hover_doc: doc,
            uri: uri.to_string(),
            range: span_tuple(sf, ch.span),
        });
    }

    for cls in &m.classes {
        let name = display_ident(&cls.name);
        let vis = if cls.public { "public " } else { "" };
        let mut doc = format!("```clarity\n{}class {} {{\n", vis, name);
        for dep in &cls.injected_fields {
            doc.push_str(&format!(
                "    needs {}: {}\n",
                display_ident(&dep.name),
                format_type_expr(&dep.ty)
            ));
        }
        for method in &cls.methods {
            let mname = display_ident(&method.name);
            let async_kw = if method.is_async { "async " } else { "" };
            doc.push_str(&format!(
                "    {}function {} returns {}\n",
                async_kw,
                mname,
                format_type_expr(&method.return_type)
            ));
            out.push(IndexedSymbol {
                norm_key: normalize_symbol_key(&mname),
                display_name: mname.clone(),
                kind: SymbolKind::Method,
                detail: format!("method of {}", name),
                hover_doc: format!(
                    "```clarity\n{}function {} returns {}\n```",
                    async_kw,
                    mname,
                    format_type_expr(&method.return_type)
                ),
                uri: uri.to_string(),
                range: span_tuple(sf, method.span),
            });
        }
        doc.push_str("}\n```");
        out.push(IndexedSymbol {
            norm_key: normalize_symbol_key(&name),
            display_name: name.clone(),
            kind: SymbolKind::Class,
            detail: format!("{}class {}", vis, name),
            hover_doc: doc,
            uri: uri.to_string(),
            range: span_tuple(sf, cls.span),
        });
    }

    for func in &m.functions {
        let name = display_ident(&func.name);
        let sig = format_fn_signature(func);
        out.push(IndexedSymbol {
            norm_key: normalize_symbol_key(&name),
            display_name: name,
            kind: SymbolKind::Function,
            detail: format_fn_detail(func),
            hover_doc: format!("```clarity\n{}\n```", sig),
            uri: uri.to_string(),
            range: span_tuple(sf, func.span),
        });
    }
}

fn find_symbol_at_cursor<'a>(
    sf: &SourceFile,
    offset: usize,
    symbols: &'a [IndexedSymbol],
) -> Option<&'a IndexedSymbol> {
    let (line_1, _) = sf.line_col(offset);
    let line_text = sf.line_text(line_1);
    let line_start = sf.byte_offset_at_lsp((line_1 - 1) as u32, 0);
    let rel = offset.saturating_sub(line_start).min(line_text.len());

    // Collect word spans on this line
    let words = extract_line_words(line_text);
    let cur_idx = words
        .iter()
        .position(|(s, e, _)| rel >= *s && rel <= *e)?;

    // Try longest multi-word phrase containing `cur_idx` (up to 5 words wide)
    let mut best: Option<(usize, &IndexedSymbol)> = None;
    let min_start = cur_idx.saturating_sub(4);
    let max_end = (cur_idx + 4).min(words.len() - 1);

    for start in min_start..=cur_idx {
        for end in cur_idx..=max_end {
            let phrase: String = words[start..=end]
                .iter()
                .map(|(_, _, w)| *w)
                .collect::<Vec<_>>()
                .join(" ");
            let norm = normalize_symbol_key(&phrase);
            if let Some(sym) = symbols.iter().find(|s| s.norm_key == norm) {
                let word_count = end - start + 1;
                if best.is_none_or(|(best_len, _)| word_count > best_len) {
                    best = Some((word_count, sym));
                }
            }
        }
    }

    best.map(|(_, sym)| sym)
}

fn find_local_hover(
    module: &Module,
    checked: Option<&CheckedProgram>,
    sf: &SourceFile,
    offset: usize,
) -> Option<String> {
    let (line_1, _) = sf.line_col(offset);
    let line_text = sf.line_text(line_1);
    let line_start = sf.byte_offset_at_lsp((line_1 - 1) as u32, 0);
    let rel = offset.saturating_sub(line_start).min(line_text.len());
    let words = extract_line_words(line_text);
    let cur_idx = words.iter().position(|(s, e, _)| rel >= *s && rel <= *e)?;

    // Find enclosing function
    let func = module
        .functions
        .iter()
        .find(|f| offset >= f.span.start && offset <= f.span.end)?;

    let mut candidate_norms = Vec::new();
    let min_start = cur_idx.saturating_sub(3);
    let max_end = (cur_idx + 3).min(words.len() - 1);
    for start in min_start..=cur_idx {
        for end in cur_idx..=max_end {
            let phrase: String = words[start..=end]
                .iter()
                .map(|(_, _, w)| *w)
                .collect::<Vec<_>>()
                .join(" ");
            candidate_norms.push(normalize_symbol_key(&phrase));
        }
    }

    // Check function parameters
    for p in &func.params {
        let p_norm = normalize_symbol_key(&p.name);
        if candidate_norms.contains(&p_norm) {
            return Some(format!(
                "```clarity\n(parameter) {}: {}\n```",
                display_ident(&p.name),
                format_type_expr(&p.ty)
            ));
        }
    }

    // Check local let bindings in function body (with checked type if available)
    if let crate::ast::FunctionBody::Portable(ref block) = func.body {
        let mut locals = Vec::new();
        collect_block_locals(block, &mut locals);
        for (lname, is_mut, ty_opt) in locals {
            let l_norm = normalize_symbol_key(&lname);
            if candidate_norms.contains(&l_norm) {
                let mut_kw = if is_mut { "mutable " } else { "" };
                if let Some(ty) = ty_opt {
                    return Some(format!(
                        "```clarity\n(local) {}{}: {}\n```",
                        mut_kw,
                        display_ident(&lname),
                        ty
                    ));
                }
                // Look up checked binding type if available
                if let Some(prog) = checked
                    && let Some(cmod) = prog.modules.iter().find(|m| m.name == module.name)
                    && let Some(cfunc) = cmod.functions.iter().find(|f| f.name == func.name)
                    && let crate::types::CheckedFunctionBody::Portable(ref stmts) = cfunc.body
                    && let Some(ty_str) = find_checked_local_type(stmts, &lname)
                {
                    return Some(format!(
                        "```clarity\n(local) {}{}: {}\n```",
                        mut_kw,
                        display_ident(&lname),
                        ty_str
                    ));
                }
                return Some(format!(
                    "```clarity\n(local) {}{}\n```",
                    mut_kw,
                    display_ident(&lname)
                ));
            }
        }
    }

    None
}

fn find_checked_local_type(stmts: &[crate::types::CheckedStmt], name: &str) -> Option<String> {
    use crate::types::CheckedStmtKind;
    for stmt in stmts {
        match &stmt.kind {
            CheckedStmtKind::Together(tasks) => {
                if let Some((_, call)) = tasks.iter().find(|(n, _)| n == name)
                    && let crate::types::Type::Future(inner) = &call.ty
                {
                    return Some(inner.to_string());
                }
            }
            CheckedStmtKind::Let { name: n, ty, .. }
            | CheckedStmtKind::LetMatch { name: n, ty, .. }
            | CheckedStmtKind::LetOrReturn { name: n, ty, .. }
                if n == name =>
            {
                return Some(ty.to_string());
            }
            CheckedStmtKind::If {
                then_stmts,
                else_stmts,
                ..
            } => {
                if let Some(t) = find_checked_local_type(then_stmts, name) {
                    return Some(t);
                }
                if let Some(es) = else_stmts
                    && let Some(t) = find_checked_local_type(es, name)
                {
                    return Some(t);
                }
            }
            CheckedStmtKind::While { body, .. }
            | CheckedStmtKind::ForEachList { body, .. }
            | CheckedStmtKind::ForEachMap { body, .. }
            | CheckedStmtKind::ForRange { body, .. }
            | CheckedStmtKind::ForEachAwait { body, .. } => {
                if let Some(t) = find_checked_local_type(body, name) {
                    return Some(t);
                }
            }
            CheckedStmtKind::Match { arms, .. } => {
                for arm in arms {
                    if let Some(t) = find_checked_local_type(&arm.body, name) {
                        return Some(t);
                    }
                }
            }
            _ => {}
        }
    }
    None
}

fn collect_enclosing_locals(module: &Module, offset: usize) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let Some(func) = module
        .functions
        .iter()
        .find(|f| offset >= f.span.start && offset <= f.span.end)
    else {
        return out;
    };
    for p in &func.params {
        out.push((
            display_ident(&p.name),
            format!("parameter: {}", format_type_expr(&p.ty)),
        ));
    }
    if let crate::ast::FunctionBody::Portable(ref block) = func.body {
        let mut locals = Vec::new();
        collect_block_locals(block, &mut locals);
        for (name, is_mut, ty_opt) in locals {
            let detail = match ty_opt {
                Some(ty) => format!("{}: {}", if is_mut { "mutable local" } else { "local" }, ty),
                None => if is_mut { "mutable local" } else { "local" }.to_string(),
            };
            out.push((display_ident(&name), detail));
        }
    }
    out
}

fn collect_block_locals(block: &Block, out: &mut Vec<(String, bool, Option<String>)>) {
    for stmt in &block.stmts {
        collect_stmt_locals(stmt, out);
    }
}

fn collect_stmt_locals(stmt: &Stmt, out: &mut Vec<(String, bool, Option<String>)>) {
    match &stmt.kind {
        StmtKind::Together(tasks) => {
            out.extend(tasks.iter().map(|(name, _)| (name.clone(), false, None)))
        }
        StmtKind::Let {
            name, mutable, ty, ..
        }
        | StmtKind::LetMatch {
            name, mutable, ty, ..
        }
        | StmtKind::LetOrReturn {
            name, mutable, ty, ..
        } => {
            out.push((name.clone(), *mutable, ty.as_ref().map(format_type_expr)));
        }
        StmtKind::If {
            then_block,
            else_branch,
            ..
        } => {
            collect_block_locals(then_block, out);
            match else_branch {
                Some(crate::ast::ElseBranch::Else(eb)) => collect_block_locals(eb, out),
                Some(crate::ast::ElseBranch::ElseIf(elif)) => collect_stmt_locals(elif, out),
                None => {}
            }
        }
        StmtKind::While { body, .. }
        | StmtKind::ForEach { body, .. }
        | StmtKind::ForEachAwait { body, .. } => {
            collect_block_locals(body, out);
        }
        StmtKind::Match { arms, .. } => {
            for arm in arms {
                collect_block_locals(&arm.body, out);
            }
        }
        _ => {}
    }
}

fn builtin_hover_doc(word: &str) -> Option<&'static str> {
    match word {
        "Integer" | "Whole" => Some("**`Integer`** — 64-bit signed integer (`i64` in Rust, `int64` in Go, `number` in TypeScript)."),
        "Float" | "Decimal" => Some("**`Float`** — 64-bit floating-point number (`f64` in Rust, `float64` in Go, `number` in TypeScript)."),
        "Text" => Some("**`Text`** — UTF-8 string (`String` in Rust, `string` in Go & TypeScript). Supports `{expr}` interpolation."),
        "Boolean" => Some("**`Boolean`** — Logical `true` or `false`."),
        "Nothing" => Some("**`Nothing`** — Unit / void return type."),
        "List" => Some("**`List of T`** — Ordered dynamic list. Safe helpers: `length of (xs)`, `first of (xs)`, `item at (i) in (xs)`, `xs is empty`."),
        "Map" => Some("**`Map of K to V`** — Key-value map (`K` must be `Text`, `Whole`, or `Boolean`). Lookup: `value for (k) in (m)`, `keys of (m)`, `m contains k`."),
        "Stream" => Some("**`Stream of T`** — Cold, lazy pull-for-pull async stream created with `stream to ... emitting T` and consumed with `wait for each`."),
        "optional" => Some("**`optional T`** — Either `some(value)` or `none`. Unwrap with `or default`, `or fail with`, `or return`, or `check`."),
        "check" => Some("**`check <expr> { when ... }`** — Exhaustive pattern matching (`E310`) with dead-arm detection (`E311`), nested patterns, `or`-patterns, and `where` guards."),
        "succeed" => Some("**`succeed with <value>`** — Return a successful `ok(value)` result from a fallible `... or error ...` action."),
        "fail" => Some("**`fail with <error>`** — Return an `error(err)` result from a fallible `... or error ...` action."),
        "throw" => Some("**`throw <value>`** — Throw an exception (emits `throw` in TypeScript, `panic` in Go/Rust). Undesired in idiomatic Clarity, but supported for backwards compatibility; prefer `fail with` and `... or error ...`."),
        "like" => Some("**`text like \"/api/{Version}/{Whole}\"`** — Template literal type. Emits a native template literal type in TypeScript and `string`/`String` in Go/Rust."),
        "variable" | "mutable" => Some("**`variable name = expr`** — Declares a mutable local variable. Update explicitly with `set`, `add`, `subtract`, `increase`, `decrease`, `append`, or `remove`."),
        "emit" => Some("**`emit <value>`** — Yield the next value from a `stream to` lazy async generator."),
        "print" => Some("**`print(value)`** — Built-in output function across TypeScript, Go, and Rust."),
        _ => None,
    }
}

// ============================================================================
// Formatting, URI, and Utility Helpers
// ============================================================================

fn parse_single_module(path: &Path, source: &str) -> Result<(FileId, PathBuf, Module), Vec<Diagnostic>> {
    let mod_name = path
        .file_stem()
        .and_then(|s| s.to_str())
        .map(sanitize_snake)
        .unwrap_or_else(|| "main".to_string());
    let tokens = lexer::lex(FileId(0), source)?;
    let module = parser::parse(FileId(0), &mod_name, tokens)?;
    Ok((FileId(0), path.to_path_buf(), module))
}

fn find_clarity_project_root(file_path: &Path) -> Option<PathBuf> {
    let mut cur = file_path.parent()?;
    loop {
        if cur.join("clarity.toml").is_file() {
            return Some(cur.to_path_buf());
        }
        cur = cur.parent()?;
    }
}

fn format_type_expr(ty: &TypeExpr) -> String {
    match &ty.kind {
        TypeExprKind::Named(n) => match n.as_str() {
            "Whole" | "Int" => "Integer".into(),
            "Decimal" => "Float".into(),
            "Bool" => "Boolean".into(),
            _ => display_ident(n),
        },
        TypeExprKind::Generic { name, args } => {
            let base = display_ident(name);
            if args.len() == 1 {
                format!("{} of {}", base, format_type_expr(&args[0]))
            } else {
                let ps: Vec<String> = args.iter().map(format_type_expr).collect();
                format!("{} of ({})", base, ps.join(", "))
            }
        }
        TypeExprKind::TemplateLiteral(parts) => {
            let mut out = String::from("text like \"");
            for p in parts {
                match p {
                    crate::ast::TemplateTypePart::Literal(s) => out.push_str(s),
                    crate::ast::TemplateTypePart::Type(t) => {
                        out.push('{');
                        out.push_str(&format_type_expr(t));
                        out.push('}');
                    }
                }
            }
            out.push('"');
            out
        }
        TypeExprKind::List(inner) => format!("List of {}", format_type_expr(inner)),
        TypeExprKind::Map(k, v) => {
            format!("Map of {} to {}", format_type_expr(k), format_type_expr(v))
        }
        TypeExprKind::Optional(inner) => format!("optional {}", format_type_expr(inner)),
        TypeExprKind::Result(ok, err) => {
            format!("{} or error {}", format_type_expr(ok), format_type_expr(err))
        }
        TypeExprKind::Stream(inner) => format!("Stream<{}>", format_type_expr(inner)),
        TypeExprKind::Function { params, ret } => {
            let ps: Vec<String> = params.iter().map(format_type_expr).collect();
            format!("function({}) returns {}", ps.join(", "), format_type_expr(ret))
        }
    }
}

fn format_fn_signature(func: &FunctionDecl) -> String {
    let vis = if func.public { "public " } else { "" };
    let kind = if func.is_generator {
        "stream function "
    } else if func.is_async {
        if func.retryable {
            "retryable async function "
        } else {
            "async function "
        }
    } else {
        "function "
    };
    let name = display_ident(&func.name);
    let ps: Vec<String> = func
        .params
        .iter()
        .map(|p| format!("{}: {}", display_ident(&p.name), format_type_expr(&p.ty)))
        .collect();
    let params = format!("({})", ps.join(", "));
    let ret = match &func.return_type {
        Some(ty) => format!(" returns {}", format_type_expr(ty)),
        None => String::new(),
    };
    format!("{}{}{}{}{}", vis, kind, name, params, ret)
}

fn format_fn_detail(func: &FunctionDecl) -> String {
    let params: Vec<String> = func
        .params
        .iter()
        .map(|p| format!("{}: {}", display_ident(&p.name), format_type_expr(&p.ty)))
        .collect();
    let ret = match &func.return_type {
        Some(ty) => format!(" returns {}", format_type_expr(ty)),
        None => String::new(),
    };
    format!("({}){}", params.join(", "), ret)
}

fn display_ident(raw: &str) -> String {
    raw.to_string()
}

fn normalize_symbol_key(raw: &str) -> String {
    raw.trim().to_ascii_lowercase()
}

fn extract_line_words(line: &str) -> Vec<(usize, usize, &str)> {
    let bytes = line.as_bytes();
    let mut words = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            words.push((start, i, &line[start..i]));
        } else {
            i += 1;
        }
    }
    words
}

fn word_at_offset(src: &str, offset: usize) -> String {
    let bytes = src.as_bytes();
    let pos = offset.min(bytes.len());
    let mut start = pos;
    while start > 0 && (bytes[start - 1].is_ascii_alphanumeric() || bytes[start - 1] == b'_') {
        start -= 1;
    }
    let mut end = pos;
    while end < bytes.len() && (bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_') {
        end += 1;
    }
    src[start..end].to_string()
}

fn extract_text_doc_position(params: &JsonValue) -> Option<(String, PathBuf, u32, u32)> {
    let uri = params
        .get("textDocument")?
        .get("uri")?
        .as_str()?
        .to_string();
    let pos = params.get("position")?;
    let line = pos.get("line")?.as_u32()?;
    let character = pos.get("character")?.as_u32()?;
    let path = uri_to_canonical_path(&uri)?;
    Some((uri, path, line, character))
}

fn span_tuple(sf: &SourceFile, span: Span) -> (u32, u32, u32, u32) {
    let (sl, sc) = sf.lsp_position(span.start);
    let (el, ec) = sf.lsp_position(span.end.max(span.start));
    (sl, sc, el, ec)
}

fn span_to_lsp_range(sf: &SourceFile, span: Span) -> JsonValue {
    let (sl, sc, el, ec) = span_tuple(sf, span);
    tuple_to_lsp_range((sl, sc, el, ec))
}

fn tuple_to_lsp_range((sl, sc, el, ec): (u32, u32, u32, u32)) -> JsonValue {
    JsonValue::obj(vec![
        (
            "start",
            JsonValue::obj(vec![
                ("line", JsonValue::Int(sl as i64)),
                ("character", JsonValue::Int(sc as i64)),
            ]),
        ),
        (
            "end",
            JsonValue::obj(vec![
                ("line", JsonValue::Int(el as i64)),
                ("character", JsonValue::Int(ec as i64)),
            ]),
        ),
    ])
}

fn zero_lsp_range() -> JsonValue {
    tuple_to_lsp_range((0, 0, 0, 0))
}

fn make_hover(markdown: &str) -> JsonValue {
    JsonValue::obj(vec![(
        "contents",
        JsonValue::obj(vec![
            ("kind", JsonValue::str("markdown")),
            ("value", JsonValue::str(markdown)),
        ]),
    )])
}

fn make_location(uri: &str, range: (u32, u32, u32, u32)) -> JsonValue {
    JsonValue::obj(vec![
        ("uri", JsonValue::str(uri)),
        ("range", tuple_to_lsp_range(range)),
    ])
}

fn make_doc_symbol(
    name: &str,
    detail: &str,
    kind: i64,
    range: JsonValue,
    selection_range: JsonValue,
    children: Vec<JsonValue>,
) -> JsonValue {
    let mut entries = vec![
        ("name", JsonValue::str(name)),
        ("detail", JsonValue::str(detail)),
        ("kind", JsonValue::Int(kind)),
        ("range", range),
        ("selectionRange", selection_range),
    ];
    if !children.is_empty() {
        entries.push(("children", JsonValue::Array(children)));
    }
    JsonValue::obj(entries)
}

fn make_completion(label: &str, kind: i64, detail: &str) -> JsonValue {
    JsonValue::obj(vec![
        ("label", JsonValue::str(label)),
        ("kind", JsonValue::Int(kind)),
        ("detail", JsonValue::str(detail)),
    ])
}

pub fn uri_to_path(uri: &str) -> Option<PathBuf> {
    let raw = uri.strip_prefix("file://")?;
    let decoded = percent_decode(raw);
    Some(PathBuf::from(decoded))
}

fn uri_to_canonical_path(uri: &str) -> Option<PathBuf> {
    let p = uri_to_path(uri)?;
    Some(fs::canonicalize(&p).unwrap_or(p))
}

pub fn path_to_uri(path: &Path) -> String {
    let s = path.to_string_lossy().replace('\\', "/");
    let mut out = String::from("file://");
    if !s.starts_with('/') {
        out.push('/');
    }
    for b in s.bytes() {
        if b.is_ascii_alphanumeric() || matches!(b, b'/' | b'-' | b'_' | b'.' | b'~' | b':') {
            out.push(b as char);
        } else {
            out.push_str(&format!("%{:02X}", b));
        }
    }
    out
}

fn percent_decode(s: &str) -> String {
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' && i + 2 < bytes.len() {
            if let Ok(val) = u8::from_str_radix(&s[i + 1..i + 3], 16) {
                out.push(val);
                i += 3;
                continue;
            }
        }
        out.push(bytes[i]);
        i += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}
