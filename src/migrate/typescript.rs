//! TypeScript (`.ts`) -> Clarity (`.clarity`) source migrator.

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};

use crate::migrate::MigratedSource;
use crate::migrate::common::{
    detect_mutated_vars, find_call_open_paren, find_matching_delim, find_plain_assignment,
    find_top_level, format_action_decl, format_action_signature, format_assignment_stmt,
    format_call_with_args, format_choice_decl, format_compact_if_expr,
    format_compound_assignment_stmt, format_generic_type_usage, format_if_branch_chain,
    format_list_type, format_match_arm, format_optional_type, format_record_literal, indent_lines,
    is_complex_field_value, line_number_at, rewrite_ts_common_expr, simplify_clarity_idioms,
    split_block_statements, split_top_level, strip_c_style_comments,
};
use crate::migrate::naming::{
    to_clarity_action_name, to_clarity_member_name, to_clarity_ts_member_name,
    to_clarity_ts_value_name, to_clarity_type_name, to_clarity_value_name,
    to_clarity_variant_name,
};

struct TsMigrator {
    cleaned: String,
    out: String,
    warnings: Vec<(usize, String)>,
    has_main: bool,
    exported_symbols: Vec<String>,
    /// Maps original TS identifiers -> Clarity names for types, functions, imports.
    ident_map: HashMap<String, String>,
    /// Known Clarity record type names (e.g. `Line Item`) for object literal typing.
    known_records: HashSet<String>,
    /// Known external imported namespaces/values whose member names shouldn't be renamed.
    external_idents: HashSet<String>,
    /// Imported Node.js built-in namespace aliases (e.g. `"path"` -> `"node:path"`).
    node_ns_aliases: HashMap<String, &'static str>,
    /// Directly imported Node.js built-in symbols (`local_alias` -> `(canonical_mod, orig_name)`).
    node_direct_imports: HashMap<String, (&'static str, String)>,
    /// Pre-scanned local binding/parameter identifiers so synthesized Node built-in imports never
    /// collide with local `const`/`let` names (preventing JS TDZ errors like `const fromHex = fromHex(...)`).
    declared_local_names: HashSet<String>,
    /// Accumulated virtual Node.js built-in imports: `canonical_mod` -> (`export_name` -> `local_alias`).
    used_node_imports: RefCell<BTreeMap<&'static str, BTreeMap<String, String>>>,
}

pub fn migrate_typescript_source(source: &str) -> MigratedSource {
    let cleaned = strip_c_style_comments(source);
    let declared_local_names = scan_ts_local_binding_names(&cleaned);
    let mut m = TsMigrator {
        cleaned,
        out: String::new(),
        warnings: Vec::new(),
        has_main: false,
        exported_symbols: Vec::new(),
        ident_map: HashMap::new(),
        known_records: HashSet::new(),
        external_idents: HashSet::new(),
        node_ns_aliases: HashMap::new(),
        node_direct_imports: HashMap::new(),
        declared_local_names,
        used_node_imports: RefCell::new(BTreeMap::new()),
    };
    m.migrate_all();
    MigratedSource {
        clarity_code: m.out,
        warnings: m.warnings,
        has_main: m.has_main,
        exported_symbols: m.exported_symbols,
    }
}

impl TsMigrator {
    fn migrate_all(&mut self) {
        let src = self.cleaned.clone();
        // Pre-scan top-level TS declarations so forward calls resolve cleanly
        for raw_line in src.lines() {
            let t = raw_line.trim();
            let after = t.strip_prefix("export ").unwrap_or(t).trim_start();
            let after = after.strip_prefix("default ").unwrap_or(after).trim_start();
            let after_async = after.strip_prefix("async ").unwrap_or(after).trim_start();
            if let Some(rest) = after_async.strip_prefix("function") {
                let rest = rest.trim_start().strip_prefix('*').unwrap_or(rest).trim_start();
                if let Some(lp) = rest.find('(') {
                    let fname = rest[..lp].split('<').next().unwrap_or("").trim();
                    if !fname.is_empty()
                        && fname
                            .chars()
                            .all(|c| c.is_ascii_alphanumeric() || c == '_')
                    {
                        self.ident_map
                            .insert(fname.to_string(), to_clarity_action_name(fname));
                    }
                }
            }
        }
        let bytes = src.as_bytes();
        let mut pos = 0usize;
        let mut pending_decorators: Vec<String> = Vec::new();

        while pos < bytes.len() {
            // Skip whitespace and stray semicolons
            while pos < bytes.len()
                && (bytes[pos].is_ascii_whitespace() || bytes[pos] == b';')
            {
                pos += 1;
            }
            if pos >= bytes.len() {
                break;
            }

            let line = line_number_at(&src, pos);
            let rest = &src[pos..];

            // Leading decorator `@Controller(...)`
            if rest.starts_with('@') {
                let (dec, consumed) = parse_ts_decorator(rest);
                pending_decorators.push(dec);
                pos += consumed;
                continue;
            }

            // `import ...`
            if starts_with_keyword(rest, "import") {
                let end = find_stmt_end(rest);
                let stmt = rest[..end].trim();
                self.emit_import(stmt, line);
                pos += end;
                continue;
            }

            // Optional `export ` prefix
            let (is_public, after_export, export_len) = if starts_with_keyword(rest, "export") {
                let after = rest["export".len()..].trim_start();
                // Re-export: `export { a, b } from "./mod";`, `export type { A } from "./mod";`, or `export * from "./mod";`
                if after.starts_with('{')
                    || after.starts_with('*')
                    || (starts_with_keyword(after, "type")
                        && after["type".len()..].trim_start().starts_with('{'))
                {
                    let end = find_stmt_end(rest);
                    let stmt = rest[..end].trim().trim_end_matches(';').trim();
                    self.out.push_str(&format_ts_reexport(stmt));
                    self.out.push('\n');
                    pos += end;
                    continue;
                }
                let after = if starts_with_keyword(after, "default") {
                    after["default".len()..].trim_start()
                } else {
                    after
                };
                let offset = rest.len() - after.len();
                (true, after, offset)
            } else {
                (false, rest, 0)
            };

            // Strip optional `declare ` / `abstract ` prefix
            let (after_export, extra_prefix_len) = if starts_with_keyword(after_export, "abstract") {
                let a = after_export["abstract".len()..].trim_start();
                (a, after_export.len() - a.len())
            } else if starts_with_keyword(after_export, "declare") {
                let a = after_export["declare".len()..].trim_start();
                (a, after_export.len() - a.len())
            } else {
                (after_export, 0)
            };
            let export_len = export_len + extra_prefix_len;

            // `interface Name { ... }`
            if starts_with_keyword(after_export, "interface") {
                if let Some(consumed) = self.emit_interface(after_export, is_public, line) {
                    pending_decorators.clear();
                    pos += export_len + consumed;
                    continue;
                }
            }

            // `type Name = ...`
            if starts_with_keyword(after_export, "type") {
                let end = find_type_decl_end(after_export);
                let decl = after_export[..end].trim();
                self.emit_type_decl(decl, is_public, line);
                pending_decorators.clear();
                pos += export_len + end;
                continue;
            }

            // `enum Name { ... }`
            if starts_with_keyword(after_export, "enum") {
                if let Some(consumed) = self.emit_enum(after_export, is_public, line) {
                    pending_decorators.clear();
                    pos += export_len + consumed;
                    continue;
                }
            }

            // `class Name { ... }`
            if starts_with_keyword(after_export, "class") {
                let decs = std::mem::take(&mut pending_decorators);
                if let Some(consumed) = self.emit_class(after_export, is_public, &decs, line) {
                    pos += export_len + consumed;
                    continue;
                }
            }

            // `[async] function[*] name(...) ... { ... }`
            if starts_with_keyword(after_export, "function")
                || (starts_with_keyword(after_export, "async")
                    && starts_with_keyword(after_export["async".len()..].trim_start(), "function"))
            {
                pending_decorators.clear();
                if let Some(consumed) = self.emit_function(after_export, is_public, line) {
                    pos += export_len + consumed;
                    continue;
                }
            }

            // `const name = [async] (...) => { ... }` (arrow function) or top-level const
            if starts_with_keyword(after_export, "const")
                || starts_with_keyword(after_export, "let")
            {
                pending_decorators.clear();
                // CommonJS Node.js built-in require: `const fs = require("node:fs");` / `const { join } = require("path");`
                let req_end = find_stmt_end(after_export);
                let req_stmt = after_export[..req_end].trim().trim_end_matches(';').trim();
                if self.try_register_node_require(req_stmt) {
                    pos += export_len + req_end;
                    continue;
                }
                if let Some(consumed) = self.try_emit_arrow_function(after_export, is_public, line)
                {
                    pos += export_len + consumed;
                    continue;
                }
                let end = find_stmt_end(after_export);
                let stmt = after_export[..end].trim().trim_end_matches(';').trim();
                if let Some(after_kw) = stmt.strip_prefix("const ")
                    && let Some(eq) = find_plain_assignment(after_kw)
                {
                    let lhs = after_kw[..eq].trim();
                    let rhs = after_kw[eq + 1..].trim();
                    let (raw_name, ty_opt) = if let Some((n, t)) = split_colon_top_level(lhs) {
                        (n.trim(), Some(map_ts_type(t.trim(), &self.ident_map)))
                    } else {
                        (lhs, None)
                    };
                    if !raw_name.starts_with('{') && !raw_name.starts_with('[') {
                        let cname = to_clarity_ts_value_name(raw_name);
                        self.ident_map.insert(raw_name.to_string(), cname.clone());
                        let val = self.translate_expr(rhs, &self.ident_map, None);
                        let vis = if is_public { "public " } else { "" };
                        if let Some(ty) = ty_opt {
                            self.out.push_str(&format!(
                                "{}constant {}: {} = {}\n\n",
                                vis, cname, ty, val
                            ));
                        } else {
                            self.out
                                .push_str(&format!("{}constant {} = {}\n\n", vis, cname, val));
                        }
                        pos += export_len + end;
                        continue;
                    }
                }
                self.warnings.push((
                    line,
                    format!(
                        "Top-level binding '{}' has no direct Clarity top-level equivalent; wrap in an action or move into 'main'.",
                        truncate_snippet(stmt)
                    ),
                ));
                self.out.push_str(&format!(
                    "// TODO(clarity-migrate): top-level binding: {}\n\n",
                    stmt.replace('\n', " ")
                ));
                pos += export_len + end;
                continue;
            }

            // Top-level test runner blocks (`describe`, `it`, `test`, `beforeEach`, `afterEach`, `beforeAll`, `afterAll`)
            if !is_public {
                let mut top_map = self.ident_map.clone();
                if let Some((rendered, consumed)) =
                    self.try_translate_test_block(rest, &mut top_map, line)
                {
                    pending_decorators.clear();
                    if !self.out.is_empty() && !self.out.ends_with("\n\n") {
                        self.out.push('\n');
                    }
                    self.out.push_str(&rendered);
                    if !self.out.ends_with("\n\n") {
                        self.out.push('\n');
                    }
                    pos += consumed;
                    continue;
                }
            }

            // Unrecognized top-level statement — skip to next line/semicolon and record TODO
            pending_decorators.clear();
            let end = find_stmt_end(rest).max(1);
            let snippet = rest[..end].trim();
            if !snippet.is_empty() {
                self.warnings.push((
                    line,
                    format!(
                        "Unsupported top-level TypeScript construct: {}",
                        truncate_snippet(snippet)
                    ),
                ));
                self.out.push_str(&format!(
                    "// TODO(clarity-migrate): {}\n\n",
                    snippet.replace('\n', " ")
                ));
            }
            pos += end;
        }

        let node_imports = self.format_node_imports();
        if !node_imports.is_empty() {
            if self.out.is_empty() {
                self.out = node_imports;
            } else {
                self.out = format!("{}\n{}", node_imports, self.out);
            }
        }
    }

    fn emit_import(&mut self, stmt: &str, line: usize) {
        let s = stmt.trim().trim_end_matches(';').trim();
        let rest = s.strip_prefix("import").unwrap_or(s).trim();
        // Side-effect import: `import "reflect-metadata"`
        if rest.starts_with('"') || rest.starts_with('\'') {
            let pkg = unquote_js(rest);
            self.out.push_str(&format!("from typescript \"{}\"\n", pkg));
            return;
        }

        let rest = rest.strip_prefix("type ").map(str::trim).unwrap_or(rest);
        let Some(from_idx) = rest.rfind(" from ") else {
            self.warnings
                .push((line, format!("Could not parse import: {}", truncate_snippet(s))));
            self.out
                .push_str(&format!("// TODO(clarity-migrate): {}\n", s));
            return;
        };

        let spec = rest[..from_idx].trim();
        let pkg = unquote_js(rest[from_idx + 6..].trim());
        let is_relative = pkg.starts_with("./") || pkg.starts_with("../");

        if is_relative {
            let clean_path = strip_ts_import_ext(&pkg);
            if spec.starts_with('{') && spec.ends_with('}') {
                let inner = &spec[1..spec.len() - 1];
                let mut names = Vec::new();
                for item in inner.split(',') {
                    let item = item.trim();
                    if item.is_empty() {
                        continue;
                    }
                    let orig = item
                        .split(" as ")
                        .next()
                        .unwrap_or(item)
                        .trim()
                        .strip_prefix("type ")
                        .unwrap_or(item)
                        .trim();
                    let alias = item
                        .split(" as ")
                        .nth(1)
                        .map(str::trim)
                        .unwrap_or(orig);
                    let clarity_name = if is_ts_type_ident(orig) {
                        let t = to_clarity_type_name(orig);
                        self.known_records.insert(t.clone());
                        t
                    } else {
                        to_clarity_ts_value_name(orig)
                    };
                    self.ident_map.insert(alias.to_string(), clarity_name.clone());
                    names.push(clarity_name);
                }
                if !names.is_empty() {
                    self.out.push_str(&format!(
                        "from \"{}\" use {{ {} }}\n",
                        clean_path,
                        names.join(", ")
                    ));
                }
            } else if let Some(ns) = spec.strip_prefix("* as ") {
                let alias = ns.trim();
                self.ident_map.insert(alias.to_string(), alias.to_string());
                self.out
                    .push_str(&format!("from \"{}\" as {}\n", clean_path, alias));
            } else {
                // Default relative import: `import jobConfig from "./configs/job.config.js"`
                let alias = spec.split(',').next().unwrap_or(spec).trim();
                let clarity_name = if is_ts_type_ident(alias) {
                    let t = to_clarity_type_name(alias);
                    self.known_records.insert(t.clone());
                    t
                } else {
                    to_clarity_ts_value_name(alias)
                };
                self.ident_map.insert(alias.to_string(), clarity_name.clone());
                self.out.push_str(&format!(
                    "from \"{}\" use {{ {} }}\n",
                    clean_path, clarity_name
                ));
            }
            return;
        }

        // Portable Node.js built-in module (`node:path`, `fs`, `node:crypto`, `node:http`, etc.):
        // lower to Clarity's native cross-target stdlib modules so TS, Go, and Rust compile natively!
        if let Some(canonical) = crate::node_compat::canonical_node_builtin(&pkg) {
            self.register_node_import_spec(canonical, spec);
            return;
        }

        // External TypeScript package import
        if spec.starts_with('{') && spec.ends_with('}') {
            let inner = &spec[1..spec.len() - 1];
            let mut names = Vec::new();
            for item in inner.split(',') {
                let item = item.trim();
                if item.is_empty() {
                    continue;
                }
                let local = item.split(" as ").last().unwrap_or(item).trim();
                self.external_idents.insert(local.to_string());
                self.ident_map.insert(local.to_string(), local.to_string());
                names.push(local.to_string());
            }
            self.out.push_str(&format!(
                "from typescript \"{}\" use {{ {} }}\n",
                pkg,
                names.join(", ")
            ));
        } else if let Some(ns) = spec.strip_prefix("* as ") {
            let alias = ns.trim();
            self.external_idents.insert(alias.to_string());
            self.ident_map.insert(alias.to_string(), alias.to_string());
            self.out
                .push_str(&format!("from typescript \"{}\" as {}\n", pkg, alias));
        } else {
            // Default import
            let alias = spec.split(',').next().unwrap_or(spec).trim();
            self.external_idents.insert(alias.to_string());
            self.ident_map.insert(alias.to_string(), alias.to_string());
            self.out.push_str(&format!(
                "from typescript \"{}\" use default as {}\n",
                pkg, alias
            ));
        }
    }

    fn emit_interface(&mut self, rest: &str, is_public: bool, _line: usize) -> Option<usize> {
        let open = rest.find('{')?;
        let close = find_matching_delim(rest, open, b'{', b'}')?;
        let header = rest["interface".len()..open].trim();
        let (raw_name, type_params, extends_raw, _) = parse_ts_type_header(header)?;
        let clarity_name = to_clarity_type_name(raw_name);
        self.ident_map
            .insert(raw_name.to_string(), clarity_name.clone());
        self.known_records.insert(clarity_name.clone());
        if is_public {
            self.exported_symbols.push(clarity_name.clone());
        }

        let mut field_type_map = self.ident_map.clone();
        for (tp, _) in &type_params {
            field_type_map.insert(tp.clone(), tp.clone());
        }
        let body = &rest[open + 1..close];
        let mut fields = Vec::new();
        for raw_field in split_interface_fields(body) {
            let f = raw_field.trim().trim_end_matches([';', ',']).trim();
            if f.is_empty() {
                continue;
            }
            let (is_readonly, f) = if let Some(after_ro) = f.strip_prefix("readonly ") {
                (true, after_ro.trim())
            } else {
                (false, f)
            };
            // Interface method signature: `listInvoices(query: InvoiceQuery): Promise<ProviderInvoice[]>`
            if let Some(lp) = f.find('(')
                && let Some(rp) = find_matching_delim(f, lp, b'(', b')')
                && !f[..lp].contains(':')
            {
                let mname_raw = f[..lp].trim().trim_end_matches('?');
                let mname_clean = mname_raw.split('<').next().unwrap_or(mname_raw).trim();
                let mtype_params = extract_ts_generic_params(mname_raw);
                let mut method_type_map = field_type_map.clone();
                for (tp, _) in &mtype_params {
                    method_type_map.insert(tp.clone(), tp.clone());
                }
                let mgenerics = format_clarity_action_generics(&mtype_params, &method_type_map);
                if !mname_clean.is_empty()
                    && mname_clean
                        .chars()
                        .all(|c| c.is_ascii_alphanumeric() || c == '_')
                {
                    let (params_clarity, _) =
                        self.translate_params_with_map(&f[lp + 1..rp], &method_type_map);
                    let params_inline: Vec<String> = params_clarity
                        .iter()
                        .map(|(k, ty)| format!("{}: {}", k, ty))
                        .collect();
                    let ret_raw = f[rp + 1..].trim().strip_prefix(':').map(str::trim);
                    let ret_clause = ret_raw
                        .map(|r| {
                            let is_promise = r.starts_with("Promise<") && r.ends_with('>');
                            let mapped = map_ts_return_type(r, is_promise, false, &method_type_map);
                            if is_promise && mapped.is_empty() {
                                " returns Nothing".to_string()
                            } else {
                                mapped
                            }
                        })
                        .unwrap_or_default();
                    let is_async = ret_raw.is_some_and(|r| r.starts_with("Promise<"));
                    let async_kw = if is_async { "async " } else { "" };
                    fields.push(format!(
                        "    {}function {}{}({}){}",
                        async_kw,
                        to_clarity_ts_member_name(mname_clean),
                        mgenerics,
                        params_inline.join(", "),
                        ret_clause
                    ));
                    continue;
                }
            }
            if let Some((fname_raw, ftype_raw)) = split_colon_top_level(f) {
                let optional = fname_raw.trim().ends_with('?');
                let fname = to_clarity_ts_member_name(fname_raw.trim().trim_end_matches('?'));
                let mut ftype = map_ts_type(ftype_raw.trim(), &field_type_map);
                if optional {
                    ftype = format_optional_type(&ftype);
                }
                let ro_kw = if is_readonly { "readonly " } else { "" };
                fields.push(format!("    {}{}: {}", ro_kw, fname, ftype));
            }
        }

        if !self.out.is_empty() && !self.out.ends_with("\n\n") {
            self.out.push('\n');
        }
        let vis = if is_public { "public " } else { "" };
        let gp = format_clarity_decl_generics(&type_params, &field_type_map);
        let ext_str = if extends_raw.is_empty() {
            String::new()
        } else {
            let bases: Vec<String> = extends_raw
                .into_iter()
                .map(|b| map_ts_type(b, &field_type_map))
                .collect();
            format!(" extending {}", bases.join(", "))
        };
        self.out.push_str(&format!(
            "{}record {}{}{} {{\n",
            vis, clarity_name, gp, ext_str
        ));
        for field in fields {
            self.out.push_str(&field);
            self.out.push('\n');
        }
        self.out.push_str("}\n\n");
        Some(close + 1)
    }

    fn emit_type_decl(&mut self, decl: &str, is_public: bool, line: usize) {
        let s = decl.trim().trim_end_matches(';').trim();
        let rest = s.strip_prefix("type").unwrap_or(s).trim();
        let Some((lhs, rhs)) = rest.split_once('=') else {
            self.warnings
                .push((line, format!("Could not parse type declaration: {}", truncate_snippet(s))));
            self.out
                .push_str(&format!("// TODO(clarity-migrate): {}\n\n", s));
            return;
        };

        let raw_name = lhs.trim().split('<').next().unwrap_or(lhs.trim()).trim();
        let type_params = extract_ts_generic_params(lhs.trim());
        let clarity_name = to_clarity_type_name(raw_name);
        self.ident_map
            .insert(raw_name.to_string(), clarity_name.clone());
        if is_public {
            self.exported_symbols.push(clarity_name.clone());
        }
        let mut type_map = self.ident_map.clone();
        for (tp, _) in &type_params {
            type_map.insert(tp.clone(), tp.clone());
        }
        let gp = format_clarity_decl_generics(&type_params, &type_map);

        let rhs = rhs.trim();
        let vis = if is_public { "public " } else { "" };
        if !self.out.is_empty() && !self.out.ends_with("\n\n") {
            self.out.push('\n');
        }

        // 1. Discriminated union or string literal union -> `choice`
        let variants_raw: Vec<&str> = split_top_level(rhs, '|', true)
            .into_iter()
            .map(str::trim)
            .filter(|v| !v.is_empty())
            .collect();

        if variants_raw.len() >= 2 {
            // Check string literal union: `"a" | "b"`
            if variants_raw
                .iter()
                .all(|v| (v.starts_with('"') && v.ends_with('"')) || (v.starts_with('\'') && v.ends_with('\'')))
            {
                let variants: Vec<(String, Vec<(String, String)>)> = variants_raw
                    .into_iter()
                    .map(|v| (to_clarity_variant_name(&unquote_js(v)), Vec::new()))
                    .collect();
                self.out
                    .push_str(&format_choice_decl(vis, &clarity_name, &gp, &variants));
                return;
            }

            // Check discriminated object union: `{ kind: "none" } | { kind: "percentage"; percent: number }`
            if variants_raw
                .iter()
                .all(|v| v.starts_with('{') && v.ends_with('}'))
            {
                let mut parsed_variants = Vec::new();
                let mut all_discriminated = true;
                for v in &variants_raw {
                    let inner = &v[1..v.len() - 1];
                    let mut tag: Option<String> = None;
                    let mut payload = Vec::new();
                    for raw_f in split_interface_fields(inner) {
                        let f = raw_f.trim().trim_end_matches([';', ',']).trim();
                        if f.is_empty() {
                            continue;
                        }
                        if let Some((k, ty)) = split_colon_top_level(f) {
                            let k = k.trim().trim_end_matches('?');
                            let ty = ty.trim();
                            if matches!(k, "kind" | "type" | "tag" | "_tag")
                                && ((ty.starts_with('"') && ty.ends_with('"'))
                                    || (ty.starts_with('\'') && ty.ends_with('\'')))
                            {
                                tag = Some(to_clarity_variant_name(&unquote_js(ty)));
                            } else {
                                payload.push((
                                    to_clarity_ts_member_name(k),
                                    map_ts_type(ty, &type_map),
                                ));
                            }
                        }
                    }
                    if let Some(t) = tag {
                        parsed_variants.push((t, payload));
                    } else {
                        all_discriminated = false;
                        break;
                    }
                }
                if all_discriminated && !parsed_variants.is_empty() {
                    self.out
                        .push_str(&format_choice_decl(vis, &clarity_name, &gp, &parsed_variants));
                    return;
                }
            }
        }

        // 2. Object type literal -> `record`
        if rhs.starts_with('{') && rhs.ends_with('}') {
            self.known_records.insert(clarity_name.clone());
            self.out
                .push_str(&format!("{}record {}{} {{\n", vis, clarity_name, gp));
            for raw_f in split_interface_fields(&rhs[1..rhs.len() - 1]) {
                let f = raw_f.trim().trim_end_matches([';', ',']).trim();
                if f.is_empty() {
                    continue;
                }
                let (is_readonly, f) = if let Some(after_ro) = f.strip_prefix("readonly ") {
                    (true, after_ro.trim())
                } else {
                    (false, f)
                };
                if let Some((k, ty)) = split_colon_top_level(f) {
                    let opt = k.trim().ends_with('?');
                    let fname = to_clarity_ts_member_name(k.trim().trim_end_matches('?'));
                    let mut fty = map_ts_type(ty.trim(), &type_map);
                    if opt {
                        fty = format_optional_type(&fty);
                    }
                    let ro_kw = if is_readonly { "readonly " } else { "" };
                    self.out.push_str(&format!("    {}{}: {}\n", ro_kw, fname, fty));
                }
            }
            self.out.push_str("}\n\n");
            return;
        }

        // 3. Plain type alias (including generic & template literal types)
        let mapped = map_ts_type(rhs, &type_map);
        self.out
            .push_str(&format!("{}type {}{} = {}\n\n", vis, clarity_name, gp, mapped));
    }

    fn emit_enum(&mut self, rest: &str, is_public: bool, _line: usize) -> Option<usize> {
        let open = rest.find('{')?;
        let close = find_matching_delim(rest, open, b'{', b'}')?;
        let raw_name = rest["enum".len()..open].trim();
        let clarity_name = to_clarity_type_name(raw_name);
        self.ident_map
            .insert(raw_name.to_string(), clarity_name.clone());
        if is_public {
            self.exported_symbols.push(clarity_name.clone());
        }

        let vis = if is_public { "public " } else { "" };
        if !self.out.is_empty() && !self.out.ends_with("\n\n") {
            self.out.push('\n');
        }
        let variants: Vec<(String, Vec<(String, String)>)> = rest[open + 1..close]
            .split(',')
            .filter_map(|item| {
                let trimmed = item.trim();
                if trimmed.is_empty() {
                    return None;
                }
                let vname = trimmed.split('=').next().unwrap_or(trimmed).trim();
                Some((to_clarity_variant_name(vname), Vec::new()))
            })
            .collect();
        self.out
            .push_str(&format_choice_decl(vis, &clarity_name, "", &variants));
        Some(close + 1)
    }

    fn emit_class(
        &mut self,
        rest: &str,
        is_public: bool,
        decorators: &[String],
        line: usize,
    ) -> Option<usize> {
        let open = rest.find('{')?;
        let close = find_matching_delim(rest, open, b'{', b'}')?;
        let header = rest["class".len()..open].trim();
        let (raw_name, type_params, extends_raw, implements_raw) = parse_ts_type_header(header)?;
        let clarity_name = to_clarity_type_name(raw_name);
        self.ident_map
            .insert(raw_name.to_string(), clarity_name.clone());
        if is_public {
            self.exported_symbols.push(clarity_name.clone());
        }

        let mut class_type_map = self.ident_map.clone();
        for (tp, _) in &type_params {
            class_type_map.insert(tp.clone(), tp.clone());
        }

        if !self.out.is_empty() && !self.out.ends_with("\n\n") {
            self.out.push('\n');
        }
        for dec in decorators {
            self.out.push_str(&format!("marked with {}\n", dec));
        }
        let vis = if is_public { "public " } else { "" };
        let gp = format_clarity_decl_generics(&type_params, &class_type_map);
        let ext_str = if extends_raw.is_empty() {
            String::new()
        } else {
            let bases: Vec<String> = extends_raw
                .into_iter()
                .map(|b| map_ts_type(b, &class_type_map))
                .collect();
            format!(" extending {}", bases.join(", "))
        };
        let impl_str = if implements_raw.is_empty() {
            String::new()
        } else {
            let ifaces: Vec<String> = implements_raw
                .into_iter()
                .map(|i| map_ts_type(i, &class_type_map))
                .collect();
            format!(" implementing {}", ifaces.join(", "))
        };
        self.out.push_str(&format!(
            "{}class {}{}{}{} {{\n",
            vis, clarity_name, gp, ext_str, impl_str
        ));

        let body = &rest[open + 1..close];
        let mut pos = 0usize;
        let bbytes = body.as_bytes();
        let mut member_decs: Vec<String> = Vec::new();
        while pos < bbytes.len() {
            while pos < bbytes.len() && (bbytes[pos].is_ascii_whitespace() || bbytes[pos] == b';')
            {
                pos += 1;
            }
            if pos >= bbytes.len() {
                break;
            }
            let mrest = &body[pos..];
            if mrest.starts_with('@') {
                let (dec, consumed) = parse_ts_decorator(mrest);
                member_decs.push(dec);
                pos += consumed;
                continue;
            }
            // Parse visibility / static / readonly / override modifiers so reviewers
            // can distinguish private/protected internals from public class API.
            let mut stripped = mrest;
            let mut member_vis: Option<&'static str> = None;
            let mut is_static = false;
            let mut is_readonly = false;
            loop {
                if let Some(n) = stripped.strip_prefix("private ") {
                    member_vis = Some("private ");
                    stripped = n.trim_start();
                } else if let Some(n) = stripped.strip_prefix("protected ") {
                    member_vis = Some("protected ");
                    stripped = n.trim_start();
                } else if let Some(n) = stripped.strip_prefix("public ") {
                    member_vis = Some("public ");
                    stripped = n.trim_start();
                } else if let Some(n) = stripped.strip_prefix("static ") {
                    is_static = true;
                    stripped = n.trim_start();
                } else if let Some(n) = stripped.strip_prefix("readonly ") {
                    is_readonly = true;
                    stripped = n.trim_start();
                } else if let Some(n) = stripped
                    .strip_prefix("override ")
                    .or_else(|| stripped.strip_prefix("abstract "))
                {
                    stripped = n.trim_start();
                } else {
                    break;
                }
            }
            let mod_offset = mrest.len() - stripped.len();

            if stripped.starts_with("constructor") {
                if let Some(lp) = stripped.find('(')
                    && let Some(rp) = find_matching_delim(stripped, lp, b'(', b')')
                    && let Some(lb) = stripped[rp + 1..].find('{')
                    && let Some(rb) = find_matching_delim(stripped, rp + 1 + lb, b'{', b'}')
                {
                    let params_str = &stripped[lp + 1..rp];
                    let mut ctor_map = class_type_map.clone();
                    for p in split_top_level(params_str, ',', true) {
                        let mut p = p.trim();
                        if p.is_empty() {
                            continue;
                        }
                        // Preserve leading parameter decorators such as `@Inject(jwtConfig.KEY)`
                        let mut p_decs = Vec::new();
                        while p.starts_with('@') {
                            let (dec, consumed) = parse_ts_decorator(p);
                            p_decs.push(dec);
                            p = p[consumed..].trim_start();
                        }
                        let cleaned_p = p
                            .replace("private ", "")
                            .replace("public ", "")
                            .replace("protected ", "")
                            .replace("readonly ", "");
                        let (p_no_def, def_opt) = if let Some(eq) = find_plain_assignment(&cleaned_p) {
                            (
                                cleaned_p[..eq].trim(),
                                Some(self.translate_expr(
                                    cleaned_p[eq + 1..].trim(),
                                    &ctor_map,
                                    None,
                                )),
                            )
                        } else {
                            (cleaned_p.as_str(), None)
                        };
                        let using_clause: String = p_decs
                            .iter()
                            .map(|d| format!(" using {}", d))
                            .collect();
                        let def_clause = def_opt
                            .map(|d| format!(" (default {})", d))
                            .unwrap_or_default();
                        if let Some((pname, pty)) = split_colon_top_level(p_no_def) {
                            let raw_pname = pname.trim().trim_end_matches('?');
                            let opt = pname.trim().ends_with('?');
                            let cname = to_clarity_value_name(raw_pname);
                            let mut cty = map_ts_type(pty.trim(), &class_type_map);
                            if opt {
                                cty = format_optional_type(&cty);
                            }
                            ctor_map.insert(raw_pname.to_string(), cname.clone());
                            self.out.push_str(&format!(
                                "    needs {}: {}{}{}\n",
                                cname, cty, using_clause, def_clause
                            ));
                        } else if !p_no_def.is_empty() {
                            let raw_pname = p_no_def.trim().trim_end_matches('?');
                            let cname = to_clarity_value_name(raw_pname);
                            ctor_map.insert(raw_pname.to_string(), cname.clone());
                            self.out.push_str(&format!(
                                "    needs {}{}{}\n",
                                cname, using_clause, def_clause
                            ));
                        }
                    }
                    // Preserve any non-empty constructor body inside `on create { ... }`
                    let ctor_body = stripped[rp + 1 + lb + 1..rb].trim();
                    if !ctor_body.is_empty() {
                        let translated_ctor = self.translate_block(
                            ctor_body,
                            &mut ctor_map,
                            false,
                            false,
                            None,
                            line,
                        );
                        if !translated_ctor.trim().is_empty() {
                            self.out.push_str("\n    on create {\n");
                            self.out.push_str(&indent_lines(&translated_ctor, 8));
                            self.out.push_str("    }\n");
                        }
                    }
                    member_decs.clear();
                    pos += mod_offset + rb + 1;
                    continue;
                }
            }

            // Method or getter/setter: `[async] [get|set] name[<T>](params)[: Ret] { ... }`
            if let Some((raw_mname, is_async, lp)) = parse_ts_method_head(stripped) {
                let first_semi_or_nl = stripped.find([';', '\n']).unwrap_or(stripped.len());
                let eq_before_lp = stripped[..lp].contains('=');
                if !eq_before_lp
                    && lp < first_semi_or_nl
                    && let Some(rp) = find_matching_delim(stripped, lp, b'(', b')')
                    && let Some(lb_rel) = find_fn_body_brace(&stripped[rp + 1..])
                    && let Some(rb) = find_matching_delim(stripped, rp + 1 + lb_rel, b'{', b'}')
                {
                    let mname = to_clarity_action_name(raw_mname);
                    let mtype_params = extract_ts_generic_params(&stripped[..lp]);
                    let mut method_type_map = class_type_map.clone();
                    for (tp, _) in &mtype_params {
                        method_type_map.insert(tp.clone(), tp.clone());
                    }
                    let mgenerics = format_clarity_action_generics(&mtype_params, &method_type_map);
                    let params_raw = &stripped[lp + 1..rp];
                    let ret_raw = stripped[rp + 1..rp + 1 + lb_rel]
                        .trim()
                        .strip_prefix(':')
                        .map(str::trim);
                    let mbody = &stripped[rp + 1 + lb_rel + 1..rb];
                    let decs = std::mem::take(&mut member_decs);
                    if !self.out.ends_with("{\n") && !self.out.ends_with("\n\n") {
                        self.out.push('\n');
                    }
                    for dec in &decs {
                        self.out.push_str(&format!("    handling {}\n", dec));
                    }
                    let vis_kw = member_vis.unwrap_or("public ");
                    let static_kw = if is_static { "static " } else { "" };
                    let async_kw = if is_async { "async " } else { "" };
                    let (params_clarity, mut local_map) =
                        self.translate_params_with_map(params_raw, &method_type_map);
                    let ret_clause = ret_raw
                        .map(|r| map_ts_return_type(r, is_async, false, &method_type_map))
                        .unwrap_or_default();
                    let sig = format_action_signature(
                        &format!("{}{}{}function ", vis_kw, static_kw, async_kw),
                        &mname,
                        &mgenerics,
                        &params_clarity,
                        &ret_clause,
                    );
                    let translated_body =
                        self.translate_block(mbody, &mut local_map, false, false, None, line);
                    self.out.push_str(&format_action_decl(
                        &sig,
                        &translated_body,
                        ret_clause.is_empty(),
                        4,
                    ));
                    pos += mod_offset + rb + 1;
                    continue;
                }
            }

            // Class field property: `name?: Type = init;` (including inline object types `{ ... }`)
            let field_decs = std::mem::take(&mut member_decs);
            let end = find_stmt_end(stripped).max(1);
            let field_stmt = stripped[..end].trim().trim_end_matches(';').trim();
            let f_vis = match member_vis {
                Some("private ") => "private ",
                Some("protected ") => "protected ",
                _ => "",
            };
            let f_static = if is_static { "static " } else { "" };
            let f_ro = if is_readonly { "readonly " } else { "" };
            let f_prefix = format!("{}{}{}field", f_vis, f_static, f_ro);
            if !field_stmt.is_empty() {
                if let Some(eq) = find_plain_assignment(field_stmt) {
                    let lhs = field_stmt[..eq].trim();
                    let rhs = field_stmt[eq + 1..].trim();
                    let val = self.translate_expr(rhs, &class_type_map, None);
                    if let Some((fn_raw, ft_raw)) = split_colon_top_level(lhs) {
                        for dec in &field_decs {
                            self.out.push_str(&format!("    marked with {}\n", dec));
                        }
                        let opt = fn_raw.trim().ends_with('?');
                        let fname = to_clarity_ts_member_name(fn_raw.trim().trim_end_matches(['?', '!']));
                        let mut fty = map_ts_type(ft_raw.trim(), &class_type_map);
                        if opt {
                            fty = format_optional_type(&fty);
                        }
                        self.out
                            .push_str(&format!("    {} {}: {} = {}\n", f_prefix, fname, fty, val));
                    } else if !lhs.contains('(') && !lhs.contains('{') {
                        for dec in &field_decs {
                            self.out.push_str(&format!("    marked with {}\n", dec));
                        }
                        let fname = to_clarity_ts_member_name(lhs.trim_end_matches(['?', '!']));
                        self.out
                            .push_str(&format!("    {} {} = {}\n", f_prefix, fname, val));
                    }
                } else if let Some((fn_raw, ft_raw)) = split_colon_top_level(field_stmt)
                    && !fn_raw.contains('(')
                    && !fn_raw.contains('{')
                {
                    for dec in &field_decs {
                        self.out.push_str(&format!("    marked with {}\n", dec));
                    }
                    let opt = fn_raw.trim().ends_with('?');
                    let fname = to_clarity_ts_member_name(fn_raw.trim().trim_end_matches(['?', '!']));
                    let mut fty = map_ts_type(ft_raw.trim(), &class_type_map);
                    if opt {
                        fty = format_optional_type(&fty);
                    }
                    self.out
                        .push_str(&format!("    {} {}: {}\n", f_prefix, fname, fty));
                }
            }
            pos += mod_offset + end;
        }

        self.out.push_str("}\n\n");
        Some(close + 1)
    }

    fn emit_function(&mut self, rest: &str, is_public: bool, line: usize) -> Option<usize> {
        let mut cursor = rest;
        let is_async = if starts_with_keyword(cursor, "async") {
            cursor = cursor["async".len()..].trim_start();
            true
        } else {
            false
        };
        cursor = cursor.strip_prefix("function")?.trim_start();
        let is_generator = if let Some(after_star) = cursor.strip_prefix('*') {
            cursor = after_star.trim_start();
            true
        } else {
            false
        };

        let (raw_name, lp) = find_ts_fn_name_and_lparen(cursor)?;
        let type_params = extract_ts_generic_params(&cursor[..lp]);
        let rp = find_matching_delim(cursor, lp, b'(', b')')?;
        let lb_rel = find_fn_body_brace(&cursor[rp + 1..])?;
        let lb = rp + 1 + lb_rel;
        let rb = find_matching_delim(cursor, lb, b'{', b'}')?;

        let params_raw = &cursor[lp + 1..rp];
        let ret_raw = cursor[rp + 1..lb]
            .trim()
            .strip_prefix(':')
            .map(str::trim);
        let body = &cursor[lb + 1..rb];

        let consumed = (rest.len() - cursor.len()) + rb + 1;
        self.write_action_with_generics(
            raw_name,
            &type_params,
            params_raw,
            ret_raw,
            body,
            is_public,
            is_async,
            is_generator,
            line,
        );
        Some(consumed)
    }

    fn try_emit_arrow_function(
        &mut self,
        rest: &str,
        is_public: bool,
        line: usize,
    ) -> Option<usize> {
        let after_kw = rest
            .strip_prefix("const ")
            .or_else(|| rest.strip_prefix("let "))?
            .trim_start();
        let eq = find_plain_assignment(after_kw)?;
        let raw_name = after_kw[..eq]
            .trim()
            .split(':')
            .next()?
            .trim();
        let rhs = after_kw[eq + 1..].trim_start();
        let (is_async, rhs_after_async) = if starts_with_keyword(rhs, "async") {
            (true, rhs["async".len()..].trim_start())
        } else {
            (false, rhs)
        };
        // Support both `(a, b) => ...` and single-param `x => ...`
        let (params_raw, ret_raw, after_arrow) = if rhs_after_async.starts_with('(') {
            let rp = find_matching_delim(rhs_after_async, 0, b'(', b')')?;
            let after_rp = rhs_after_async[rp + 1..].trim_start();
            let arrow = after_rp.find("=>")?;
            let ret = after_rp[..arrow]
                .trim()
                .strip_prefix(':')
                .map(str::trim);
            (
                &rhs_after_async[1..rp],
                ret,
                after_rp[arrow + 2..].trim_start(),
            )
        } else if let Some(arrow) = find_top_level(rhs_after_async, "=>") {
            let single_p = rhs_after_async[..arrow].trim();
            if single_p.is_empty()
                || !single_p
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || c == '_')
            {
                return None;
            }
            (single_p, None, rhs_after_async[arrow + 2..].trim_start())
        } else {
            return None;
        };

        if after_arrow.starts_with('{') {
            let rb = find_matching_delim(after_arrow, 0, b'{', b'}')?;
            let body = &after_arrow[1..rb];
            let consumed = (rest.len() - after_arrow.len()) + rb + 1;
            self.write_action(
                raw_name,
                params_raw,
                ret_raw,
                body,
                is_public,
                is_async,
                false,
                line,
            );
            Some(consumed)
        } else {
            let end = find_stmt_end(after_arrow);
            let expr = after_arrow[..end].trim().trim_end_matches(';').trim();
            let body = format!("return {};", expr);
            let consumed = (rest.len() - after_arrow.len()) + end;
            self.write_action(
                raw_name,
                params_raw,
                ret_raw,
                &body,
                is_public,
                is_async,
                false,
                line,
            );
            Some(consumed)
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn write_action(
        &mut self,
        raw_name: &str,
        params_raw: &str,
        ret_raw: Option<&str>,
        body: &str,
        is_public: bool,
        is_async: bool,
        is_generator: bool,
        line: usize,
    ) {
        self.write_action_with_generics(
            raw_name,
            &[],
            params_raw,
            ret_raw,
            body,
            is_public,
            is_async,
            is_generator,
            line,
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn write_action_with_generics(
        &mut self,
        raw_name: &str,
        type_params: &[(String, Option<String>)],
        params_raw: &str,
        ret_raw: Option<&str>,
        body: &str,
        is_public: bool,
        is_async: bool,
        is_generator: bool,
        line: usize,
    ) {
        let clarity_name = to_clarity_action_name(raw_name);
        if clarity_name == "main" {
            self.has_main = true;
        }
        self.ident_map
            .insert(raw_name.to_string(), clarity_name.clone());
        if is_public {
            self.exported_symbols.push(clarity_name.clone());
        }

        let mut sig_ident_map = self.ident_map.clone();
        for (tp, _) in type_params {
            sig_ident_map.insert(tp.clone(), tp.clone());
        }
        let (params_clarity, mut local_map) = self.translate_params_with_map(params_raw, &sig_ident_map);
        let ret_clause = ret_raw
            .map(|r| map_ts_return_type(r, is_async, is_generator, &sig_ident_map))
            .unwrap_or_default();
        let ret_record_hint = ret_raw.map(|r| map_ts_type(r, &sig_ident_map)).and_then(|t| {
            let base = t
                .split(" of ")
                .next()
                .unwrap_or(&t)
                .split('<')
                .next()
                .unwrap_or(&t)
                .trim()
                .to_string();
            if self.known_records.contains(&base) {
                Some(base)
            } else {
                None
            }
        });

        let vis = if is_public { "public " } else { "" };
        let prefix = if is_generator {
            "stream function "
        } else if is_async {
            "async function "
        } else {
            "function "
        };
        let gp = format_clarity_action_generics(type_params, &sig_ident_map);

        if !self.out.is_empty() && !self.out.ends_with("\n\n") {
            self.out.push('\n');
        }
        let sig = format_action_signature(
            &format!("{}{}", vis, prefix),
            &clarity_name,
            &gp,
            &params_clarity,
            &ret_clause,
        );
        let translated = self.translate_block(
            body,
            &mut local_map,
            is_generator,
            false,
            ret_record_hint.as_deref(),
            line,
        );
        self.out.push_str(&format_action_decl(
            &sig,
            &translated,
            ret_clause.is_empty() && !is_generator,
            0,
        ));
        self.out.push('\n');
    }

    fn translate_params_with_map(
        &self,
        params_raw: &str,
        base_map: &HashMap<String, String>,
    ) -> (Vec<(String, String)>, HashMap<String, String>) {
        let mut local_map = base_map.clone();
        let mut params = Vec::new();
        for p in split_top_level(params_raw, ',', true) {
            let mut p = p.trim();
            if p.is_empty() {
                continue;
            }
            // Preserve leading NestJS/TS parameter decorators like `@Param('id', ParseIntPipe)` or `@Body()`
            let mut param_decs = Vec::new();
            while p.starts_with('@') {
                let (dec, consumed) = parse_ts_decorator(p);
                param_decs.push(dec);
                p = p[consumed..].trim_start();
            }
            // Strip parameter modifiers (`readonly`, `private`, `public`, `protected`)
            for kw in ["readonly ", "private ", "public ", "protected "] {
                if let Some(rest) = p.strip_prefix(kw) {
                    p = rest.trim_start();
                }
            }
            if p.is_empty() {
                continue;
            }
            // Preserve default value `= ...`
            let (p_no_default, default_opt) = if let Some(eq) = find_plain_assignment(p) {
                (
                    p[..eq].trim(),
                    Some(self.translate_expr(p[eq + 1..].trim(), base_map, None)),
                )
            } else {
                (p, None)
            };
            let mut suffix = String::new();
            if !param_decs.is_empty() {
                suffix.push_str(&format!(" (from {})", param_decs.join(", ")));
            }
            if let Some(def) = default_opt {
                suffix.push_str(&format!(" (default {})", def));
            }
            // Destructured object parameter: `{ id, name }: Props`
            if p_no_default.starts_with('{')
                && let Some(rb) = find_matching_delim(p_no_default, 0, b'{', b'}')
            {
                let inner = &p_no_default[1..rb];
                let ty_raw = p_no_default[rb + 1..]
                    .trim()
                    .strip_prefix(':')
                    .map(str::trim)
                    .unwrap_or("Any");
                let mut names = Vec::new();
                for field in split_top_level(inner, ',', false) {
                    let f = field.trim();
                    if f.is_empty() {
                        continue;
                    }
                    let (lhs_f, fdef_opt) = if let Some(feq) = find_plain_assignment(f) {
                        (
                            f[..feq].trim(),
                            Some(self.translate_expr(f[feq + 1..].trim(), base_map, None)),
                        )
                    } else {
                        (f, None)
                    };
                    let raw_bind = lhs_f.split(':').last().unwrap_or(lhs_f).trim().trim_start_matches("...");
                    let cname = to_clarity_value_name(raw_bind);
                    local_map.insert(raw_bind.to_string(), cname.clone());
                    let entry = if let Some(fdef) = fdef_opt {
                        format!("{} = {}", cname, fdef)
                    } else {
                        cname
                    };
                    names.push(entry);
                }
                let param_label = format!("{{ {} }}", names.join(", "));
                params.push((
                    param_label,
                    format!("{}{}", map_ts_type(ty_raw, base_map), suffix),
                ));
                continue;
            }
            if let Some((pname_raw, pty_raw)) = split_colon_top_level(p_no_default) {
                let raw_id = pname_raw.trim().trim_end_matches('?').trim_start_matches("...");
                let opt = pname_raw.trim().ends_with('?');
                let cname = to_clarity_value_name(raw_id);
                let mut cty = map_ts_type(pty_raw.trim(), base_map);
                if opt {
                    cty = format_optional_type(&cty);
                }
                cty.push_str(&suffix);
                local_map.insert(raw_id.to_string(), cname.clone());
                params.push((cname, cty));
            } else {
                let raw_id = p_no_default.trim().trim_end_matches('?');
                let cname = to_clarity_value_name(raw_id);
                local_map.insert(raw_id.to_string(), cname.clone());
                params.push((cname, format!("Text{}", suffix)));
            }
        }
        (params, local_map)
    }

    fn translate_block(
        &mut self,
        body: &str,
        local_map: &mut HashMap<String, String>,
        is_generator: bool,
        is_fallible: bool,
        ret_record_hint: Option<&str>,
        base_line: usize,
    ) -> String {
        let mutated = detect_mutated_vars(body);
        let stmts = split_block_statements(body);
        let mut out = String::new();

        for stmt in stmts {
            let s = stmt.trim();
            if s.is_empty() {
                continue;
            }

            // `const` / `let` / `var`
            if let Some(rest) = s
                .strip_prefix("const ")
                .or_else(|| s.strip_prefix("let "))
                .or_else(|| s.strip_prefix("var "))
            {
                if let Some(eq) = find_plain_assignment(rest) {
                    let lhs = rest[..eq].trim();
                    let rhs = rest[eq + 1..].trim();

                    // Object destructuring: `const { id, name: userName, role = "user" } = user`
                    if lhs.starts_with('{') && lhs.ends_with('}') {
                        let expr = self.translate_expr(rhs, local_map, None);
                        let inner = &lhs[1..lhs.len() - 1];
                        let mut fields = Vec::new();
                        for part in split_top_level(inner, ',', false) {
                            let p = part.trim();
                            if p.is_empty() {
                                continue;
                            }
                            let (lhs_p, default_opt) = if let Some(deq) = find_plain_assignment(p) {
                                (p[..deq].trim(), Some(self.translate_expr(p[deq + 1..].trim(), local_map, None)))
                            } else {
                                (p, None)
                            };
                            let (orig_key, raw_bind) = if let Some((k, alias)) = split_colon_top_level(lhs_p) {
                                (Some(to_clarity_value_name(k.trim())), alias.trim())
                            } else {
                                (None, lhs_p.trim_start_matches("...").trim())
                            };
                            let cname = to_clarity_value_name(raw_bind);
                            local_map.insert(raw_bind.to_string(), cname.clone());
                            let mut entry = if let Some(k) = orig_key {
                                format!("{}: {}", k, cname)
                            } else {
                                cname
                            };
                            if let Some(def) = default_opt {
                                entry.push_str(&format!(" or default {}", def));
                            }
                            fields.push(entry);
                        }
                        out.push_str(&format!("let {{ {} }} = {}\n", fields.join(", "), expr));
                        continue;
                    }

                    // Array destructuring: `const [first, second] = pair`
                    if lhs.starts_with('[') && lhs.ends_with(']') {
                        let expr = self.translate_expr(rhs, local_map, None);
                        let inner = &lhs[1..lhs.len() - 1];
                        let mut vars = Vec::new();
                        for part in split_top_level(inner, ',', false) {
                            let p = part.trim();
                            if p.is_empty() {
                                vars.push("_".to_string());
                                continue;
                            }
                            let raw_bind = p.split('=').next().unwrap_or(p).trim().trim_start_matches("...").trim();
                            let cname = to_clarity_value_name(raw_bind);
                            if raw_bind != "_" {
                                local_map.insert(raw_bind.to_string(), cname.clone());
                            }
                            vars.push(cname);
                        }
                        out.push_str(&format!("let [{}] = {}\n", vars.join(", "), expr));
                        continue;
                    }

                    let (raw_var, ty_ann) = if let Some((v, t)) = split_colon_top_level(lhs) {
                        (v.trim(), Some(map_ts_type(t.trim(), local_map)))
                    } else {
                        (lhs, None)
                    };
                    let cname = to_clarity_ts_value_name(raw_var);
                    let is_mut = mutated.contains(raw_var);
                    let rec_hint = ty_ann
                        .as_deref()
                        .filter(|t| self.known_records.contains(*t));
                    let expr = self.translate_expr(rhs, local_map, rec_hint);
                    local_map.insert(raw_var.to_string(), cname.clone());
                    let mut_kw = if is_mut { "variable " } else { "let " };
                    let redundant_ty = ty_ann.as_deref().is_some_and(|ty| {
                        expr.starts_with(&format!("{} {{", ty))
                            || (ty == "Integer" && expr.bytes().all(|b| b.is_ascii_digit() || b == b'_'))
                            || (ty == "Boolean" && matches!(expr.as_str(), "true" | "false"))
                            || (ty == "Text" && expr.starts_with('"') && expr.ends_with('"'))
                    });
                    if let Some(ty) = ty_ann
                        && !redundant_ty
                    {
                        out.push_str(&format!("{}{}: {} = {}\n", mut_kw, cname, ty, expr));
                    } else {
                        out.push_str(&format!("{}{} = {}\n", mut_kw, cname, expr));
                    }
                    continue;
                } else if let Some((v, t)) = split_colon_top_level(rest) {
                    // Uninitialized typed variable declaration: `let repo: Mocked<Repo>;`
                    let raw_var = v.trim().trim_end_matches('!');
                    let ty = map_ts_type(t.trim(), local_map);
                    let cname = to_clarity_ts_value_name(raw_var);
                    local_map.insert(raw_var.to_string(), cname.clone());
                    out.push_str(&format!("variable {}: {}\n", cname, ty));
                    continue;
                } else if rest
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || c == '_')
                {
                    let cname = to_clarity_ts_value_name(rest);
                    local_map.insert(rest.to_string(), cname.clone());
                    out.push_str(&format!("variable {}\n", cname));
                    continue;
                }
            }

            // `if (...) { ... } [else ...]`
            if starts_with_keyword(s, "if") {
                if let Some(translated) =
                    self.translate_if_chain(s, local_map, is_generator, is_fallible, ret_record_hint, base_line)
                {
                    out.push_str(&translated);
                    continue;
                }
            }

            // `for (...) { ... }` or `for await (...) { ... }`
            if starts_with_keyword(s, "for") {
                if let Some(translated) =
                    self.translate_for_loop(s, local_map, is_generator, is_fallible, ret_record_hint, base_line)
                {
                    out.push_str(&translated);
                    continue;
                }
            }

            // `while (...) { ... }`
            if starts_with_keyword(s, "while") {
                if let Some(lp) = s.find('(')
                    && let Some(rp) = find_matching_delim(s, lp, b'(', b')')
                    && let Some(lb_rel) = s[rp + 1..].find('{')
                    && let Some(rb) = find_matching_delim(s, rp + 1 + lb_rel, b'{', b'}')
                {
                    let cond = self.translate_expr(&s[lp + 1..rp], local_map, None);
                    let inner = self.translate_block(
                        &s[rp + 1 + lb_rel + 1..rb],
                        local_map,
                        is_generator,
                        is_fallible,
                        ret_record_hint,
                        base_line,
                    );
                    out.push_str(&format!("while {} {{\n", cond));
                    out.push_str(&indent_lines(&inner, 4));
                    out.push_str("}\n");
                    continue;
                }
            }

            // `try { ... } catch (err) { ... }`
            if starts_with_keyword(s, "try") {
                if let Some(translated) =
                    self.translate_try_catch(s, local_map, is_generator, is_fallible, ret_record_hint, base_line)
                {
                    out.push_str(&translated);
                    continue;
                }
            }

            // `switch (...) { ... }`
            if starts_with_keyword(s, "switch") {
                if let Some(translated) =
                    self.translate_switch(s, local_map, is_generator, is_fallible, ret_record_hint, base_line)
                {
                    out.push_str(&translated);
                    continue;
                }
            }

            // `return ...`
            if s == "return" {
                out.push_str("return\n");
                continue;
            }
            if let Some(rest) = s.strip_prefix("return ") {
                let expr = self.translate_expr(rest.trim(), local_map, ret_record_hint);
                out.push_str(&format!("return {}\n", expr));
                continue;
            }

            // `yield ...`
            if let Some(rest) = s.strip_prefix("yield ") {
                let expr = self.translate_expr(rest.trim(), local_map, None);
                out.push_str(&format!("emit {}\n", expr));
                continue;
            }

            if s == "break" || s == "continue" {
                out.push_str(s);
                out.push('\n');
                continue;
            }

            // Nested test runner blocks (`describe`, `it`, `test`, `beforeEach`, `afterEach`, `beforeAll`, `afterAll`)
            if let Some((rendered, _)) = self.try_translate_test_block(s, local_map, base_line) {
                out.push_str(&rendered);
                continue;
            }

            // `throw ...` (supported for backwards compatibility; prefer `fail with` in new Clarity code)
            if starts_with_keyword(s, "throw") {
                self.warnings.push((
                    base_line,
                    format!(
                        "Exception '{}' kept as 'throw' for backwards compatibility; prefer 'fail with ...' and '... or error ...' in idiomatic Clarity.",
                        truncate_snippet(s)
                    ),
                ));
                let rest = s["throw".len()..].trim();
                let payload = if let Some(inner) = rest.strip_prefix("new Error(").and_then(|r| r.strip_suffix(')')) {
                    self.translate_expr(inner.trim(), local_map, None)
                } else {
                    self.translate_expr(rest, local_map, None)
                };
                out.push_str(&format!("throw {}\n", payload));
                continue;
            }

            // `do { ... } while (cond)`
            if starts_with_keyword(s, "do") {
                let rest = s["do".len()..].trim_start();
                if rest.starts_with('{')
                    && let Some(rb) = find_matching_delim(rest, 0, b'{', b'}')
                {
                    let after_body = rest[rb + 1..].trim_start();
                    if starts_with_keyword(after_body, "while")
                        && let Some(lp) = after_body.find('(')
                        && let Some(rp) = find_matching_delim(after_body, lp, b'(', b')')
                    {
                        let inner = self.translate_block(
                            &rest[1..rb],
                            local_map,
                            is_generator,
                            is_fallible,
                            ret_record_hint,
                            base_line,
                        );
                        let cond = self.translate_expr(&after_body[lp + 1..rp], local_map, None);
                        out.push_str("while true {\n");
                        out.push_str(&indent_lines(&inner, 4));
                        out.push_str(&format!("    if not ({}) {{\n        break\n    }}\n", cond));
                        out.push_str("}\n");
                        continue;
                    }
                }
            }

            // `console.log/error/warn/info(...)`
            if let Some(rest) = s
                .strip_prefix("console.log(")
                .or_else(|| s.strip_prefix("console.error("))
                .or_else(|| s.strip_prefix("console.warn("))
                .or_else(|| s.strip_prefix("console.info("))
                && let Some(inner) = rest.strip_suffix(')')
            {
                let expr = self.translate_expr(inner.trim(), local_map, None);
                out.push_str(&format!("print({})\n", expr));
                continue;
            }

            // `arr.push(x)` -> `append x to arr`
            if let Some((lhs, rhs)) = s.split_once(".push(")
                && lhs.chars().all(|c| c.is_alphanumeric() || matches!(c, '_' | '.' | '$'))
                && let Some(arg) = rhs.strip_suffix(')')
            {
                let target = self.translate_expr(lhs.trim(), local_map, None);
                let val = self.translate_expr(arg.trim(), local_map, None);
                out.push_str(&format!("append {} to {}\n", val, target));
                continue;
            }

            // `map.set(k, v)` -> `set map[k] to v`
            if let Some((lhs, rhs)) = s.split_once(".set(")
                && lhs.chars().all(|c| c.is_alphanumeric() || matches!(c, '_' | '.' | '$'))
                && let Some(inner) = rhs.strip_suffix(')')
            {
                let args = split_top_level(inner, ',', false);
                if args.len() == 2 {
                    let target = self.translate_expr(lhs.trim(), local_map, None);
                    let k = self.translate_expr(args[0].trim(), local_map, None);
                    let v = self.translate_expr(args[1].trim(), local_map, None);
                    out.push_str(&format!("set {}[{}] to {}\n", target, k, v));
                    continue;
                }
            }

            // `map.delete(k)` -> `remove k from map`
            if let Some((lhs, rhs)) = s.split_once(".delete(")
                && lhs.chars().all(|c| c.is_alphanumeric() || matches!(c, '_' | '.' | '$'))
                && let Some(arg) = rhs.strip_suffix(')')
            {
                let target = self.translate_expr(lhs.trim(), local_map, None);
                let k = self.translate_expr(arg.trim(), local_map, None);
                out.push_str(&format!("remove {} from {}\n", k, target));
                continue;
            }

            // `x++` / `x--`
            if let Some(lhs) = s.strip_suffix("++") {
                let var = self.translate_expr(lhs.trim(), local_map, None);
                out.push_str(&format!("increase {} by 1\n", var));
                continue;
            }
            if let Some(lhs) = s.strip_suffix("--") {
                let var = self.translate_expr(lhs.trim(), local_map, None);
                out.push_str(&format!("decrease {} by 1\n", var));
                continue;
            }

            // `x += e` / `x -= e` / `x *= e` / `x /= e`
            if let Some((lhs, rhs)) = s.split_once("+=") {
                let target = self.translate_expr(lhs.trim(), local_map, None);
                let val = self.translate_expr(rhs.trim(), local_map, None);
                out.push_str(&format_compound_assignment_stmt(&target, "+=", &val));
                out.push('\n');
                continue;
            }
            if let Some((lhs, rhs)) = s.split_once("-=") {
                let target = self.translate_expr(lhs.trim(), local_map, None);
                let val = self.translate_expr(rhs.trim(), local_map, None);
                out.push_str(&format_compound_assignment_stmt(&target, "-=", &val));
                out.push('\n');
                continue;
            }
            if let Some((lhs, rhs)) = s.split_once("*=") {
                let target = self.translate_expr(lhs.trim(), local_map, None);
                let val = self.translate_expr(rhs.trim(), local_map, None);
                out.push_str(&format_compound_assignment_stmt(&target, "*=", &val));
                out.push('\n');
                continue;
            }
            if let Some((lhs, rhs)) = s.split_once("/=") {
                let target = self.translate_expr(lhs.trim(), local_map, None);
                let val = self.translate_expr(rhs.trim(), local_map, None);
                out.push_str(&format_compound_assignment_stmt(&target, "/=", &val));
                out.push('\n');
                continue;
            }

            // Plain assignment `x = expr`
            if let Some(eq) = find_plain_assignment(s) {
                let lhs = s[..eq].trim();
                let rhs = s[eq + 1..].trim();
                if let Some(env_key_expr) = self.extract_process_env_key(lhs, local_map) {
                    let set_fn = self.use_node_fn("node:process", "setEnv");
                    let val = self.translate_expr(rhs, local_map, None);
                    out.push_str(&format!("{}({}, {})\n", set_fn, env_key_expr, val));
                    continue;
                }
                let target = self.translate_expr(lhs, local_map, None);
                let val = self.translate_expr(rhs, local_map, None);
                out.push_str(&format_assignment_stmt(&target, &val));
                out.push('\n');
                continue;
            }

            // Expression statement
            let expr = self.translate_expr(s, local_map, None);
            out.push_str(&expr);
            out.push('\n');
        }

        out
    }

    fn translate_if_chain(
        &mut self,
        s: &str,
        local_map: &mut HashMap<String, String>,
        is_generator: bool,
        is_fallible: bool,
        ret_record_hint: Option<&str>,
        base_line: usize,
    ) -> Option<String> {
        let mut branches: Vec<(Option<String>, String)> = Vec::new();
        let mut cursor = s.trim();
        let mut first = true;

        loop {
            if first {
                cursor = cursor.strip_prefix("if")?.trim_start();
            } else if let Some(after_else) = cursor.strip_prefix("else") {
                let after_else = after_else.trim_start();
                if let Some(after_if) = after_else.strip_prefix("if") {
                    cursor = after_if.trim_start();
                } else {
                    let inner = if after_else.starts_with('{') {
                        let rb = find_matching_delim(after_else, 0, b'{', b'}')?;
                        self.translate_block(
                            &after_else[1..rb],
                            local_map,
                            is_generator,
                            is_fallible,
                            ret_record_hint,
                            base_line,
                        )
                    } else {
                        self.translate_block(
                            after_else,
                            local_map,
                            is_generator,
                            is_fallible,
                            ret_record_hint,
                            base_line,
                        )
                    };
                    branches.push((None, inner));
                    return Some(format_if_branch_chain(&branches));
                }
            } else {
                return Some(format_if_branch_chain(&branches));
            }

            let lp = cursor.find('(')?;
            let rp = find_matching_delim(cursor, lp, b'(', b')')?;
            let cond = self.translate_expr(&cursor[lp + 1..rp], local_map, None);
            let after_cond = cursor[rp + 1..].trim_start();
            if !after_cond.starts_with('{') {
                let inner = self.translate_block(
                    after_cond,
                    local_map,
                    is_generator,
                    is_fallible,
                    ret_record_hint,
                    base_line,
                );
                branches.push((Some(cond), inner));
                return Some(format_if_branch_chain(&branches));
            }
            let lb = after_cond.find('{')?;
            let rb = find_matching_delim(after_cond, lb, b'{', b'}')?;
            let inner = self.translate_block(
                &after_cond[lb + 1..rb],
                local_map,
                is_generator,
                is_fallible,
                ret_record_hint,
                base_line,
            );
            branches.push((Some(cond), inner));

            cursor = after_cond[rb + 1..].trim_start();
            first = false;
            if cursor.is_empty() {
                return Some(format_if_branch_chain(&branches));
            }
        }
    }

    fn translate_for_loop(
        &mut self,
        s: &str,
        local_map: &mut HashMap<String, String>,
        is_generator: bool,
        is_fallible: bool,
        ret_record_hint: Option<&str>,
        base_line: usize,
    ) -> Option<String> {
        let rest = s.strip_prefix("for")?.trim_start();
        let (is_await, rest) = if let Some(after) = rest.strip_prefix("await") {
            (true, after.trim_start())
        } else {
            (false, rest)
        };
        let lp = rest.find('(')?;
        let rp = find_matching_delim(rest, lp, b'(', b')')?;
        let header = rest[lp + 1..rp].trim();
        let after_rp = rest[rp + 1..].trim_start();
        let lb = after_rp.find('{')?;
        let rb = find_matching_delim(after_rp, lb, b'{', b'}')?;
        let body = &after_rp[lb + 1..rb];

        // `for (const item of items)` or `for await (const step of stream)`
        if let Some((lhs, rhs)) = header.split_once(" of ") {
            let raw_var = lhs
                .trim()
                .strip_prefix("const ")
                .or_else(|| lhs.trim().strip_prefix("let "))
                .or_else(|| lhs.trim().strip_prefix("var "))
                .unwrap_or(lhs.trim())
                .trim();
            let cvar = to_clarity_value_name(raw_var);
            let iter_expr = self.translate_expr(rhs.trim(), local_map, None);
            local_map.insert(raw_var.to_string(), cvar.clone());
            let inner = self.translate_block(
                body,
                local_map,
                is_generator,
                is_fallible,
                ret_record_hint,
                base_line,
            );
            let kw = if is_await { "wait for each" } else { "for each" };
            let mut out = format!("{} {} in {} {{\n", kw, cvar, iter_expr);
            out.push_str(&indent_lines(&inner, 4));
            out.push_str("}\n");
            return Some(out);
        }

        // `for (const key in obj)`
        if let Some((lhs, rhs)) = header.split_once(" in ") {
            let raw_var = lhs
                .trim()
                .strip_prefix("const ")
                .or_else(|| lhs.trim().strip_prefix("let "))
                .or_else(|| lhs.trim().strip_prefix("var "))
                .unwrap_or(lhs.trim())
                .trim();
            let cvar = to_clarity_value_name(raw_var);
            let obj_expr = self.translate_expr(rhs.trim(), local_map, None);
            local_map.insert(raw_var.to_string(), cvar.clone());
            let inner = self.translate_block(
                body,
                local_map,
                is_generator,
                is_fallible,
                ret_record_hint,
                base_line,
            );
            let mut out = format!("for each {} in keys of ({}) {{\n", cvar, obj_expr);
            out.push_str(&indent_lines(&inner, 4));
            out.push_str("}\n");
            return Some(out);
        }

        // C-style `for (let i = 0; i < n; i++)`
        let parts: Vec<&str> = header.split(';').map(str::trim).collect();
        if parts.len() == 3 {
            let init = parts[0]
                .strip_prefix("let ")
                .or_else(|| parts[0].strip_prefix("var "))
                .unwrap_or(parts[0])
                .trim();
            if let Some((raw_var, start_expr)) = init.split_once('=') {
                let raw_var = raw_var.trim();
                let cvar = to_clarity_value_name(raw_var);
                let start_c = self.translate_expr(start_expr.trim(), local_map, None);
                let (inclusive, end_raw) = if let Some((_, rhs)) = parts[1].split_once("<=") {
                    (true, rhs.trim())
                } else if let Some((_, rhs)) = parts[1].split_once('<') {
                    (false, rhs.trim())
                } else {
                    return None;
                };
                let end_c = self.translate_expr(end_raw, local_map, None);
                local_map.insert(raw_var.to_string(), cvar.clone());
                let inner = self.translate_block(
                    body,
                    local_map,
                    is_generator,
                    is_fallible,
                    ret_record_hint,
                    base_line,
                );
                let range_op = if inclusive { "..=" } else { ".." };
                let mut out = format!(
                    "for each {} in {}{}{} {{\n",
                    cvar, start_c, range_op, end_c
                );
                out.push_str(&indent_lines(&inner, 4));
                out.push_str("}\n");
                return Some(out);
            }
        }

        None
    }

    fn translate_switch(
        &mut self,
        s: &str,
        local_map: &mut HashMap<String, String>,
        is_generator: bool,
        is_fallible: bool,
        ret_record_hint: Option<&str>,
        base_line: usize,
    ) -> Option<String> {
        let lp = s.find('(')?;
        let rp = find_matching_delim(s, lp, b'(', b')')?;
        let scrutinee = self.translate_expr(&s[lp + 1..rp], local_map, None);
        let lb = s[rp + 1..].find('{')? + rp + 1;
        let rb = find_matching_delim(s, lb, b'{', b'}')?;
        let inner = &s[lb + 1..rb];

        let mut out = format!("match {} {{\n", scrutinee);
        let mut current_pats: Vec<String> = Vec::new();
        let mut current_lines: Vec<String> = Vec::new();

        let flush_arm = |pats: &mut Vec<String>,
                         lines: &mut Vec<String>,
                         out: &mut String,
                         this: &mut TsMigrator,
                         local_map: &mut HashMap<String, String>| {
            if !pats.is_empty() {
                let raw_body = lines
                    .iter()
                    .filter(|l| l.trim() != "break;" && l.trim() != "break")
                    .cloned()
                    .collect::<Vec<_>>()
                    .join("\n");
                let trimmed_body = raw_body.trim();
                let unwrapped_body = if trimmed_body.starts_with('{')
                    && find_matching_delim(trimmed_body, 0, b'{', b'}')
                        == Some(trimmed_body.len() - 1)
                {
                    &trimmed_body[1..trimmed_body.len() - 1]
                } else {
                    trimmed_body
                };
                let body = this.translate_block(
                    unwrapped_body,
                    local_map,
                    is_generator,
                    is_fallible,
                    ret_record_hint,
                    base_line,
                );
                out.push_str(&format_match_arm(&pats.join(" or "), None, &body));
            }
            pats.clear();
            lines.clear();
        };

        for line in inner.lines() {
            let t = line.trim();
            if let Some(rest) = t.strip_prefix("case ")
                && let Some((pat_raw, after_colon)) = rest.split_once(':')
            {
                // Merge consecutive grouped `case A:\ncase B:` into `A or B => ...`
                if !current_lines.is_empty() {
                    flush_arm(&mut current_pats, &mut current_lines, &mut out, self, local_map);
                }
                let pat = self.translate_expr(pat_raw.trim(), local_map, None);
                current_pats.push(pat);
                if !after_colon.trim().is_empty() {
                    current_lines.push(after_colon.trim().to_string());
                }
            } else if let Some(after_colon) = t.strip_prefix("default:") {
                if !current_lines.is_empty() || !current_pats.is_empty() {
                    flush_arm(&mut current_pats, &mut current_lines, &mut out, self, local_map);
                }
                current_pats.push("otherwise".to_string());
                if !after_colon.trim().is_empty() {
                    current_lines.push(after_colon.trim().to_string());
                }
            } else if !t.is_empty() {
                current_lines.push(t.to_string());
            }
        }
        flush_arm(&mut current_pats, &mut current_lines, &mut out, self, local_map);
        out.push_str("}\n");
        Some(out)
    }

    fn translate_expr(
        &self,
        raw: &str,
        local_map: &HashMap<String, String>,
        record_hint: Option<&str>,
    ) -> String {
        self.translate_expr_impl(raw, local_map, record_hint, true)
    }

    fn translate_sub_expr(
        &self,
        raw: &str,
        local_map: &HashMap<String, String>,
        record_hint: Option<&str>,
    ) -> String {
        self.translate_expr_impl(raw, local_map, record_hint, false)
    }

    fn translate_expr_impl(
        &self,
        raw: &str,
        local_map: &HashMap<String, String>,
        record_hint: Option<&str>,
        allow_open_trailing: bool,
    ) -> String {
        let mut s = raw.trim().trim_end_matches(';').trim();
        if s.is_empty() {
            return String::new();
        }

        // Collapse line-broken optional chaining `(...)\n  ?.prop` and method chains before translating
        let owned_collapsed;
        if s.contains('\n') && (s.contains("?.") || s.contains(" as ")) {
            owned_collapsed = collapse_multiline_chain_noise(s);
            s = owned_collapsed.trim();
        }

        // Lower portable Node.js built-in expressions (`path.*`, `fs.*`, `crypto.*`, `Buffer.*`,
        // `process.*`, `os.*`, `new URL(...)`, bare `fetch(...)`, `child_process.*`, `net.*`, `dns.*`, etc.)
        // into native cross-target Clarity stdlib calls!
        let owned_node;
        if self.may_contain_node_builtin_expr(s) {
            let lowered = self.lower_node_builtins_in_ts(s, local_map);
            if lowered != s {
                owned_node = lowered;
                s = owned_node.trim();
            }
        }

        // Goal-first readable cast + property read:
        // `(err.config as RetryableRequestConfig | undefined)?.tridensRetry`
        // -> `get tridensRetry (or none)\n    from err.config as optional RetryableRequestConfig`
        if let Some(rendered) = self.try_translate_cast_member_access(s, local_map) {
            return rendered;
        }

        // Preserve top-level `satisfies Type` and `as Type` / `as const` in plain English
        if let Some(pos) = find_top_level(s, " satisfies ") {
            let lhs = self.translate_sub_expr(&s[..pos], local_map, record_hint);
            let rhs = map_ts_type(&s[pos + " satisfies ".len()..], local_map);
            return format!("{} satisfying {}", lhs, rhs);
        }
        if let Some(pos) = find_top_level(s, " as ") {
            let after = s[pos + 4..].trim();
            if !after.is_empty()
                && !after.contains('?')
                && !after.contains("&&")
                && !after.contains("||")
            {
                let lhs = self.translate_sub_expr(&s[..pos], local_map, record_hint);
                if after == "const" {
                    return format!("{} as constant", lhs);
                }
                let rhs = map_ts_type(after, local_map);
                return format!("{} as {}", lhs, rhs);
            }
        }

        // Translate parenthesized TS casts `(expr as Type)` inside larger expressions
        // (e.g. `(err.config as RetryableRequestConfig | undefined)?.tridensRetry`
        // -> `(err.config as optional RetryableRequestConfig)?.tridensRetry`) without dropping them.
        if s.starts_with('(')
            && s.ends_with(')')
            && find_matching_delim(s, 0, b'(', b')') == Some(s.len() - 1)
            && find_top_level(&s[1..s.len() - 1], " as ").is_some()
        {
            return format!("({})", self.translate_expr(&s[1..s.len() - 1], local_map, record_hint));
        }
        let owned_cast;
        if s.contains(" as ") && s.contains('(') {
            owned_cast = self.translate_parenthesized_ts_as(s, local_map);
            s = owned_cast.trim();
        }

        // `await expr` -> `await expr` (avoid double `await wait for all`)
        if let Some(rest) = s.strip_prefix("await ") {
            let inner = self.translate_expr_impl(rest, local_map, record_hint, allow_open_trailing);
            if inner.starts_with("await ") || inner.starts_with("wait for ") {
                return inner;
            }
            return format!("await {}", inner);
        }

        // Inline arrow function `[async] (a, b) => expr` or `[async] x => expr`
        if let Some(translated) = self.try_translate_inline_arrow(s, local_map) {
            return translated;
        }

        // `Promise.all(x)` / `Promise.allSettled(x)` / `Promise.race(x)` (only when whole expr is the call!)
        for prefix in ["Promise.all(", "Promise.allSettled("] {
            if let Some(rest) = s.strip_prefix(prefix)
                && find_matching_delim(s, prefix.len() - 1, b'(', b')') == Some(s.len() - 1)
                && let Some(inner) = rest.strip_suffix(')')
            {
                return format!(
                    "wait for all ({})",
                    self.translate_expr(inner.trim(), local_map, None)
                );
            }
        }
        if let Some(rest) = s.strip_prefix("Promise.race(")
            && find_matching_delim(s, "Promise.race(".len() - 1, b'(', b')') == Some(s.len() - 1)
            && let Some(inner) = rest.strip_suffix(')')
        {
            return format!(
                "wait for first ({})",
                self.translate_expr(inner.trim(), local_map, None)
            );
        }

        // `Object.keys(x)` / `Object.values(x)` / `Object.entries(x)` (only when whole expr is the call!)
        for (prefix, label) in [
            ("Object.keys(", "keys of"),
            ("Object.values(", "values of"),
            ("Object.entries(", "entries of"),
        ] {
            if let Some(rest) = s.strip_prefix(prefix)
                && find_matching_delim(s, prefix.len() - 1, b'(', b')') == Some(s.len() - 1)
                && let Some(inner) = rest.strip_suffix(')')
            {
                return format!(
                    "{} ({})",
                    label,
                    self.translate_expr(inner.trim(), local_map, None)
                );
            }
        }

        // `typeof x === "string"` -> `x is Text`
        if let Some(rest) = s.strip_prefix("typeof ") {
            for (op, clarity_op) in [("===", "is"), ("==", "is"), ("!==", "is not"), ("!=", "is not")]
            {
                if let Some((lhs, rhs)) = rest.split_once(op) {
                    let kind = unquote_js(rhs.trim());
                    let mapped = match kind.as_str() {
                        "string" => Some("Text"),
                        "number" | "bigint" => Some("Integer"),
                        "boolean" => Some("Boolean"),
                        "undefined" => Some("none"),
                        _ => None,
                    };
                    if let Some(m) = mapped {
                        return format!(
                            "{} {} {}",
                            self.translate_sub_expr(lhs.trim(), local_map, None),
                            clarity_op,
                            m
                        );
                    }
                }
            }
        }

        // Ternary `cond ? a : b` -> `if cond { a } else { b }`
        // Checked BEFORE `instanceof`, `&&`, and array/object helpers so
        // `error instanceof Error ? error.message : String(error)` splits cleanly first.
        if let Some(q) = find_top_level(s, "?")
            && s.as_bytes().get(q + 1) != Some(&b'?')
            && s.as_bytes().get(q + 1) != Some(&b'.')
        {
            let rest_after_q = &s[q + 1..];
            if let Some(c) = find_top_level(rest_after_q, ":") {
                let cond = self.translate_sub_expr(&s[..q], local_map, None);
                let then_e = self.translate_expr(&rest_after_q[..c], local_map, record_hint);
                let else_e = self.translate_expr_impl(
                    &rest_after_q[c + 1..],
                    local_map,
                    record_hint,
                    allow_open_trailing,
                );
                return format_compact_if_expr(&cond, &then_e, &else_e);
            }
        }

        // Nullish coalescing `lhs ?? rhs` -> `lhs or default rhs` (recurse on LHS so `map.get(k) ?? ""`
        // lowers `.get(k)` to `value for (k) in (map)` cleanly!)
        if let Some(qq) = find_top_level(s, "??")
            && s.as_bytes().get(qq + 2) != Some(&b'=')
        {
            let lhs = self.translate_sub_expr(&s[..qq], local_map, None);
            let rhs = self.translate_expr_impl(
                &s[qq + 2..],
                local_map,
                record_hint,
                allow_open_trailing,
            );
            return format!("{} or default {}", lhs, rhs);
        }

        // `x instanceof Foo` -> `x is Foo` (only when RHS is a pure type, not part of `&&`/`||` chain)
        if let Some(pos) = find_top_level(s, " instanceof ") {
            let rhs_raw = s[pos + " instanceof ".len()..].trim();
            if find_top_level(rhs_raw, "&&").is_none()
                && find_top_level(rhs_raw, "||").is_none()
                && find_top_level(rhs_raw, "?").is_none()
            {
                let lhs = self.translate_sub_expr(&s[..pos], local_map, None);
                let rhs = map_ts_type(rhs_raw, local_map);
                return format!("{} is {}", lhs, rhs);
            }
        }

        // Parenthesized expression containing a ternary `(cond ? a : b)`
        if s.starts_with('(')
            && s.ends_with(')')
            && find_matching_delim(s, 0, b'(', b')') == Some(s.len() - 1)
            && contains_ternary_question(&s[1..s.len() - 1])
        {
            return format!("({})", self.translate_expr(&s[1..s.len() - 1], local_map, record_hint));
        }

        // Array literal `[a, b, ...]` -> recursively translate elements (including objects & arrows)
        if s.starts_with('[')
            && s.ends_with(']')
            && find_matching_delim(s, 0, b'[', b']') == Some(s.len() - 1)
        {
            let inner = &s[1..s.len() - 1];
            let mut elems = Vec::new();
            for item in split_top_level(inner, ',', false) {
                let item = item.trim();
                if item.is_empty() {
                    continue;
                }
                if let Some(rest) = item.strip_prefix("...") {
                    elems.push(format!("...{}", self.translate_expr(rest.trim(), local_map, None)));
                } else {
                    elems.push(self.translate_expr(item, local_map, None));
                }
            }
            if elems.is_empty() {
                return "[]".to_string();
            }
            let has_nl = elems.iter().any(|e| e.contains('\n'));
            let single = format!("[{}]", elems.join(", "));
            if !has_nl && elems.len() <= 4 && single.len() <= 96 {
                return single;
            }
            if s.contains('\n') || has_nl || single.len() > 96 {
                return format!("[\n{},\n]", elems.join(",\n"));
            }
            return single;
        }

        // Object literal `{ title, cents: 100 }` (with optional record hint -> `LineItem { ... }`)
        if s.starts_with('{')
            && s.ends_with('}')
            && find_matching_delim(s, 0, b'{', b'}') == Some(s.len() - 1)
            && looks_like_ts_object_literal(&s[1..s.len() - 1])
        {
            let inner = &s[1..s.len() - 1];
            let mut fields: Vec<(Option<String>, String)> = Vec::new();
            for pair in split_top_level(inner, ',', false) {
                let pair = pair.trim();
                if pair.is_empty() {
                    continue;
                }
                if pair.starts_with("...") {
                    fields.push((
                        None,
                        format!("...{}", self.translate_expr(pair[3..].trim(), local_map, None)),
                    ));
                } else if let Some((k, v)) = split_colon_top_level(pair) {
                    let k_trim = k.trim();
                    let formatted_key = if (k_trim.starts_with('"') && k_trim.ends_with('"'))
                        || (k_trim.starts_with('\'') && k_trim.ends_with('\''))
                        || k_trim.starts_with('[')
                    {
                        self.translate_expr(k_trim, local_map, None)
                    } else {
                        to_clarity_ts_member_name(k_trim)
                    };
                    let val = self.translate_expr(v.trim(), local_map, None);
                    fields.push((Some(formatted_key), val));
                } else if pair
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$')
                {
                    let key = to_clarity_ts_member_name(pair);
                    let val = self.translate_expr(pair, local_map, None);
                    fields.push((Some(key), val));
                } else {
                    fields.push((None, self.translate_expr(pair, local_map, None)));
                }
            }
            if let Some(rec) = record_hint {
                return format_record_literal(rec, &fields);
            }
            if fields.is_empty() {
                return "{}".to_string();
            }
            let rendered: Vec<String> = fields
                .iter()
                .map(|(k, v)| match k {
                    Some(key) => format!("{}: {}", key, v),
                    None => v.clone(),
                })
                .collect();
            let has_nl = rendered.iter().any(|f| f.contains('\n'));
            let has_complex = fields.len() >= 2
                && fields.iter().any(|(_, v)| is_complex_field_value(v));
            let single = format!("{{ {} }}", rendered.join(", "));
            let keep_inline = !has_nl
                && !has_complex
                && ((rendered.len() <= 3 && single.len() <= 104)
                    || (rendered.len() == 4 && single.len() <= 108)
                    || (!s.contains('\n') && single.len() <= 118));
            if !keep_inline {
                return format!("{{\n{},\n}}", rendered.join(",\n"));
            }
            return single;
        }

        // `x.length === 0` / `x.length == 0` -> `x is empty`
        for pat in [".length === 0", ".length == 0"] {
            if let Some(target) = s.strip_suffix(pat) {
                let t = self.translate_sub_expr(target, local_map, None);
                return format!("{} is empty", t);
            }
        }
        for pat in [".length > 0", ".length !== 0", ".length != 0"] {
            if let Some(target) = s.strip_suffix(pat) {
                let t = self.translate_sub_expr(target, local_map, None);
                return format!("{} is not empty", t);
            }
        }

        // `new Map()` / `new Map<K, V>()` -> `{}` and `new Set(...)`
        if s.starts_with("new Map") && s.ends_with("()") {
            return "{}".to_string();
        }
        if s.starts_with("new Set") {
            if s.ends_with("()") {
                return "{}".to_string();
            }
            if let Some(lp) = s.find('(')
                && s.ends_with(')')
            {
                let arg = &s[lp + 1..s.len() - 1];
                return format!("set from ({})", self.translate_expr(arg.trim(), local_map, None));
            }
        }

        // Array higher-order methods with arrow callbacks: `xs.map((x) => ...)`, `.filter(...)`, `.find(...)`, `.some(...)`, `.every(...)`, `.reduce(...)`
        for method in [".map(", ".filter(", ".find(", ".some(", ".every(", ".reduce(", ".flatMap("] {
            if let Some(pos) = s.rfind(method)
                && s.ends_with(')')
                && find_matching_delim(s, pos + method.len() - 1, b'(', b')') == Some(s.len() - 1)
            {
                let recv = self.translate_sub_expr(&s[..pos], local_map, None);
                let args_inner = &s[pos + method.len()..s.len() - 1];
                let args: Vec<String> = split_top_level(args_inner, ',', false)
                    .into_iter()
                    .map(str::trim)
                    .filter(|a| !a.is_empty())
                    .map(|a| self.translate_expr(a, local_map, None))
                    .collect();
                let mname = to_clarity_member_name(method.trim_start_matches('.').trim_end_matches('('));
                return format_call_with_args(
                    &format!("{}.{}", recv, mname),
                    &args,
                    allow_open_trailing,
                );
            }
        }

        // Readable Jest/Vitest expectations: `expect(x).toEqual(y)` -> `expect(x) to equal y`
        if let Some(expect_clarity) = self.try_translate_expect_expr(s, local_map) {
            return expect_clarity;
        }

        // Generic call containing an inline arrow callback (`new Promise((resolve) => { ... })`,
        // `this.requestToken().pipe(tap((token) => { ... }))`) or a ternary argument (`dash(cond ? a : b)`).
        if (s.contains("=>") || contains_ternary_question(s)) && s.ends_with(')') {
            if let Some(lp) = find_call_open_paren(s) {
                let callee_raw = s[..lp].trim();
                let args_inner = &s[lp + 1..s.len() - 1];
                if !callee_raw.is_empty() && !callee_raw.ends_with("=>") {
                    let callee = self.translate_sub_expr(callee_raw, local_map, None);
                    let args: Vec<String> = split_top_level(args_inner, ',', false)
                        .into_iter()
                        .map(str::trim)
                        .filter(|a| !a.is_empty())
                        .map(|a| self.translate_expr(a, local_map, None))
                        .collect();
                    return format_call_with_args(&callee, &args, allow_open_trailing);
                }
            }
        }

        // `map.get(k)` -> `value for (k) in (map)` (skip DI/HTTP receivers like `module.get(Service)` or `axios.get(url)`)
        if let Some((lhs, rhs)) = s.split_once(".get(")
            && let Some(arg) = rhs.strip_suffix(')')
            && !lhs.contains(' ')
            && !is_non_map_get_call(lhs.trim(), arg.trim())
        {
            return format!(
                "value for ({}) in ({})",
                self.translate_expr(arg.trim(), local_map, None),
                self.translate_expr(lhs.trim(), local_map, None)
            );
        }

        // `map.has(k)` / `arr.includes(k)` -> `col contains k` (and `!arr.includes(k)` -> `k not in col`)
        if let Some((lhs, rhs)) = s
            .split_once(".has(")
            .or_else(|| s.split_once(".includes("))
            && let Some(arg) = rhs.strip_suffix(')')
            && !lhs.contains(' ')
        {
            let lhs_t = lhs.trim();
            if let Some(neg_col) = lhs_t.strip_prefix('!') {
                return format!(
                    "{} is not in {}",
                    self.translate_expr(arg.trim(), local_map, None),
                    self.translate_expr(neg_col.trim(), local_map, None)
                );
            }
            return format!(
                "{} contains {}",
                self.translate_sub_expr(lhs_t, local_map, None),
                self.translate_expr(arg.trim(), local_map, None)
            );
        }

        // `x.length` -> `x.length` (first-class in Balanced Clarity v2)
        if let Some(target) = s.strip_suffix(".length")
            && find_top_level(target, " ").is_none()
        {
            let t = self.translate_sub_expr(target, local_map, None);
            return format!("{}.length", t);
        }

        let rewritten = rewrite_ts_common_expr(s, local_map);
        let lowered = lower_ts_math_calls(&rewritten);
        simplify_clarity_idioms(&lowered)
    }

    fn try_translate_expect_expr(
        &self,
        s: &str,
        local_map: &HashMap<String, String>,
    ) -> Option<String> {
        let after_kw = s.strip_prefix("expect(")?;
        let rp = find_matching_delim(s, "expect".len(), b'(', b')')?;
        let subject_raw = &s["expect(".len()..rp];
        let mut chain = s[rp + 1..].trim();
        if !chain.starts_with('.') {
            return None;
        }
        let subject = self.translate_expr(subject_raw, local_map, None);
        let mut modifiers = Vec::new();
        loop {
            if let Some(rest) = chain.strip_prefix(".not.") {
                modifiers.push("not");
                chain = rest;
            } else if let Some(rest) = chain.strip_prefix(".resolves.") {
                modifiers.push("resolves");
                chain = rest;
            } else if let Some(rest) = chain.strip_prefix(".rejects.") {
                modifiers.push("rejects");
                chain = rest;
            } else {
                chain = chain.strip_prefix('.').unwrap_or(chain);
                break;
            }
        }
        let lp = chain.find('(')?;
        let close = find_matching_delim(chain, lp, b'(', b')')?;
        if close + 1 != chain.len() {
            return None;
        }
        let matcher = chain[..lp].trim();
        let args_raw = chain[lp + 1..close].trim();
        let args: Vec<String> = split_top_level(args_raw, ',', false)
            .into_iter()
            .map(str::trim)
            .filter(|a| !a.is_empty())
            .map(|a| self.translate_expr(a, local_map, None))
            .collect();
        let mod_prefix = if modifiers.is_empty() {
            String::new()
        } else {
            format!("{} ", modifiers.join(" "))
        };
        let arg_str = args.join(", ");
        let phrase = match matcher {
            "toBe" => format!("to be {}", arg_str),
            "toEqual" | "toStrictEqual" => format!("to equal {}", arg_str),
            "toMatchObject" => format!("to match {}", arg_str),
            "toContain" => format!("to contain {}", arg_str),
            "toHaveLength" => format!("to have length {}", arg_str),
            "toHaveBeenCalled" => "to be called".to_string(),
            "toHaveBeenCalledOnce" => "to be called once".to_string(),
            "toHaveBeenCalledTimes" => format!("to be called {} times", arg_str),
            "toHaveBeenCalledWith" => format!("to be called with ({})", arg_str),
            "toHaveBeenNthCalledWith" => format!("to be called nth with ({})", arg_str),
            "toHaveBeenLastCalledWith" => format!("to be last called with ({})", arg_str),
            "toBeDefined" => "to be defined".to_string(),
            "toBeUndefined" | "toBeNull" => "to be none".to_string(),
            "toBeTruthy" => "to be truthy".to_string(),
            "toBeFalsy" => "to be falsy".to_string(),
            "toThrow" | "toThrowError" => {
                if args.is_empty() {
                    "to throw".to_string()
                } else {
                    format!("to throw {}", arg_str)
                }
            }
            "toBeGreaterThan" => format!("to be above {}", arg_str),
            "toBeGreaterThanOrEqual" => format!("to be at least {}", arg_str),
            "toBeLessThan" => format!("to be below {}", arg_str),
            "toBeLessThanOrEqual" => format!("to be at most {}", arg_str),
            _ => {
                let words = crate::migrate::naming::split_identifier_words(matcher).join(" ");
                if args.is_empty() {
                    words
                } else {
                    format!("{} {}", words, arg_str)
                }
            }
        };
        let _ = after_kw;
        Some(format!("expect({}) {}{}", subject, mod_prefix, phrase))
    }

    fn try_translate_inline_arrow(
        &self,
        s: &str,
        local_map: &HashMap<String, String>,
    ) -> Option<String> {
        let (is_async, rest) = if starts_with_keyword(s, "async") {
            (true, s["async".len()..].trim_start())
        } else {
            (false, s)
        };
        let (params_raw, after_arrow) = if rest.starts_with('(') {
            let rp = find_matching_delim(rest, 0, b'(', b')')?;
            let after_rp = rest[rp + 1..].trim_start();
            let arrow = find_top_level(after_rp, "=>")?;
            (&rest[1..rp], after_rp[arrow + 2..].trim_start())
        } else if let Some(arrow) = find_top_level(rest, "=>") {
            let p = rest[..arrow].trim();
            if p.is_empty() || !p.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                return None;
            }
            (p, rest[arrow + 2..].trim_start())
        } else {
            return None;
        };

        let mut arrow_map = local_map.clone();
        let mut params = Vec::new();
        for p in split_top_level(params_raw, ',', true) {
            let p = p.trim();
            if p.is_empty() {
                continue;
            }
            let p_no_def = find_plain_assignment(p).map(|eq| p[..eq].trim()).unwrap_or(p);
            // Destructured object parameter: `({ billingState, ...invoice }) => ...`
            if p_no_def.starts_with('{')
                && let Some(rb) = find_matching_delim(p_no_def, 0, b'{', b'}')
            {
                let inner = &p_no_def[1..rb];
                let mut fields = Vec::new();
                for field in split_top_level(inner, ',', false) {
                    let f = field.trim();
                    if f.is_empty() {
                        continue;
                    }
                    let f = f.split('=').next().unwrap_or(f).trim();
                    if let Some(rest) = f.strip_prefix("...") {
                        let raw_bind = rest.trim();
                        let cname = to_clarity_value_name(raw_bind);
                        arrow_map.insert(raw_bind.to_string(), cname.clone());
                        fields.push(format!("...{}", cname));
                    } else if let Some((k, alias)) = split_colon_top_level(f) {
                        let raw_bind = alias.trim();
                        let cname = to_clarity_value_name(raw_bind);
                        arrow_map.insert(raw_bind.to_string(), cname.clone());
                        fields.push(format!("{}: {}", to_clarity_value_name(k.trim()), cname));
                    } else {
                        let cname = to_clarity_value_name(f);
                        arrow_map.insert(f.to_string(), cname.clone());
                        fields.push(cname);
                    }
                }
                params.push(format!("{{ {} }}", fields.join(", ")));
                continue;
            }
            // Destructured array parameter: `([first, second]) => ...`
            if p_no_def.starts_with('[')
                && let Some(rb) = find_matching_delim(p_no_def, 0, b'[', b']')
            {
                let inner = &p_no_def[1..rb];
                let mut items = Vec::new();
                for item in split_top_level(inner, ',', false) {
                    let it = item.trim();
                    if it.is_empty() {
                        items.push("_".to_string());
                        continue;
                    }
                    let raw_bind = it.split('=').next().unwrap_or(it).trim().trim_start_matches("...");
                    let cname = to_clarity_value_name(raw_bind);
                    if raw_bind != "_" {
                        arrow_map.insert(raw_bind.to_string(), cname.clone());
                    }
                    items.push(cname);
                }
                params.push(format!("[{}]", items.join(", ")));
                continue;
            }
            let raw_id = split_colon_top_level(p_no_def)
                .map(|(n, _)| n.trim())
                .unwrap_or(p_no_def)
                .trim_end_matches('?')
                .trim_start_matches("...");
            let cname = to_clarity_value_name(raw_id);
            arrow_map.insert(raw_id.to_string(), cname.clone());
            params.push(cname);
        }

        let async_prefix = if is_async { "async " } else { "" };
        let header = format!("{}with ({})", async_prefix, params.join(", "));

        if after_arrow.starts_with('{') && after_arrow.ends_with('}') {
            let body_inner = after_arrow[1..after_arrow.len() - 1].trim();
            let stmts = split_block_statements(body_inner);
            let mut rendered_stmts = Vec::new();
            for st in &stmts {
                rendered_stmts.push(self.translate_inline_stmt(st.trim(), &mut arrow_map));
            }
            if rendered_stmts.len() == 1
                && let Some(ret_expr) = rendered_stmts[0].strip_prefix("return ")
                && !ret_expr.contains('\n')
                && header.len() + ret_expr.len() + 11 <= 108
            {
                return Some(format!("{} returns {}", header, ret_expr));
            }
            if rendered_stmts.is_empty() {
                return Some(format!("{} {{}}", header));
            }
            if after_arrow.contains('\n')
                || rendered_stmts.len() > 1
                || rendered_stmts.iter().any(|l| l.contains('\n'))
            {
                return Some(format!("{} {{\n{}\n}}", header, rendered_stmts.join("\n")));
            }
            return Some(format!("{} {{ {} }}", header, rendered_stmts.join("; ")));
        }

        // Expression-bodied arrow: preserve expression semantics in plain English
        let body_translated = self.translate_expr(after_arrow, &arrow_map, None);
        Some(format!("{} returns {}", header, body_translated))
    }

    fn translate_inline_stmt(&self, s: &str, local_map: &mut HashMap<String, String>) -> String {
        let s = s.trim().trim_end_matches(';').trim();
        if starts_with_keyword(s, "if") {
            if let Some(rendered) = self.translate_inline_if(s, local_map) {
                return rendered.trim_end_matches('\n').to_string();
            }
        }
        if starts_with_keyword(s, "for") {
            if let Some(rendered) = self.translate_inline_for(s, local_map) {
                return rendered.trim_end_matches('\n').to_string();
            }
        }
        if let Some(rest) = s
            .strip_prefix("const ")
            .or_else(|| s.strip_prefix("let "))
            .or_else(|| s.strip_prefix("var "))
            && let Some(eq) = find_plain_assignment(rest)
        {
            let lhs = rest[..eq].trim();
            let rhs = rest[eq + 1..].trim();
            let (raw_var, ty_ann) = if let Some((v, t)) = split_colon_top_level(lhs) {
                (v.trim(), Some(map_ts_type(t.trim(), local_map)))
            } else {
                (lhs, None)
            };
            if !raw_var.starts_with('{') && !raw_var.starts_with('[') {
                let cname = to_clarity_ts_value_name(raw_var);
                let expr = self.translate_expr(rhs, local_map, None);
                local_map.insert(raw_var.to_string(), cname.clone());
                return match ty_ann {
                    Some(ty) => format!("let {}: {} = {}", cname, ty, expr),
                    None => format!("let {} = {}", cname, expr),
                };
            }
        }
        if s == "return" {
            return "return".to_string();
        }
        if let Some(rest) = s.strip_prefix("return ") {
            return format!("return {}", self.translate_expr(rest.trim(), local_map, None));
        }
        if starts_with_keyword(s, "throw") {
            let rest = s["throw".len()..].trim();
            let payload = if let Some(inner) = rest.strip_prefix("new Error(").and_then(|r| r.strip_suffix(')')) {
                self.translate_expr(inner.trim(), local_map, None)
            } else {
                self.translate_expr(rest, local_map, None)
            };
            return format!("throw {}", payload);
        }
        if let Some(lhs) = s.strip_suffix("++") {
            let var = self.translate_expr(lhs.trim(), local_map, None);
            return format!("increase {} by 1", var);
        }
        if let Some(lhs) = s.strip_suffix("--") {
            let var = self.translate_expr(lhs.trim(), local_map, None);
            return format!("decrease {} by 1", var);
        }
        for op in ["+=", "-=", "*=", "/="] {
            if let Some((lhs, rhs)) = s.split_once(op) {
                let target = self.translate_expr(lhs.trim(), local_map, None);
                let val = self.translate_expr(rhs.trim(), local_map, None);
                return format_compound_assignment_stmt(&target, op, &val);
            }
        }
        if let Some(eq) = find_plain_assignment(s) {
            let lhs = self.translate_expr(s[..eq].trim(), local_map, None);
            let rhs = self.translate_expr(s[eq + 1..].trim(), local_map, None);
            return format_assignment_stmt(&lhs, &rhs);
        }
        self.translate_expr(s, local_map, None)
    }

    fn translate_inline_if(&self, s: &str, local_map: &mut HashMap<String, String>) -> Option<String> {
        let mut branches: Vec<(Option<String>, String)> = Vec::new();
        let mut cursor = s.trim();
        let mut first = true;
        loop {
            if first {
                cursor = cursor.strip_prefix("if")?.trim_start();
            } else if let Some(after_else) = cursor.strip_prefix("else") {
                let after_else = after_else.trim_start();
                if let Some(after_if) = after_else.strip_prefix("if") {
                    cursor = after_if.trim_start();
                } else {
                    let body_raw = if after_else.starts_with('{') {
                        let rb = find_matching_delim(after_else, 0, b'{', b'}')?;
                        &after_else[1..rb]
                    } else {
                        after_else
                    };
                    let inner: Vec<String> = split_block_statements(body_raw)
                        .into_iter()
                        .map(|st| self.translate_inline_stmt(&st, local_map))
                        .collect();
                    branches.push((None, inner.join("\n")));
                    return Some(format_if_branch_chain(&branches));
                }
            } else {
                return Some(format_if_branch_chain(&branches));
            }
            let lp = cursor.find('(')?;
            let rp = find_matching_delim(cursor, lp, b'(', b')')?;
            let cond = self.translate_expr(&cursor[lp + 1..rp], local_map, None);
            let after_cond = cursor[rp + 1..].trim_start();
            let (body_raw, rest_after) = if after_cond.starts_with('{') {
                let rb = find_matching_delim(after_cond, 0, b'{', b'}')?;
                (&after_cond[1..rb], after_cond[rb + 1..].trim_start())
            } else {
                (after_cond, "")
            };
            let inner: Vec<String> = split_block_statements(body_raw)
                .into_iter()
                .map(|st| self.translate_inline_stmt(&st, local_map))
                .collect();
            branches.push((Some(cond), inner.join("\n")));
            cursor = rest_after;
            first = false;
            if cursor.is_empty() {
                return Some(format_if_branch_chain(&branches));
            }
        }
    }

    fn translate_inline_for(&self, s: &str, local_map: &mut HashMap<String, String>) -> Option<String> {
        let rest = s.strip_prefix("for")?.trim_start();
        let (is_await, rest) = if let Some(after) = rest.strip_prefix("await") {
            (true, after.trim_start())
        } else {
            (false, rest)
        };
        let lp = rest.find('(')?;
        let rp = find_matching_delim(rest, lp, b'(', b')')?;
        let header = rest[lp + 1..rp].trim();
        let after_rp = rest[rp + 1..].trim_start();
        let lb = after_rp.find('{')?;
        let rb = find_matching_delim(after_rp, lb, b'{', b'}')?;
        let body = &after_rp[lb + 1..rb];
        if let Some((lhs, rhs)) = header.split_once(" of ") {
            let raw_var = lhs
                .trim()
                .strip_prefix("const ")
                .or_else(|| lhs.trim().strip_prefix("let "))
                .or_else(|| lhs.trim().strip_prefix("var "))
                .unwrap_or(lhs.trim())
                .trim();
            let cvar = to_clarity_value_name(raw_var);
            let iter_expr = self.translate_expr(rhs.trim(), local_map, None);
            local_map.insert(raw_var.to_string(), cvar.clone());
            let inner: Vec<String> = split_block_statements(body)
                .into_iter()
                .map(|st| self.translate_inline_stmt(&st, local_map))
                .collect();
            let kw = if is_await { "wait for each" } else { "for each" };
            let mut out = format!("{} {} in {} {{\n", kw, cvar, iter_expr);
            out.push_str(&indent_lines(&inner.join("\n"), 4));
            out.push_str("}\n");
            return Some(out);
        }
        None
    }

    fn translate_try_catch(
        &mut self,
        s: &str,
        local_map: &mut HashMap<String, String>,
        is_generator: bool,
        is_fallible: bool,
        ret_record_hint: Option<&str>,
        base_line: usize,
    ) -> Option<String> {
        let rest = s.strip_prefix("try")?.trim_start();
        let lb = rest.find('{')?;
        let rb = find_matching_delim(rest, lb, b'{', b'}')?;
        let try_body = self.translate_block(
            &rest[lb + 1..rb],
            local_map,
            is_generator,
            is_fallible,
            ret_record_hint,
            base_line,
        );
        let mut out = String::from("try {\n");
        out.push_str(&indent_lines(&try_body, 4));
        out.push('}');

        let mut after_try = rest[rb + 1..].trim_start();
        if let Some(after_catch) = after_try.strip_prefix("catch") {
            let mut cur = after_catch.trim_start();
            let mut err_var = "err".to_string();
            let mut catch_map = local_map.clone();
            if cur.starts_with('(')
                && let Some(rp) = find_matching_delim(cur, 0, b'(', b')')
            {
                let raw_err = cur[1..rp].split(':').next().unwrap_or("err").trim();
                if !raw_err.is_empty() {
                    err_var = to_clarity_value_name(raw_err);
                    catch_map.insert(raw_err.to_string(), err_var.clone());
                }
                cur = cur[rp + 1..].trim_start();
            }
            if let Some(clb) = cur.find('{')
                && let Some(crb) = find_matching_delim(cur, clb, b'{', b'}')
            {
                let catch_body = self.translate_block(
                    &cur[clb + 1..crb],
                    &mut catch_map,
                    is_generator,
                    is_fallible,
                    ret_record_hint,
                    base_line,
                );
                out.push_str(&format!(" catch ({}) {{\n", err_var));
                out.push_str(&indent_lines(&catch_body, 4));
                out.push('}');
                after_try = cur[crb + 1..].trim_start();
            }
        }
        if let Some(after_fin) = after_try.strip_prefix("finally") {
            let cur = after_fin.trim_start();
            if let Some(flb) = cur.find('{')
                && let Some(frb) = find_matching_delim(cur, flb, b'{', b'}')
            {
                let fin_body = self.translate_block(
                    &cur[flb + 1..frb],
                    local_map,
                    is_generator,
                    is_fallible,
                    ret_record_hint,
                    base_line,
                );
                out.push_str(" finally {\n");
                out.push_str(&indent_lines(&fin_body, 4));
                out.push('}');
            }
        }
        out.push('\n');
        Some(out)
    }

    fn try_translate_test_block(
        &mut self,
        rest: &str,
        local_map: &mut HashMap<String, String>,
        base_line: usize,
    ) -> Option<(String, usize)> {
        let candidates: &[(&str, &str, bool)] = &[
            ("describe.only", "suite", true),
            ("describe.skip", "skipped suite", true),
            ("describe", "suite", true),
            ("it.only", "test", true),
            ("it.skip", "skipped test", true),
            ("it", "test", true),
            ("test.only", "test", true),
            ("test.skip", "skipped test", true),
            ("test", "test", true),
            ("beforeEach", "before each", false),
            ("afterEach", "after each", false),
            ("beforeAll", "before all", false),
            ("afterAll", "after all", false),
        ];

        let mut matched: Option<(&str, bool, usize)> = None;
        for (prefix, label, has_title) in candidates {
            if let Some(after) = rest.strip_prefix(prefix) {
                let trimmed = after.trim_start();
                if trimmed.starts_with('(') {
                    let lp = rest.len() - trimmed.len();
                    matched = Some((label, *has_title, lp));
                    break;
                }
            }
        }
        let (label, has_title, lp) = matched?;
        let rp = find_matching_delim(rest, lp, b'(', b')')?;
        let args = split_top_level(&rest[lp + 1..rp], ',', true);

        let (title_opt, cb_raw) = if has_title {
            if args.len() < 2 {
                return None;
            }
            let title = self.translate_expr(args[0].trim(), local_map, None);
            (Some(title), args[1].trim())
        } else {
            if args.is_empty() {
                return None;
            }
            (None, args[0].trim())
        };

        let (is_async, after_async) = if starts_with_keyword(cb_raw, "async") {
            (true, cb_raw["async".len()..].trim_start())
        } else {
            (false, cb_raw)
        };

        // Parse callback: `(...) => { ... }`, `(...) => expr`, `x => ...`, or `function(...) { ... }`
        let (body_block, is_expr_body) = if after_async.starts_with('(') {
            let cb_rp = find_matching_delim(after_async, 0, b'(', b')')?;
            let after_cb_rp = after_async[cb_rp + 1..].trim_start();
            let arrow = after_cb_rp.find("=>")?;
            let rhs = after_cb_rp[arrow + 2..].trim_start();
            if rhs.starts_with('{') {
                let rb = find_matching_delim(rhs, 0, b'{', b'}')?;
                (&rhs[1..rb], false)
            } else {
                (rhs, true)
            }
        } else if starts_with_keyword(after_async, "function") {
            let fn_lp = after_async.find('(')?;
            let fn_rp = find_matching_delim(after_async, fn_lp, b'(', b')')?;
            let lb_rel = find_fn_body_brace(&after_async[fn_rp + 1..])?;
            let lb = fn_rp + 1 + lb_rel;
            let rb = find_matching_delim(after_async, lb, b'{', b'}')?;
            (&after_async[lb + 1..rb], false)
        } else if let Some(arrow) = find_top_level(after_async, "=>") {
            let rhs = after_async[arrow + 2..].trim_start();
            if rhs.starts_with('{') {
                let rb = find_matching_delim(rhs, 0, b'{', b'}')?;
                (&rhs[1..rb], false)
            } else {
                (rhs, true)
            }
        } else {
            return None;
        };

        let mut inner_map = local_map.clone();
        let translated = if is_expr_body {
            format!("{}\n", self.translate_expr(body_block, &inner_map, None))
        } else {
            self.translate_block(body_block, &mut inner_map, false, false, None, base_line)
        };

        let async_kw = if is_async { "async " } else { "" };
        let header = match title_opt {
            Some(t) => format!("{}{} {}", async_kw, label, t),
            None => format!("{}{}", async_kw, label),
        };
        let mut out = format!("{} {{\n", header);
        out.push_str(&indent_lines(&translated, 4));
        out.push_str("}\n");

        let mut consumed = rp + 1;
        if rest.as_bytes().get(consumed) == Some(&b';') {
            consumed += 1;
        }
        Some((out, consumed))
    }

    /// Translates `(expr as Type)?.prop` / `(expr as Type).prop` into goal-first prose:
    /// ```clarity
    /// get tridensRetry (or none)
    ///     from err.config as optional RetryableRequestConfig
    /// ```
    fn try_translate_cast_member_access(
        &self,
        s: &str,
        local_map: &HashMap<String, String>,
    ) -> Option<String> {
        if !s.starts_with('(') {
            return None;
        }
        let close = find_matching_delim(s, 0, b'(', b')')?;
        let after = s[close + 1..].trim();
        let (is_optional, rest_after_dot) = if let Some(r) = after.strip_prefix("?.") {
            (true, r.trim())
        } else if let Some(r) = after.strip_prefix('.') {
            (false, r.trim())
        } else {
            return None;
        };
        if rest_after_dot.is_empty() {
            return None;
        }
        let inner = s[1..close].trim();
        let as_pos = find_top_level(inner, " as ")?;
        let lhs_raw = inner[..as_pos].trim();
        let rhs_raw = inner[as_pos + 4..].trim();
        if lhs_raw.is_empty() || rhs_raw.is_empty() || !looks_like_ts_cast_type(rhs_raw) {
            return None;
        }

        // Split optional trailing `?? fallback` at top level
        let (member_raw, default_raw) = if let Some(qq) = find_top_level(rest_after_dot, "??") {
            (rest_after_dot[..qq].trim(), Some(rest_after_dot[qq + 2..].trim()))
        } else {
            (rest_after_dot, None)
        };

        // Only match clean property paths (`tridensRetry` or `tridensRetry?.retryOn429`),
        // not calls or compound comparisons.
        if member_raw.is_empty()
            || !member_raw
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'$' | b'.' | b'?'))
        {
            return None;
        }
        let has_opt_chain = is_optional || member_raw.contains("?.");
        let segments: Vec<String> = member_raw
            .replace("?.", ".")
            .split('.')
            .filter(|seg| !seg.is_empty())
            .map(to_clarity_ts_member_name)
            .collect();
        if segments.is_empty() {
            return None;
        }
        let member_path = segments.join(".");

        let fallback = if let Some(def) = default_raw {
            format!(" (or default {})", self.translate_expr(def, local_map, None))
        } else if has_opt_chain {
            " (or none)".to_string()
        } else {
            String::new()
        };

        let lhs = self.translate_expr(lhs_raw, local_map, None);
        let ty = if rhs_raw == "const" {
            "constant".to_string()
        } else {
            map_ts_type(rhs_raw, local_map)
        };
        Some(format!(
            "get {}{}\n    from {} as {}",
            member_path, fallback, lhs, ty
        ))
    }

    /// Rewrites parenthesized TypeScript type assertions `(expr as Type)` inside larger
    /// expressions into readable plain-English casts `(expr as optional Type)` without dropping them.
    fn translate_parenthesized_ts_as(
        &self,
        s: &str,
        local_map: &HashMap<String, String>,
    ) -> String {
        let bytes = s.as_bytes();
        let mut out = String::with_capacity(s.len());
        let mut i = 0usize;
        while i < bytes.len() {
            let b = bytes[i];
            if b == b'"' || b == b'\'' || b == b'`' {
                let q = b;
                let start = i;
                i += 1;
                while i < bytes.len() {
                    if bytes[i] == b'\\' && q != b'`' && i + 1 < bytes.len() {
                        i += 2;
                        continue;
                    }
                    if bytes[i] == q {
                        i += 1;
                        break;
                    }
                    i += 1;
                }
                out.push_str(&s[start..i]);
                continue;
            }
            if b == b'('
                && let Some(close) = find_matching_delim(s, i, b'(', b')')
            {
                let inner = s[i + 1..close].trim();
                if find_top_level(inner, ",").is_none()
                    && find_top_level(inner, "=>").is_none()
                    && let Some(as_pos) = find_top_level(inner, " as ")
                {
                    let lhs = inner[..as_pos].trim();
                    let rhs = inner[as_pos + 4..].trim();
                    if !lhs.is_empty() && looks_like_ts_cast_type(rhs) {
                        let translated_lhs = self.translate_expr(lhs, local_map, None);
                        let translated_rhs = if rhs == "const" {
                            "constant".to_string()
                        } else {
                            map_ts_type(rhs, local_map)
                        };
                        out.push('(');
                        out.push_str(&translated_lhs);
                        out.push_str(" as ");
                        out.push_str(&translated_rhs);
                        out.push(')');
                        i = close + 1;
                        continue;
                    }
                }
            }
            let ch = s[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
        }
        out
    }
}

fn looks_like_ts_cast_type(rhs: &str) -> bool {
    !rhs.is_empty()
        && !rhs.contains("&&")
        && !rhs.contains("||")
        && !rhs.contains("=>")
        && (rhs.chars().next().is_some_and(|c| {
            c.is_ascii_uppercase() || matches!(c, '{' | '[' | '(')
        }) || rhs.starts_with("unknown")
            || rhs.starts_with("any")
            || rhs.starts_with("string")
            || rhs.starts_with("number")
            || rhs.starts_with("boolean")
            || rhs.starts_with("readonly ")
            || rhs.starts_with("typeof ")
            || rhs == "const")
}

fn map_ts_return_type(
    raw: &str,
    is_async: bool,
    is_generator: bool,
    ident_map: &HashMap<String, String>,
) -> String {
    let t = raw.trim();
    if is_generator {
        let inner = unwrap_generic(t, "AsyncGenerator")
            .or_else(|| unwrap_generic(t, "AsyncIterable"))
            .or_else(|| unwrap_generic(t, "Generator"))
            .map(|s| split_top_level(s, ',', true).first().copied().unwrap_or(s).trim())
            .unwrap_or(t);
        return format!(" emitting {}", map_ts_type(inner, ident_map));
    }
    let unwrapped = if is_async {
        unwrap_generic(t, "Promise").unwrap_or(t)
    } else {
        t
    };
    let mapped = map_ts_type(unwrapped, ident_map);
    if mapped == "Nothing" {
        String::new()
    } else {
        format!(" returns {}", mapped)
    }
}

pub fn map_ts_type(raw: &str, ident_map: &HashMap<String, String>) -> String {
    let mut t = raw.trim();
    if t.is_empty() {
        return "Nothing".to_string();
    }
    if let Some(after_ro) = t.strip_prefix("readonly ") {
        t = after_ro.trim();
    }

    // Strip redundant outer parens `(A | B)`
    if t.starts_with('(')
        && t.ends_with(')')
        && find_matching_delim(t, 0, b'(', b')') == Some(t.len() - 1)
    {
        return map_ts_type(&t[1..t.len() - 1], ident_map);
    }

    // Template literal type: `` `/api/${Version}/${number}` `` -> `text like "/api/{Version}/{Integer}"`
    if t.starts_with('`') && t.ends_with('`') && t.len() >= 2 {
        return map_ts_template_literal_type(&t[1..t.len() - 1], ident_map);
    }

    // `(typeof xs)[number]` / `Type['objects'][number]` -> `item of ...`
    if let Some(base_arr) = t.strip_suffix("[number]") {
        let mut inner = base_arr.trim();
        if inner.starts_with('(')
            && inner.ends_with(')')
            && find_matching_delim(inner, 0, b'(', b')') == Some(inner.len() - 1)
        {
            inner = inner[1..inner.len() - 1].trim();
        }
        if let Some(target) = inner.strip_prefix("typeof ").map(str::trim) {
            let name = format_dotted_value_ref(target, ident_map);
            return format!("item of {}", name);
        }
        let base_ty = map_ts_type(inner, ident_map);
        return format!("item of {}", base_ty);
    }

    // Indexed access type: `AxiosRequestConfig['signal']`, `PaymentSyncResult['syncStatus']`, `Parameters<typeof fn>[0]`
    if t.ends_with(']')
        && let Some(lb) = find_trailing_index_bracket(t)
        && lb > 0
    {
        let base_raw = t[..lb].trim();
        let idx_raw = t[lb + 1..t.len() - 1].trim();
        if !base_raw.is_empty() && !idx_raw.is_empty() {
            let base_mapped = map_ts_type(base_raw, ident_map);
            if (idx_raw.starts_with('\'') && idx_raw.ends_with('\''))
                || (idx_raw.starts_with('"') && idx_raw.ends_with('"'))
            {
                let prop = to_clarity_ts_member_name(&unquote_js(idx_raw));
                return format!("{}.{}", base_mapped, prop);
            }
            return format!("{}[{}]", base_mapped, idx_raw);
        }
    }

    // `typeof foo` / `typeof vi.fn` -> `type of foo` / `type of vi.fn`
    if let Some(rest) = t.strip_prefix("typeof ") {
        let r = rest.trim();
        let name = format_dotted_value_ref(r, ident_map);
        return format!("type of {}", name);
    }

    // `T | null` / `T | undefined` -> `optional T`, or general union `A | B` -> `A or B`
    let union_parts: Vec<&str> = split_top_level(t, '|', true)
        .into_iter()
        .map(str::trim)
        .filter(|p| !p.is_empty())
        .collect();
    if union_parts.len() >= 2 {
        let non_null: Vec<&str> = union_parts
            .iter()
            .copied()
            .filter(|&p| p != "null" && p != "undefined")
            .collect();
        if non_null.len() == 1 && non_null.len() < union_parts.len() {
            return format_optional_type(&map_ts_type(non_null[0], ident_map));
        }
        let mapped: Vec<String> = union_parts
            .iter()
            .map(|p| map_ts_type(p, ident_map))
            .collect();
        return mapped.join(" or ");
    }

    // Intersection type `A & B` -> `A and B`
    let inter_parts: Vec<&str> = split_top_level(t, '&', true)
        .into_iter()
        .map(str::trim)
        .filter(|p| !p.is_empty())
        .collect();
    if inter_parts.len() >= 2 {
        let mapped: Vec<String> = inter_parts
            .iter()
            .map(|p| map_ts_type(p, ident_map))
            .collect();
        return mapped.join(" and ");
    }

    // Single string literal type `'draft'` / `"synced"` -> `"draft"` / `"synced"`
    if t.len() >= 2
        && ((t.starts_with('\'') && t.ends_with('\''))
            || (t.starts_with('"') && t.ends_with('"')))
    {
        return format!("\"{}\"", unquote_js(t).replace('"', "\\\""));
    }

    // `T[]` -> `List of T` (must run before tuple check so `[string, number][]` works!)
    if let Some(elem) = t.strip_suffix("[]") {
        return format_list_type(&map_ts_type(elem, ident_map));
    }

    // Inline object type `{ token: ITokenResponse; refreshAt: number }`
    if t.starts_with('{')
        && find_matching_delim(t, 0, b'{', b'}') == Some(t.len() - 1)
    {
        let mut fields = Vec::new();
        for raw_f in split_interface_fields(&t[1..t.len() - 1]) {
            let f = raw_f.trim().trim_end_matches([';', ',']).trim();
            if f.is_empty() {
                continue;
            }
            let (is_ro, f) = if let Some(after_ro) = f.strip_prefix("readonly ") {
                (true, after_ro.trim())
            } else {
                (false, f)
            };
            if let Some((k, ty)) = split_colon_top_level(f) {
                let opt = k.trim().ends_with('?');
                let fname = to_clarity_ts_member_name(k.trim().trim_end_matches('?'));
                let mut fty = map_ts_type(ty.trim(), ident_map);
                if opt {
                    fty = format_optional_type(&fty);
                }
                let ro_kw = if is_ro { "readonly " } else { "" };
                fields.push(format!("{}{}: {}", ro_kw, fname, fty));
            }
        }
        return if fields.is_empty() {
            "{}".to_string()
        } else {
            format!("{{ {} }}", fields.join(", "))
        };
    }

    // Tuple type `[string, number]` -> `(Text, Integer)`
    if t.starts_with('[')
        && find_matching_delim(t, 0, b'[', b']') == Some(t.len() - 1)
    {
        let elems: Vec<String> = split_top_level(&t[1..t.len() - 1], ',', true)
            .into_iter()
            .map(str::trim)
            .filter(|e| !e.is_empty())
            .map(|e| {
                // Named tuple element `label: T`
                let ty_part = split_colon_top_level(e).map(|(_, ty)| ty.trim()).unwrap_or(e);
                map_ts_type(ty_part, ident_map)
            })
            .collect();
        if !elems.is_empty() {
            return format!("({})", elems.join(", "));
        }
    }
    if let Some(inner) = unwrap_generic(t, "Array").or_else(|| unwrap_generic(t, "ReadonlyArray")) {
        return format_list_type(&map_ts_type(inner, ident_map));
    }
    if let Some(inner) = unwrap_generic(t, "Set").or_else(|| unwrap_generic(t, "ReadonlySet")) {
        return format_generic_type_usage("Set", &[map_ts_type(inner, ident_map)]);
    }
    if let Some(inner) = unwrap_generic(t, "Map")
        .or_else(|| unwrap_generic(t, "ReadonlyMap"))
        .or_else(|| unwrap_generic(t, "Record"))
    {
        let parts = split_top_level(inner, ',', true);
        if parts.len() == 2 {
            return format!(
                "Map of {} to {}",
                map_ts_type(parts[0], ident_map),
                map_ts_type(parts[1], ident_map)
            );
        }
    }
    if let Some(inner) =
        unwrap_generic(t, "AsyncGenerator").or_else(|| unwrap_generic(t, "AsyncIterable"))
    {
        let first = split_top_level(inner, ',', true)
            .first()
            .copied()
            .unwrap_or(inner);
        return format_generic_type_usage("Stream", &[map_ts_type(first, ident_map)]);
    }

    // Function type `(a: A, b: B) => C` -> `function(A, B) returns C`
    if t.starts_with('(')
        && let Some(rp) = find_matching_delim(t, 0, b'(', b')')
        && let Some(ret) = t[rp + 1..].trim().strip_prefix("=>")
    {
        let params: Vec<String> = split_top_level(&t[1..rp], ',', true)
            .into_iter()
            .filter_map(|p| {
                let p = p.trim();
                if p.is_empty() {
                    return None;
                }
                let ty = split_colon_top_level(p)
                    .map(|(_, ty)| ty.trim())
                    .unwrap_or(p);
                Some(map_ts_type(ty, ident_map))
            })
            .collect();
        return format!(
            "function({}) returns {}",
            params.join(", "),
            map_ts_type(ret.trim(), ident_map)
        );
    }

    match t {
        "string" => "Text".to_string(),
        "boolean" | "true" | "false" => "Boolean".to_string(),
        "number" | "bigint" => "Integer".to_string(),
        "void" | "undefined" | "never" => "Nothing".to_string(),
        "any" | "unknown" => "Any".to_string(),
        "object" => "Map of Text to Any".to_string(),
        other => {
            if let Some(mapped) = ident_map.get(other) {
                mapped.clone()
            } else if let Some(la) = other.find('<')
                && other.ends_with('>')
            {
                let base_raw = other[..la].trim();
                let base = map_ts_type_ident(base_raw, ident_map);
                let inner = &other[la + 1..other.len() - 1];
                let args: Vec<String> = split_top_level(inner, ',', true)
                    .into_iter()
                    .map(str::trim)
                    .filter(|a| !a.is_empty())
                    .map(|a| map_ts_type(a, ident_map))
                    .collect();
                format_generic_type_usage(&base, &args)
            } else {
                let base = other.split('<').next().unwrap_or(other).trim();
                map_ts_type_ident(base, ident_map)
            }
        }
    }
}

fn map_ts_template_literal_type(body: &str, ident_map: &HashMap<String, String>) -> String {
    let bytes = body.as_bytes();
    let mut out = String::from("text like \"");
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'$' && bytes.get(i + 1) == Some(&b'{') {
            if let Some(close) = find_matching_delim(body, i + 1, b'{', b'}') {
                let inner = body[i + 2..close].trim();
                out.push('{');
                out.push_str(&map_ts_type(inner, ident_map));
                out.push('}');
                i = close + 1;
                continue;
            }
        }
        match bytes[i] {
            b'"' => out.push_str("\\\""),
            b'{' => out.push_str("{{"),
            b'}' => out.push_str("}}"),
            _ => {
                let ch = body[i..].chars().next().unwrap();
                out.push(ch);
                i += ch.len_utf8();
                continue;
            }
        }
        i += 1;
    }
    out.push('"');
    out
}

/// Parses an interface or class header into `(name, generic_params, extends_types, implements_types)`.
fn parse_ts_type_header<'a>(
    header: &'a str,
) -> Option<(
    &'a str,
    Vec<(String, Option<String>)>,
    Vec<&'a str>,
    Vec<&'a str>,
)> {
    let h = header.trim();
    let bytes = h.as_bytes();
    let mut i = 0usize;
    while i < bytes.len()
        && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'$')
    {
        i += 1;
    }
    if i == 0 {
        return None;
    }
    let raw_name = &h[..i];
    while i < bytes.len() && bytes[i].is_ascii_whitespace() {
        i += 1;
    }
    let type_params = if bytes.get(i) == Some(&b'<') {
        let end = skip_balanced_angles(h, i)?;
        let tp = extract_ts_generic_params(&h[i..end]);
        i = end;
        tp
    } else {
        Vec::new()
    };
    let tail = h[i..].trim();
    let mut extends_list = Vec::new();
    let mut implements_list = Vec::new();
    if starts_with_keyword(tail, "extends") {
        let after_ext = tail["extends".len()..].trim();
        let (ext_part, impl_part) = if let Some(impl_idx) = find_top_level(after_ext, " implements ")
        {
            (
                after_ext[..impl_idx].trim(),
                Some(after_ext[impl_idx + " implements ".len()..].trim()),
            )
        } else {
            (after_ext, None)
        };
        for item in split_top_level(ext_part, ',', true) {
            let t = item.trim();
            if !t.is_empty() {
                extends_list.push(t);
            }
        }
        if let Some(ip) = impl_part {
            for item in split_top_level(ip, ',', true) {
                let t = item.trim();
                if !t.is_empty() {
                    implements_list.push(t);
                }
            }
        }
    } else if starts_with_keyword(tail, "implements") {
        let after_impl = tail["implements".len()..].trim();
        for item in split_top_level(after_impl, ',', true) {
            let t = item.trim();
            if !t.is_empty() {
                implements_list.push(t);
            }
        }
    }
    Some((raw_name, type_params, extends_list, implements_list))
}

fn extract_ts_generic_params(header: &str) -> Vec<(String, Option<String>)> {
    let Some(la) = header.find('<') else {
        return Vec::new();
    };
    let Some(end) = skip_balanced_angles(header, la) else {
        return Vec::new();
    };
    let inner = &header[la + 1..end - 1];
    split_top_level(inner, ',', true)
        .into_iter()
        .filter_map(|p| {
            let p = p.trim();
            if p.is_empty() {
                return None;
            }
            if let Some(ext_pos) = find_top_level(p, " extends ") {
                let name = p[..ext_pos].trim();
                let rest = p[ext_pos + " extends ".len()..].trim();
                if name.is_empty() {
                    None
                } else {
                    Some((name.to_string(), Some(rest.to_string())))
                }
            } else {
                let name = p.split([' ', '=', ':']).next()?.trim();
                if name.is_empty() {
                    None
                } else {
                    Some((name.to_string(), None))
                }
            }
        })
        .collect()
}

fn format_ts_generic_param(
    name: &str,
    bound: Option<&str>,
    ident_map: &HashMap<String, String>,
) -> String {
    match bound {
        Some(raw_bound) if !raw_bound.trim().is_empty() => {
            let (bound_ty, def_opt) = if let Some(eq) = find_plain_assignment(raw_bound) {
                (raw_bound[..eq].trim(), Some(raw_bound[eq + 1..].trim()))
            } else {
                (raw_bound.trim(), None)
            };
            let mapped = map_ts_type(bound_ty, ident_map);
            match def_opt {
                Some(def_ty) if !def_ty.is_empty() => {
                    format!(
                        "{} (extending {}, default {})",
                        name,
                        mapped,
                        map_ts_type(def_ty, ident_map)
                    )
                }
                _ => format!("{} (extending {})", name, mapped),
            }
        }
        _ => name.to_string(),
    }
}

fn format_clarity_decl_generics(
    params: &[(String, Option<String>)],
    ident_map: &HashMap<String, String>,
) -> String {
    if params.is_empty() {
        return String::new();
    }
    let rendered: Vec<String> = params
        .iter()
        .map(|(n, b)| format_ts_generic_param(n, b.as_deref(), ident_map))
        .collect();
    if rendered.len() == 1 && !rendered[0].contains(' ') {
        format!(" of {}", rendered[0])
    } else {
        format!(" of ({})", rendered.join(", "))
    }
}

fn format_clarity_action_generics(
    params: &[(String, Option<String>)],
    ident_map: &HashMap<String, String>,
) -> String {
    if params.is_empty() {
        return String::new();
    }
    let rendered: Vec<String> = params
        .iter()
        .map(|(n, b)| format_ts_generic_param(n, b.as_deref(), ident_map))
        .collect();
    if rendered.len() == 1 && !rendered[0].contains(' ') {
        format!(" for any {}", rendered[0])
    } else {
        format!(" for any ({})", rendered.join(", "))
    }
}

fn unwrap_generic<'a>(t: &'a str, name: &str) -> Option<&'a str> {
    let rest = t.strip_prefix(name)?.trim_start();
    if rest.starts_with('<') && rest.ends_with('>') {
        Some(&rest[1..rest.len() - 1])
    } else {
        None
    }
}

/// Distinguishes PascalCase TypeScript type names (`LineItem`, `T`) from
/// `SCREAMING_SNAKE_CASE` value constants (`DEFAULT_VISIBLE_COLUMNS`, `MAX_RETRIES`).
fn is_ts_type_ident(raw: &str) -> bool {
    let trimmed = raw.trim();
    let Some(first) = trimmed.chars().next() else {
        return false;
    };
    if !first.is_ascii_uppercase() {
        return false;
    }
    let is_screaming_const = trimmed.len() > 1
        && !trimmed.chars().any(|c| c.is_ascii_lowercase())
        && (trimmed.contains('_') || trimmed.len() >= 3);
    !is_screaming_const
}

fn starts_with_keyword(s: &str, kw: &str) -> bool {
    let Some(rest) = s.strip_prefix(kw) else {
        return false;
    };
    rest.is_empty()
        || rest
            .chars()
            .next()
            .is_some_and(|c| !c.is_ascii_alphanumeric() && c != '_')
}

fn looks_like_ts_object_literal(inner: &str) -> bool {
    let trimmed = inner.trim();
    if trimmed.is_empty() {
        return true;
    }
    if trimmed.contains(';') {
        return false;
    }
    for kw in ["return ", "const ", "let ", "var ", "if ", "if(", "for ", "while ", "throw ", "switch "] {
        if trimmed.starts_with(kw) {
            return false;
        }
    }
    for entry in split_top_level(trimmed, ',', false) {
        let e = entry.trim();
        if e.is_empty() || e.starts_with("...") {
            continue;
        }
        if let Some((k, _)) = split_colon_top_level(e) {
            let kt = k.trim();
            let valid_key = (kt.starts_with('"') && kt.ends_with('"'))
                || (kt.starts_with('\'') && kt.ends_with('\''))
                || (kt.starts_with('[') && kt.ends_with(']'))
                || (!kt.is_empty()
                    && kt
                        .chars()
                        .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$'));
            if !valid_key {
                return false;
            }
        } else if !e
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$')
        {
            return false;
        }
    }
    true
}

fn find_ts_fn_name_and_lparen(cursor: &str) -> Option<(&str, usize)> {
    let bytes = cursor.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'$') {
        i += 1;
    }
    if i == 0 {
        return None;
    }
    let raw_name = &cursor[..i];
    while i < bytes.len() && bytes[i].is_ascii_whitespace() {
        i += 1;
    }
    // Optional generic type parameter list `<T extends { ... }, U = ...>`
    if bytes.get(i) == Some(&b'<') {
        i = skip_balanced_angles(cursor, i)?;
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
    }
    if bytes.get(i) == Some(&b'(') {
        Some((raw_name, i))
    } else {
        None
    }
}

fn parse_ts_method_head(stripped: &str) -> Option<(&str, bool, usize)> {
    let mut cur = stripped;
    let is_async = if starts_with_keyword(cur, "async") {
        cur = cur["async".len()..].trim_start();
        true
    } else {
        false
    };
    if starts_with_keyword(cur, "get") {
        let after = cur["get".len()..].trim_start();
        if !after.starts_with('(') {
            cur = after;
        }
    } else if starts_with_keyword(cur, "set") {
        let after = cur["set".len()..].trim_start();
        if !after.starts_with('(') {
            cur = after;
        }
    }
    let offset = stripped.len() - cur.len();
    let (raw_name, lp_rel) = find_ts_fn_name_and_lparen(cur)?;
    Some((raw_name, is_async, offset + lp_rel))
}

fn skip_balanced_angles(s: &str, start: usize) -> Option<usize> {
    let bytes = s.as_bytes();
    if bytes.get(start) != Some(&b'<') {
        return None;
    }
    let mut angle = 0usize;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    let mut i = start;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' || b == b'\'' || b == b'`' {
            let q = b;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && q != b'`' && i + 1 < bytes.len() {
                    i += 2;
                    continue;
                }
                if bytes[i] == q {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        match b {
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => bracket += 1,
            b']' => bracket = bracket.saturating_sub(1),
            b'{' => brace += 1,
            b'}' => brace = brace.saturating_sub(1),
            b'<' if paren == 0 && bracket == 0 && brace == 0 => angle += 1,
            b'>' if paren == 0 && bracket == 0 && brace == 0 => {
                // Skip `=>` inside function type annotations
                if i > 0 && bytes[i - 1] == b'=' {
                    i += 1;
                    continue;
                }
                angle = angle.saturating_sub(1);
                if angle == 0 {
                    return Some(i + 1);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn find_fn_body_brace(after_rp: &str) -> Option<usize> {
    let bytes = after_rp.as_bytes();
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut angle = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' || b == b'\'' || b == b'`' {
            let q = b;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && q != b'`' && i + 1 < bytes.len() {
                    i += 2;
                    continue;
                }
                if bytes[i] == q {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        match b {
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => bracket += 1,
            b']' => bracket = bracket.saturating_sub(1),
            b'<' if paren == 0 && bracket == 0 => angle += 1,
            b'>' if paren == 0 && bracket == 0 => {
                if i > 0 && bytes[i - 1] == b'=' {
                    i += 1;
                    continue;
                }
                angle = angle.saturating_sub(1);
            }
            b';' if paren == 0 && bracket == 0 && angle == 0 => return None,
            b'{' if paren == 0 && bracket == 0 && angle == 0 => {
                // Check if this `{ ... }` is an inline object return type followed by another `{`, `|`, `&`, or `[`
                if let Some(rb) = find_matching_delim(after_rp, i, b'{', b'}') {
                    let tail = after_rp[rb + 1..].trim_start();
                    if tail.starts_with('{')
                        || tail.starts_with('|')
                        || tail.starts_with('&')
                        || tail.starts_with('[')
                    {
                        i = rb + 1;
                        continue;
                    }
                }
                return Some(i);
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn parse_ts_decorator(rest: &str) -> (String, usize) {
    let after_at = &rest[1..];
    let mut end = 0;
    for (i, ch) in after_at.char_indices() {
        if ch.is_ascii_alphanumeric() || ch == '_' || ch == '.' {
            end = i + ch.len_utf8();
        } else {
            break;
        }
    }
    let name = &after_at[..end];
    let after_name = &after_at[end..];
    if after_name.starts_with('(')
        && let Some(rp) = find_matching_delim(after_name, 0, b'(', b')')
    {
        let args = &after_name[..=rp];
        return (format!("{}{}", name, args), 1 + end + rp + 1);
    }
    (name.to_string(), 1 + end)
}

fn find_stmt_end(s: &str) -> usize {
    let bytes = s.as_bytes();
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' || b == b'\'' || b == b'`' {
            let q = b;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && q != b'`' && i + 1 < bytes.len() {
                    i += 2;
                    continue;
                }
                if bytes[i] == q {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        match b {
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => bracket += 1,
            b']' => bracket = bracket.saturating_sub(1),
            b'{' => brace += 1,
            b'}' => brace = brace.saturating_sub(1),
            b';' if paren == 0 && bracket == 0 && brace == 0 => return i + 1,
            b'\n' if paren == 0 && bracket == 0 && brace == 0 => {
                let next = s[i + 1..].trim_start();
                if !next.starts_with('.')
                    && !next.starts_with("?.")
                    && !next.starts_with("??")
                    && !next.starts_with("&&")
                    && !next.starts_with("||")
                    && !next.starts_with('?')
                    && !next.starts_with(':')
                {
                    return i + 1;
                }
            }
            _ => {}
        }
        i += 1;
    }
    s.len()
}

fn find_type_decl_end(s: &str) -> usize {
    let bytes = s.as_bytes();
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' || b == b'\'' || b == b'`' {
            let q = b;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && q != b'`' && i + 1 < bytes.len() {
                    i += 2;
                    continue;
                }
                if bytes[i] == q {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        match b {
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => bracket += 1,
            b']' => bracket = bracket.saturating_sub(1),
            b'{' => brace += 1,
            b'}' => brace = brace.saturating_sub(1),
            b';' if paren == 0 && bracket == 0 && brace == 0 => return i + 1,
            b'\n' if paren == 0 && bracket == 0 && brace == 0 => {
                let next = s[i + 1..].trim_start();
                if !next.starts_with('|') && !next.starts_with('&') {
                    return i + 1;
                }
            }
            _ => {}
        }
        i += 1;
    }
    s.len()
}

fn split_interface_fields(body: &str) -> Vec<&str> {
    let mut out = Vec::new();
    for line in split_top_level(body, ';', true) {
        for sub in split_top_level(line, '\n', true) {
            if !sub.trim().is_empty() {
                out.push(sub);
            }
        }
    }
    out
}

fn split_colon_top_level(s: &str) -> Option<(&str, &str)> {
    let pos = find_top_level(s, ":")?;
    Some((&s[..pos], &s[pos + 1..]))
}

fn unquote_js(s: &str) -> String {
    let t = s.trim();
    if t.len() >= 2
        && ((t.starts_with('"') && t.ends_with('"'))
            || (t.starts_with('\'') && t.ends_with('\'')))
    {
        t[1..t.len() - 1].to_string()
    } else {
        t.to_string()
    }
}

fn strip_ts_import_ext(path: &str) -> String {
    for ext in [".ts", ".mts", ".cts", ".js", ".mjs", ".cjs"] {
        if let Some(stripped) = path.strip_suffix(ext) {
            return stripped.to_string();
        }
    }
    path.to_string()
}

fn truncate_snippet(s: &str) -> String {
    let one_line = s.replace('\n', " ");
    if one_line.len() > 80 {
        format!("{}...", &one_line[..80])
    } else {
        one_line
    }
}

fn format_ts_reexport(stmt: &str) -> String {
    let compact: String = stmt.split_whitespace().collect::<Vec<_>>().join(" ");
    let compact = compact
        .replace(", }", " }")
        .replace(",}", " }");
    if let Some(rest) = compact.strip_prefix("export ") {
        let rest = rest.trim();
        if let Some((left, right)) = rest.split_once(" from ") {
            let clean_mod = unquote_js(right.trim());
            let items = left.trim().strip_prefix("type ").unwrap_or(left.trim()).trim();
            return format!("public use {} from \"{}\"", items, clean_mod);
        }
    }
    format!("// {}", compact)
}

/// Maps a TypeScript type identifier while preserving qualified/namespaced paths
/// such as `z.infer`, `React.ReactNode`, and `NodeJS.Timeout` intact.
fn map_ts_type_ident(raw: &str, ident_map: &HashMap<String, String>) -> String {
    if let Some(mapped) = ident_map.get(raw) {
        return mapped.clone();
    }
    if raw.contains('.') {
        return raw
            .split('.')
            .enumerate()
            .map(|(i, seg)| {
                let s = seg.trim();
                if i == 0 {
                    ident_map.get(s).cloned().unwrap_or_else(|| s.to_string())
                } else {
                    s.to_string()
                }
            })
            .collect::<Vec<_>>()
            .join(".");
    }
    to_clarity_type_name(raw)
}

/// Returns true if `s` contains a TypeScript ternary `?` outside string literals
/// (ignoring optional chaining `?.` / `?[`, nullish coalescing `??`, and optional
/// parameter markers `?:` / `?,` / `?)`).
fn contains_ternary_question(s: &str) -> bool {
    let bytes = s.as_bytes();
    let mut i = 0usize;
    let mut saw_q = false;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' || b == b'\'' || b == b'`' {
            let q = b;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && q != b'`' && i + 1 < bytes.len() {
                    i += 2;
                    continue;
                }
                if bytes[i] == q {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        if b == b'?' {
            let prev = i.checked_sub(1).and_then(|p| bytes.get(p)).copied();
            let next = bytes.get(i + 1).copied();
            let is_non_ternary = prev == Some(b'?')
                || matches!(next, Some(b'.' | b'?' | b'[' | b'(' | b':' | b',' | b')'));
            if !is_non_ternary {
                saw_q = true;
            }
        } else if b == b':' && saw_q {
            return true;
        }
        i += 1;
    }
    false
}

fn format_dotted_value_ref(raw: &str, ident_map: &HashMap<String, String>) -> String {
    if let Some(mapped) = ident_map.get(raw) {
        return mapped.clone();
    }
    if raw.contains('.') {
        return raw
            .split('.')
            .enumerate()
            .map(|(i, seg)| {
                let s = seg.trim();
                if i == 0 {
                    ident_map
                        .get(s)
                        .cloned()
                        .unwrap_or_else(|| to_clarity_ts_value_name(s))
                } else {
                    to_clarity_ts_member_name(s)
                }
            })
            .collect::<Vec<_>>()
            .join(".");
    }
    to_clarity_ts_value_name(raw)
}

fn find_trailing_index_bracket(t: &str) -> Option<usize> {
    let bytes = t.as_bytes();
    if bytes.last() != Some(&b']') {
        return None;
    }
    let mut depth = 0usize;
    for i in (0..bytes.len()).rev() {
        match bytes[i] {
            b']' => depth += 1,
            b'[' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

fn collapse_multiline_chain_noise(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let lines: Vec<&str> = s.lines().collect();
    for (idx, line) in lines.iter().enumerate() {
        let trimmed = line.trim();
        if idx > 0 && (trimmed.starts_with("?.") || trimmed.starts_with('.')) {
            out.push_str(trimmed);
        } else {
            if idx > 0 {
                out.push('\n');
            }
            out.push_str(line);
        }
    }
    out
}

fn is_non_map_get_call(lhs: &str, arg: &str) -> bool {
    let lower_lhs = lhs.to_ascii_lowercase();
    let last_seg = lower_lhs.rsplit('.').next().unwrap_or(&lower_lhs);
    if matches!(
        last_seg,
        "module"
            | "app"
            | "http"
            | "axios"
            | "client"
            | "router"
            | "reflector"
            | "config"
            | "configservice"
            | "httpservice"
            | "axiosinstance"
    ) || last_seg.ends_with("service")
        || last_seg.ends_with("client")
        || last_seg.ends_with("adapter")
        || last_seg.ends_with("module")
        || last_seg.ends_with("instance")
    {
        return true;
    }
    arg.chars().next().is_some_and(|c| c.is_ascii_uppercase())
        && arg.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// Lowers portable JS `Math.trunc(...)` calls to Clarity integer expressions (Clarity's `Integer / Integer`
/// already truncates toward zero across TypeScript, Go, and Rust).
fn lower_ts_math_calls(s: &str) -> String {
    if !s.contains("Math.trunc(") {
        return s.to_string();
    }
    let bytes = s.as_bytes();
    let mut out = String::with_capacity(s.len());
    let mut i = 0usize;
    let mut in_quote: Option<u8> = None;
    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = in_quote {
            out.push(b as char);
            if b == b'\\' && i + 1 < bytes.len() {
                out.push(bytes[i + 1] as char);
                i += 2;
                continue;
            }
            if b == q {
                in_quote = None;
            }
            i += 1;
            continue;
        }
        if matches!(b, b'"' | b'\'' | b'`') {
            in_quote = Some(b);
            out.push(b as char);
            i += 1;
            continue;
        }
        let prev_is_ident = i > 0
            && (bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_' || bytes[i - 1] == b'.');
        if !prev_is_ident
            && s[i..].starts_with("Math.trunc(")
            && let Some(close) = find_matching_delim(s, i + "Math.trunc".len(), b'(', b')')
        {
            let inner = s[i + "Math.trunc(".len()..close].trim();
            let lowered_inner = lower_ts_math_calls(inner);
            out.push('(');
            out.push_str(&lowered_inner);
            out.push(')');
            i = close + 1;
            continue;
        }
        let ch = s[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

impl TsMigrator {
    fn has_fs_usage(&self) -> bool {
        self.node_ns_aliases.values().any(|&c| c == "node:fs")
            || self.node_direct_imports.values().any(|(c, _)| *c == "node:fs")
            || self.used_node_imports.borrow().contains_key("node:fs")
    }

    fn use_node_fn(&self, canonical: &'static str, export_name: &str) -> String {
        let mut map = self.used_node_imports.borrow_mut();
        if let Some(existing) = map.get(canonical).and_then(|m| m.get(export_name)) {
            return existing.clone();
        }
        let name_taken_elsewhere = map
            .iter()
            .any(|(&mod_c, entries)| mod_c != canonical && entries.values().any(|a| a == export_name))
            || self.ident_map.values().any(|v| v == export_name)
            || self.declared_local_names.contains(export_name);
        let local_alias = if !name_taken_elsewhere {
            export_name.to_string()
        } else {
            let short = canonical.strip_prefix("node:").unwrap_or(canonical);
            let short_cap = capitalize_ascii(short);
            let fn_cap = capitalize_ascii(export_name);
            format!("node{}{}", short_cap, fn_cap)
        };
        map.entry(canonical)
            .or_default()
            .insert(export_name.to_string(), local_alias.clone());
        local_alias
    }

    fn register_node_import_spec(&mut self, canonical: &'static str, spec: &str) {
        let spec = spec.trim();
        if spec.starts_with('{') && spec.ends_with('}') {
            self.register_node_named_imports(canonical, &spec[1..spec.len() - 1], false);
            return;
        }
        if let Some(ns) = spec.strip_prefix("* as ") {
            let alias = ns.trim();
            if !alias.is_empty() {
                self.node_ns_aliases.insert(alias.to_string(), canonical);
            }
            return;
        }
        // Mixed default + named: `import path, { join, basename } from "node:path"`
        if let Some(brace_idx) = spec.find('{')
            && spec.ends_with('}')
        {
            let def_part = spec[..brace_idx].trim().trim_end_matches(',').trim();
            if !def_part.is_empty() {
                self.node_ns_aliases.insert(def_part.to_string(), canonical);
            }
            self.register_node_named_imports(
                canonical,
                &spec[brace_idx + 1..spec.len() - 1],
                false,
            );
            return;
        }
        // Default import: `import fs from "node:fs"`
        let alias = spec.split(',').next().unwrap_or(spec).trim();
        if !alias.is_empty() {
            self.node_ns_aliases.insert(alias.to_string(), canonical);
        }
    }

    fn register_node_named_imports(
        &mut self,
        canonical: &'static str,
        inner: &str,
        cjs_colon_alias: bool,
    ) {
        let spec_def = crate::node_compat::node_builtin_spec(canonical, 0);
        for item in inner.split(',') {
            let item = item.trim();
            if item.is_empty() {
                continue;
            }
            let item = item.strip_prefix("type ").map(str::trim).unwrap_or(item);
            let (orig, alias) = if cjs_colon_alias {
                if let Some((k, v)) = item.split_once(':') {
                    (k.trim(), v.trim())
                } else {
                    (item, item)
                }
            } else if let Some((k, v)) = item.split_once(" as ") {
                (k.trim(), v.trim())
            } else {
                (item, item)
            };
            if orig.is_empty() || alias.is_empty() {
                continue;
            }
            self.node_direct_imports
                .insert(alias.to_string(), (canonical, orig.to_string()));
            let is_direct_export = spec_def.as_ref().is_some_and(|sd| {
                sd.functions.iter().any(|f| f.name == orig)
                    || sd.records.iter().any(|r| r.name == orig)
            });
            if is_direct_export {
                let mut used = self.used_node_imports.borrow_mut();
                used.entry(canonical)
                    .or_default()
                    .insert(orig.to_string(), alias.to_string());
            }
        }
    }

    fn try_register_node_require(&mut self, stmt: &str) -> bool {
        let after_kw = stmt
            .strip_prefix("const ")
            .or_else(|| stmt.strip_prefix("let "))
            .or_else(|| stmt.strip_prefix("var "))
            .map(str::trim);
        let Some(after_kw) = after_kw else {
            return false;
        };
        let Some(eq) = find_plain_assignment(after_kw) else {
            return false;
        };
        let lhs = after_kw[..eq].trim();
        let rhs = after_kw[eq + 1..].trim();
        let Some(after_req) = rhs.strip_prefix("require(") else {
            return false;
        };
        let Some(rp) = find_matching_delim(rhs, "require".len(), b'(', b')') else {
            return false;
        };
        let tail = rhs[rp + 1..].trim();
        if !tail.is_empty() && tail != ".promises" {
            return false;
        }
        let pkg_raw = after_req[..rp - "require(".len()].trim();
        if !((pkg_raw.starts_with('"') && pkg_raw.ends_with('"'))
            || (pkg_raw.starts_with('\'') && pkg_raw.ends_with('\'')))
        {
            return false;
        }
        let pkg = unquote_js(pkg_raw);
        let Some(canonical) = crate::node_compat::canonical_node_builtin(&pkg) else {
            return false;
        };
        if lhs.starts_with('{') && lhs.ends_with('}') {
            self.register_node_named_imports(canonical, &lhs[1..lhs.len() - 1], true);
            return true;
        }
        if !lhs.is_empty()
            && lhs
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$')
        {
            self.node_ns_aliases.insert(lhs.to_string(), canonical);
            return true;
        }
        false
    }

    fn format_node_imports(&self) -> String {
        let map = self.used_node_imports.borrow();
        if map.is_empty() {
            return String::new();
        }
        let mut out = String::new();
        for (canonical, entries) in map.iter() {
            if entries.is_empty() {
                continue;
            }
            let items: Vec<String> = entries
                .iter()
                .map(|(orig, alias)| {
                    if orig == alias {
                        orig.clone()
                    } else {
                        format!("{} as {}", orig, alias)
                    }
                })
                .collect();
            out.push_str(&format!(
                "from \"{}\" use {{ {} }}\n",
                canonical,
                items.join(", ")
            ));
        }
        out
    }

    fn extract_process_env_key(
        &self,
        lhs: &str,
        local_map: &HashMap<String, String>,
    ) -> Option<String> {
        let t = lhs.trim();
        let after_env = if let Some(rest) = t.strip_prefix("process.env") {
            if local_map.contains_key("process") {
                return None;
            }
            rest
        } else {
            let dot = t.find('.')?;
            let alias = &t[..dot];
            if local_map.contains_key(alias)
                || self.node_ns_aliases.get(alias) != Some(&"node:process")
            {
                return None;
            }
            t[dot + 1..].strip_prefix("env")?
        };
        if let Some(key_ident) = after_env.strip_prefix('.') {
            if !key_ident.is_empty()
                && key_ident
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || c == '_')
            {
                return Some(format!("\"{}\"", key_ident));
            }
        } else if after_env.starts_with('[') && after_env.ends_with(']') {
            let inner = after_env[1..after_env.len() - 1].trim();
            return Some(self.translate_expr(inner, local_map, None));
        }
        None
    }

    fn may_contain_node_builtin_expr(&self, s: &str) -> bool {
        !self.node_ns_aliases.is_empty()
            || !self.node_direct_imports.is_empty()
            || s.contains("Buffer.")
            || s.contains("process.")
            || s.contains("new URL(")
            || s.contains("fetch(")
            || s.contains("encodeURIComponent(")
            || s.contains("decodeURIComponent(")
    }

    fn lower_node_builtins_in_ts(&self, s: &str, local_map: &HashMap<String, String>) -> String {
        let bytes = s.as_bytes();
        let mut out = String::with_capacity(s.len());
        let mut i = 0usize;

        while i < bytes.len() {
            let b = bytes[i];
            // Single or double-quoted string literal: copy verbatim
            if b == b'"' || b == b'\'' {
                let q = b;
                out.push(b as char);
                i += 1;
                while i < bytes.len() {
                    let c = bytes[i];
                    out.push(c as char);
                    if c == b'\\' && i + 1 < bytes.len() {
                        out.push(bytes[i + 1] as char);
                        i += 2;
                        continue;
                    }
                    i += 1;
                    if c == q {
                        break;
                    }
                }
                continue;
            }
            // Backtick template literal: copy static text verbatim, lower `${...}` interpolations
            if b == b'`' {
                out.push('`');
                i += 1;
                while i < bytes.len() {
                    let c = bytes[i];
                    if c == b'\\' && i + 1 < bytes.len() {
                        out.push(c as char);
                        out.push(bytes[i + 1] as char);
                        i += 2;
                        continue;
                    }
                    if c == b'`' {
                        out.push('`');
                        i += 1;
                        break;
                    }
                    if c == b'$'
                        && i + 1 < bytes.len()
                        && bytes[i + 1] == b'{'
                        && let Some(close) = find_matching_delim(s, i + 1, b'{', b'}')
                    {
                        let inner = &s[i + 2..close];
                        let lowered = self.lower_node_builtins_in_ts(inner, local_map);
                        out.push_str("${");
                        out.push_str(&lowered);
                        out.push('}');
                        i = close + 1;
                        continue;
                    }
                    let ch = s[i..].chars().next().unwrap();
                    out.push(ch);
                    i += ch.len_utf8();
                }
                continue;
            }

            // `.isFile()` / `.isDirectory()` on `FileStat` when `node:fs` is used
            if b == b'.' && self.has_fs_usage() {
                if s[i..].starts_with(".isFile()") {
                    out.push_str(".isFile");
                    i += ".isFile()".len();
                    continue;
                }
                if s[i..].starts_with(".isDirectory()") {
                    out.push_str(".isDirectory");
                    i += ".isDirectory()".len();
                    continue;
                }
            }

            let prev_is_ident = i > 0
                && (bytes[i - 1].is_ascii_alphanumeric()
                    || bytes[i - 1] == b'_'
                    || bytes[i - 1] == b'$'
                    || bytes[i - 1] == b'.');

            if !prev_is_ident {
                // `(await fetch(url[, opts])).text()` -> `httpGet(url).body`
                if b == b'('
                    && let Some(close) = find_matching_delim(s, i, b'(', b')')
                {
                    let inner = s[i + 1..close].trim();
                    let inner_no_await = inner.strip_prefix("await ").map(str::trim).unwrap_or(inner);
                    if !local_map.contains_key("fetch")
                        && inner_no_await.starts_with("fetch(")
                        && let Some((lowered_fetch, consumed)) =
                            self.try_lower_fetch(inner_no_await, local_map)
                        && consumed == inner_no_await.len()
                    {
                        let after = &s[close + 1..];
                        if let Some(after_text) = strip_method_empty_call(after, ".text") {
                            let consumed_tail = after.len() - after_text.len();
                            out.push_str(&format!("{}.body", lowered_fetch));
                            i = close + 1 + consumed_tail;
                            continue;
                        }
                    }
                }

                // `await <sync-lowered-node-call>` -> strip `await` so sync Node stdlib calls typecheck
                if s[i..].starts_with("await ")
                    && let Some((replacement, consumed)) =
                        self.try_lower_node_expr_at(&s[i + "await ".len()..], local_map)
                {
                    out.push_str(&replacement);
                    i += "await ".len() + consumed;
                    continue;
                }

                if let Some((replacement, consumed)) =
                    self.try_lower_node_expr_at(&s[i..], local_map)
                {
                    out.push_str(&replacement);
                    i += consumed;
                    continue;
                }
            }

            let ch = s[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
        }
        out
    }

    /// Attempts to lower a single Node.js expression starting at offset 0 of `rest`.
    /// Returns `Some((clarity_expr, bytes_consumed))`.
    fn try_lower_node_expr_at(
        &self,
        rest: &str,
        local_map: &HashMap<String, String>,
    ) -> Option<(String, usize)> {
        // `(await fetch(...)).text()` when nested after outer `await `
        if rest.starts_with('(')
            && let Some(close) = find_matching_delim(rest, 0, b'(', b')')
        {
            let inner = rest[1..close].trim();
            let inner_no_await = inner.strip_prefix("await ").map(str::trim).unwrap_or(inner);
            if !local_map.contains_key("fetch")
                && inner_no_await.starts_with("fetch(")
                && let Some((lowered_fetch, consumed)) =
                    self.try_lower_fetch(inner_no_await, local_map)
                && consumed == inner_no_await.len()
            {
                let after = &rest[close + 1..];
                if let Some(after_text) = strip_method_empty_call(after, ".text") {
                    let tail_len = after.len() - after_text.len();
                    return Some((format!("{}.body", lowered_fetch), close + 1 + tail_len));
                }
            }
        }

        // `new URL(u)` / `new URL(u).searchParams.get(k)`
        if rest.starts_with("new URL(")
            && let Some(rp) = find_matching_delim(rest, "new URL".len(), b'(', b')')
        {
            let u_raw = rest["new URL(".len()..rp].trim();
            let u_low = self.lower_node_builtins_in_ts(u_raw, local_map);
            let after = &rest[rp + 1..];
            if let Some(after_sp) = after.strip_prefix(".searchParams.get(")
                && let Some(krp) = find_matching_delim(after, ".searchParams.get".len(), b'(', b')')
            {
                let k_raw = after_sp[..krp - ".searchParams.get(".len()].trim();
                let k_low = self.lower_node_builtins_in_ts(k_raw, local_map);
                let qfn = self.use_node_fn("node:url", "queryGet");
                return Some((format!("{}({}, {})", qfn, u_low, k_low), rp + 1 + krp + 1));
            }
            let pfn = self.use_node_fn("node:url", "parseUrl");
            return Some((format!("{}({})", pfn, u_low), rp + 1));
        }

        // `Buffer.from(...).toString(...)` / `Buffer.byteLength(...)`
        if rest.starts_with("Buffer.") && !local_map.contains_key("Buffer") {
            if let Some(res) = self.try_lower_buffer_expr(rest, local_map) {
                return Some(res);
            }
        }

        // Global `encodeURIComponent(x)` / `decodeURIComponent(x)`
        for gfn in ["encodeURIComponent", "decodeURIComponent"] {
            if rest.starts_with(gfn)
                && rest.as_bytes().get(gfn.len()) == Some(&b'(')
                && !local_map.contains_key(gfn)
                && let Some(rp) = find_matching_delim(rest, gfn.len(), b'(', b')')
            {
                let inner = rest[gfn.len() + 1..rp].trim();
                let arg = self.lower_node_builtins_in_ts(inner, local_map);
                let fn_name = self.use_node_fn("node:url", gfn);
                return Some((format!("{}({})", fn_name, arg), rp + 1));
            }
        }

        // Bare `fetch(url[, opts])`
        if rest.starts_with("fetch(") && !local_map.contains_key("fetch") {
            if let Some(res) = self.try_lower_fetch(rest, local_map) {
                return Some(res);
            }
        }

        // Read leading identifier
        let ident_len = rest
            .bytes()
            .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_' || *b == b'$')
            .count();
        if ident_len == 0 {
            return None;
        }
        let ident = &rest[..ident_len];
        let after_ident = &rest[ident_len..];

        // Global `process.<member>` or namespace `<alias>.<member>`
        if after_ident.starts_with('.') {
            let canonical_opt = if ident == "process" && !local_map.contains_key("process") {
                Some("node:process")
            } else if !local_map.contains_key(ident) {
                self.node_ns_aliases.get(ident).copied()
            } else {
                None
            };
            if let Some(canonical) = canonical_opt {
                let after_dot = &after_ident[1..];
                let mem_len = after_dot
                    .bytes()
                    .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_' || *b == b'$')
                    .count();
                if mem_len > 0 {
                    let member = &after_dot[..mem_len];
                    let after_member = &after_dot[mem_len..];
                    if let Some((expr, consumed_after)) =
                        self.lower_node_member_expr(canonical, member, after_member, local_map)
                    {
                        return Some((expr, ident_len + 1 + mem_len + consumed_after));
                    }
                }
            }
        }

        // Direct imported Node symbol (e.g. `import { join, createHash } from "node:..."`)
        if let Some((canonical, orig_name)) = self.node_direct_imports.get(ident).cloned() {
            if let Some((expr, consumed_after)) =
                self.lower_node_member_expr(canonical, &orig_name, after_ident, local_map)
            {
                return Some((expr, ident_len + consumed_after));
            }
        }

        None
    }

    fn try_lower_fetch(
        &self,
        rest: &str,
        local_map: &HashMap<String, String>,
    ) -> Option<(String, usize)> {
        let rp = find_matching_delim(rest, "fetch".len(), b'(', b')')?;
        let args_raw = &rest["fetch(".len()..rp];
        let args: Vec<&str> = split_top_level(args_raw, ',', false)
            .into_iter()
            .map(str::trim)
            .filter(|a| !a.is_empty())
            .collect();
        if args.is_empty() {
            return None;
        }
        let url_low = self.lower_node_builtins_in_ts(args[0], local_map);
        let call_expr = if args.len() == 1 {
            let f = self.use_node_fn("node:http", "httpGet");
            format!("{}({})", f, url_low)
        } else {
            let opts = args[1].trim();
            if opts.starts_with('{') && opts.ends_with('}') {
                let inner = &opts[1..opts.len() - 1];
                let mut method: Option<String> = None;
                let mut body: Option<String> = None;
                let mut content_type: Option<String> = None;
                for pair in split_top_level(inner, ',', false) {
                    if let Some((k, v)) = split_colon_top_level(pair.trim()) {
                        let k = unquote_js(k.trim());
                        let v = v.trim();
                        match k.as_str() {
                            "method" => method = Some(unquote_js(v).to_ascii_uppercase()),
                            "body" => body = Some(self.lower_node_builtins_in_ts(v, local_map)),
                            "headers" => {
                                if v.starts_with('{') && v.ends_with('}') {
                                    for hp in split_top_level(&v[1..v.len() - 1], ',', false) {
                                        if let Some((hk, hv)) = split_colon_top_level(hp.trim()) {
                                            if unquote_js(hk.trim())
                                                .eq_ignore_ascii_case("content-type")
                                            {
                                                content_type =
                                                    Some(self.lower_node_builtins_in_ts(hv.trim(), local_map));
                                            }
                                        }
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                }
                if method.as_deref() == Some("POST") {
                    let f = self.use_node_fn("node:http", "httpPost");
                    let b = body.unwrap_or_else(|| "\"\"".to_string());
                    let ct = content_type.unwrap_or_else(|| "\"text/plain\"".to_string());
                    format!("{}({}, {}, {})", f, url_low, b, ct)
                } else {
                    let f = self.use_node_fn("node:http", "httpGet");
                    format!("{}({})", f, url_low)
                }
            } else {
                let f = self.use_node_fn("node:http", "httpGet");
                format!("{}({})", f, url_low)
            }
        };
        let after = &rest[rp + 1..];
        if let Some(after_text) = strip_method_empty_call(after, ".text") {
            let tail_len = after.len() - after_text.len();
            return Some((format!("{}.body", call_expr), rp + 1 + tail_len));
        }
        Some((call_expr, rp + 1))
    }

    fn try_lower_buffer_expr(
        &self,
        rest: &str,
        local_map: &HashMap<String, String>,
    ) -> Option<(String, usize)> {
        if rest.starts_with("Buffer.byteLength(")
            && let Some(rp) = find_matching_delim(rest, "Buffer.byteLength".len(), b'(', b')')
        {
            let args_raw = &rest["Buffer.byteLength(".len()..rp];
            let args = split_top_level(args_raw, ',', false);
            let first = args.first()?.trim();
            let low = self.lower_node_builtins_in_ts(first, local_map);
            let f = self.use_node_fn("node:buffer", "byteLength");
            return Some((format!("{}({})", f, low), rp + 1));
        }
        if rest.starts_with("Buffer.from(")
            && let Some(rp) = find_matching_delim(rest, "Buffer.from".len(), b'(', b')')
        {
            let args_raw = &rest["Buffer.from(".len()..rp];
            let args: Vec<&str> = split_top_level(args_raw, ',', false)
                .into_iter()
                .map(str::trim)
                .filter(|a| !a.is_empty())
                .collect();
            let data_raw = *args.first()?;
            let in_enc = args
                .get(1)
                .map(|a| unquote_js(a).to_ascii_lowercase())
                .unwrap_or_else(|| "utf8".to_string());
            let after = &rest[rp + 1..];
            if after.starts_with(".toString(")
                && let Some(trp) = find_matching_delim(after, ".toString".len(), b'(', b')')
            {
                let out_arg = after[".toString(".len()..trp].trim();
                let out_enc = if out_arg.is_empty() {
                    "utf8".to_string()
                } else {
                    unquote_js(out_arg).to_ascii_lowercase()
                };
                let data_low = self.lower_node_builtins_in_ts(data_raw, local_map);
                let target_fn = match (in_enc.as_str(), out_enc.as_str()) {
                    ("utf8" | "utf-8", "base64") => Some("toBase64"),
                    ("base64", "utf8" | "utf-8") => Some("fromBase64"),
                    ("utf8" | "utf-8", "hex") => Some("toHex"),
                    ("hex", "utf8" | "utf-8") => Some("fromHex"),
                    _ => None,
                };
                if let Some(tf) = target_fn {
                    let f = self.use_node_fn("node:buffer", tf);
                    return Some((format!("{}({})", f, data_low), rp + 1 + trp + 1));
                }
            }
        }
        None
    }

    fn lower_node_member_expr(
        &self,
        canonical: &'static str,
        member: &str,
        after: &str,
        local_map: &HashMap<String, String>,
    ) -> Option<(String, usize)> {
        let parse_call = |slice: &str| -> Option<(Vec<String>, usize)> {
            if !slice.starts_with('(') {
                return None;
            }
            let rp = find_matching_delim(slice, 0, b'(', b')')?;
            let inner = &slice[1..rp];
            let args: Vec<String> = split_top_level(inner, ',', false)
                .into_iter()
                .map(str::trim)
                .filter(|a| !a.is_empty())
                .map(|a| self.lower_node_builtins_in_ts(a, local_map))
                .collect();
            Some((args, rp + 1))
        };

        match canonical {
            "node:path" => match member {
                "join" | "resolve" => {
                    let (args, consumed) = parse_call(after)?;
                    if args.is_empty() {
                        return None;
                    }
                    let f = self.use_node_fn("node:path", member);
                    if args.len() == 1 {
                        return Some((format!("{}({}, \"\")", f, args[0]), consumed));
                    }
                    let mut acc = format!("{}({}, {})", f, args[0], args[1]);
                    for extra in &args[2..] {
                        acc = format!("{}({}, {})", f, acc, extra);
                    }
                    Some((acc, consumed))
                }
                "basename" | "dirname" | "extname" | "normalize" | "isAbsolute" => {
                    let (args, consumed) = parse_call(after)?;
                    let first = args.first()?;
                    let f = self.use_node_fn("node:path", member);
                    Some((format!("{}({})", f, first), consumed))
                }
                "relative" => {
                    let (args, consumed) = parse_call(after)?;
                    if args.len() < 2 {
                        return None;
                    }
                    let f = self.use_node_fn("node:path", "relative");
                    Some((format!("{}({}, {})", f, args[0], args[1]), consumed))
                }
                "sep" | "delimiter" => {
                    let f = self.use_node_fn("node:path", member);
                    if let Some((_, consumed)) = parse_call(after) {
                        Some((format!("{}()", f), consumed))
                    } else {
                        Some((format!("{}()", f), 0))
                    }
                }
                _ => None,
            },

            "node:fs" => match member {
                "readFileSync" | "readFile" | "readFileResult" | "existsSync" | "exists"
                | "mkdirSync" | "mkdir" | "rmSync" | "rm" | "unlinkSync" | "unlink"
                | "readdirSync" | "readdir" | "realpathSync" | "realpath" | "isFile"
                | "isDirectory" | "fileSize" => {
                    let (args, consumed) = parse_call(after)?;
                    let first = args.first()?;
                    let f = self.use_node_fn("node:fs", member);
                    Some((format!("{}({})", f, first), consumed))
                }
                "statSync" | "stat" => {
                    let (args, consumed) = parse_call(after)?;
                    let first = args.first()?;
                    let tail = &after[consumed..];
                    if tail.starts_with(".isFile()") {
                        let f = self.use_node_fn("node:fs", "isFile");
                        return Some((format!("{}({})", f, first), consumed + ".isFile()".len()));
                    }
                    if tail.starts_with(".isDirectory()") {
                        let f = self.use_node_fn("node:fs", "isDirectory");
                        return Some((
                            format!("{}({})", f, first),
                            consumed + ".isDirectory()".len(),
                        ));
                    }
                    let f = self.use_node_fn("node:fs", member);
                    Some((format!("{}({})", f, first), consumed))
                }
                "writeFileSync" | "writeFile" | "appendFileSync" | "appendFile"
                | "copyFileSync" | "copyFile" | "renameSync" | "rename" => {
                    let (args, consumed) = parse_call(after)?;
                    if args.len() < 2 {
                        return None;
                    }
                    let f = self.use_node_fn("node:fs", member);
                    Some((format!("{}({}, {})", f, args[0], args[1]), consumed))
                }
                _ => None,
            },

            "node:os" => match member {
                "platform" | "arch" | "hostname" | "homedir" | "tmpdir" | "cpuCount"
                | "endianness" => {
                    let (_, consumed) = parse_call(after)?;
                    let f = self.use_node_fn("node:os", member);
                    Some((format!("{}()", f), consumed))
                }
                "availableParallelism" => {
                    let (_, consumed) = parse_call(after)?;
                    let f = self.use_node_fn("node:os", "cpuCount");
                    Some((format!("{}()", f), consumed))
                }
                "cpus" => {
                    let (_, consumed) = parse_call(after)?;
                    let tail = &after[consumed..];
                    if let Some(_) = tail.strip_prefix(".length") {
                        let f = self.use_node_fn("node:os", "cpuCount");
                        Some((format!("{}()", f), consumed + ".length".len()))
                    } else {
                        None
                    }
                }
                "EOL" | "eol" => {
                    let f = self.use_node_fn("node:os", "eol");
                    if let Some((_, consumed)) = parse_call(after) {
                        Some((format!("{}()", f), consumed))
                    } else {
                        Some((format!("{}()", f), 0))
                    }
                }
                _ => None,
            },

            "node:process" => match member {
                "cwd" => {
                    let (_, consumed) = parse_call(after)?;
                    let f = self.use_node_fn("node:process", "cwd");
                    Some((format!("{}()", f), consumed))
                }
                "getEnv" => {
                    let (args, consumed) = parse_call(after)?;
                    let first = args.first()?;
                    let f = self.use_node_fn("node:process", "getEnv");
                    Some((format!("{}({})", f, first), consumed))
                }
                "setEnv" => {
                    let (args, consumed) = parse_call(after)?;
                    if args.len() < 2 {
                        return None;
                    }
                    let f = self.use_node_fn("node:process", "setEnv");
                    Some((format!("{}({}, {})", f, args[0], args[1]), consumed))
                }
                "env" => {
                    if let Some(after_dot) = after.strip_prefix('.') {
                        let klen = after_dot
                            .bytes()
                            .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
                            .count();
                        if klen > 0 {
                            let key = &after_dot[..klen];
                            let f = self.use_node_fn("node:process", "getEnv");
                            return Some((format!("{}(\"{}\")", f, key), 1 + klen));
                        }
                    } else if after.starts_with('[')
                        && let Some(rb) = find_matching_delim(after, 0, b'[', b']')
                    {
                        let key_raw = after[1..rb].trim();
                        let key_low = self.lower_node_builtins_in_ts(key_raw, local_map);
                        let f = self.use_node_fn("node:process", "getEnv");
                        return Some((format!("{}({})", f, key_low), rb + 1));
                    }
                    None
                }
                "pid" | "argv" | "platform" | "arch" => {
                    let f = self.use_node_fn("node:process", member);
                    if let Some((_, consumed)) = parse_call(after) {
                        Some((format!("{}()", f), consumed))
                    } else {
                        Some((format!("{}()", f), 0))
                    }
                }
                "exit" => {
                    let (args, consumed) = parse_call(after)?;
                    let code = args.first().cloned().unwrap_or_else(|| "0".to_string());
                    let f = self.use_node_fn("node:process", "exit");
                    Some((format!("{}({})", f, code), consumed))
                }
                _ => None,
            },

            "node:crypto" => match member {
                "createHash" => {
                    let (alg_args, c1) = parse_call(after)?;
                    let alg = alg_args.first()?;
                    let tail1 = &after[c1..];
                    let after_upd = tail1.strip_prefix(".update")?;
                    let (data_args, c2) = parse_call(after_upd)?;
                    let data = data_args.first()?;
                    let tail2 = &after_upd[c2..];
                    let after_dig = tail2.strip_prefix(".digest")?;
                    let (enc_args, c3) = parse_call(after_dig)?;
                    let enc = enc_args
                        .first()
                        .cloned()
                        .unwrap_or_else(|| "\"hex\"".to_string());
                    let f = self.use_node_fn("node:crypto", "hashDigest");
                    let total = c1 + ".update".len() + c2 + ".digest".len() + c3;
                    Some((format!("{}({}, {}, {})", f, alg, data, enc), total))
                }
                "createHmac" => {
                    let (init_args, c1) = parse_call(after)?;
                    if init_args.len() < 2 {
                        return None;
                    }
                    let tail1 = &after[c1..];
                    let after_upd = tail1.strip_prefix(".update")?;
                    let (data_args, c2) = parse_call(after_upd)?;
                    let data = data_args.first()?;
                    let tail2 = &after_upd[c2..];
                    let after_dig = tail2.strip_prefix(".digest")?;
                    let (enc_args, c3) = parse_call(after_dig)?;
                    let enc = enc_args
                        .first()
                        .cloned()
                        .unwrap_or_else(|| "\"hex\"".to_string());
                    let f = self.use_node_fn("node:crypto", "hmacDigest");
                    let total = c1 + ".update".len() + c2 + ".digest".len() + c3;
                    Some((
                        format!("{}({}, {}, {}, {})", f, init_args[0], init_args[1], data, enc),
                        total,
                    ))
                }
                "randomBytes" => {
                    let (n_args, c1) = parse_call(after)?;
                    let n = n_args.first()?;
                    let tail = &after[c1..];
                    if let Some(after_ts) = tail.strip_prefix(".toString")
                        && let Some((ts_args, c2)) = parse_call(after_ts)
                    {
                        let enc = ts_args
                            .first()
                            .map(|e| unquote_js(e).to_ascii_lowercase())
                            .unwrap_or_else(|| "hex".to_string());
                        if enc == "hex" || enc.is_empty() {
                            let f = self.use_node_fn("node:crypto", "randomBytesHex");
                            return Some((
                                format!("{}({})", f, n),
                                c1 + ".toString".len() + c2,
                            ));
                        }
                    }
                    None
                }
                "randomUUID" => {
                    let (_, consumed) = parse_call(after)?;
                    let f = self.use_node_fn("node:crypto", "randomUUID");
                    Some((format!("{}()", f), consumed))
                }
                "randomInt" => {
                    let (args, consumed) = parse_call(after)?;
                    let f = self.use_node_fn("node:crypto", "randomInt");
                    if args.len() == 1 {
                        Some((format!("{}(0, {})", f, args[0]), consumed))
                    } else if args.len() >= 2 {
                        Some((format!("{}({}, {})", f, args[0], args[1]), consumed))
                    } else {
                        None
                    }
                }
                "timingSafeEqual" => {
                    let (args, consumed) = parse_call(after)?;
                    if args.len() < 2 {
                        return None;
                    }
                    let a = unwrap_buffer_from_arg(&args[0]);
                    let b = unwrap_buffer_from_arg(&args[1]);
                    let f = self.use_node_fn("node:crypto", "timingSafeEqual");
                    Some((format!("{}({}, {})", f, a, b), consumed))
                }
                "hashDigest" | "hmacDigest" | "randomBytesHex" => {
                    let (args, consumed) = parse_call(after)?;
                    let f = self.use_node_fn("node:crypto", member);
                    Some((format!("{}({})", f, args.join(", ")), consumed))
                }
                _ => None,
            },

            "node:url" => match member {
                "parseUrl" | "fileURLToPath" | "encodeURIComponent" | "decodeURIComponent" => {
                    let (args, consumed) = parse_call(after)?;
                    let first = args.first()?;
                    let f = self.use_node_fn("node:url", member);
                    Some((format!("{}({})", f, first), consumed))
                }
                "pathToFileURL" => {
                    let (args, consumed) = parse_call(after)?;
                    let first = args.first()?;
                    let f = self.use_node_fn("node:url", "pathToFileURL");
                    let tail = &after[consumed..];
                    let extra = if tail.starts_with(".href") {
                        ".href".len()
                    } else {
                        0
                    };
                    Some((format!("{}({})", f, first), consumed + extra))
                }
                "queryGet" => {
                    let (args, consumed) = parse_call(after)?;
                    if args.len() < 2 {
                        return None;
                    }
                    let f = self.use_node_fn("node:url", "queryGet");
                    Some((format!("{}({}, {})", f, args[0], args[1]), consumed))
                }
                _ => None,
            },

            "node:querystring" => match member {
                "parse" | "escape" | "unescape" => {
                    let (args, consumed) = parse_call(after)?;
                    let first = args.first()?;
                    let f = self.use_node_fn("node:querystring", member);
                    Some((format!("{}({})", f, first), consumed))
                }
                "stringify" => {
                    let (args, consumed) = parse_call(after)?;
                    let first = quote_map_literal_keys(args.first()?);
                    let f = self.use_node_fn("node:querystring", "stringify");
                    Some((format!("{}({})", f, first), consumed))
                }
                _ => None,
            },

            "node:buffer" => match member {
                "toBase64" | "fromBase64" | "toHex" | "fromHex" | "byteLength" => {
                    let (args, consumed) = parse_call(after)?;
                    let first = args.first()?;
                    let f = self.use_node_fn("node:buffer", member);
                    Some((format!("{}({})", f, first), consumed))
                }
                _ => None,
            },

            "node:child_process" => match member {
                "execSync" => {
                    let (args, consumed) = parse_call(after)?;
                    let first = args.first()?;
                    let f = self.use_node_fn("node:child_process", "execSync");
                    let tail = &after[consumed..];
                    let extra = strip_method_empty_call(tail, ".toString")
                        .map(|rem| tail.len() - rem.len())
                        .unwrap_or(0);
                    Some((format!("{}({})", f, first), consumed + extra))
                }
                "execFileSync" => {
                    let (args, consumed) = parse_call(after)?;
                    if args.len() < 2 {
                        return None;
                    }
                    let f = self.use_node_fn("node:child_process", "execFileSync");
                    let tail = &after[consumed..];
                    let extra = strip_method_empty_call(tail, ".toString")
                        .map(|rem| tail.len() - rem.len())
                        .unwrap_or(0);
                    Some((format!("{}({}, {})", f, args[0], args[1]), consumed + extra))
                }
                "spawnSync" => {
                    let (args, consumed) = parse_call(after)?;
                    if args.len() < 2 {
                        return None;
                    }
                    let tail = &after[consumed..];
                    if tail.starts_with(".status") {
                        let f = self.use_node_fn("node:child_process", "spawnSyncStatus");
                        Some((
                            format!("{}({}, {})", f, args[0], args[1]),
                            consumed + ".status".len(),
                        ))
                    } else {
                        None
                    }
                }
                "spawnSyncStatus" => {
                    let (args, consumed) = parse_call(after)?;
                    if args.len() < 2 {
                        return None;
                    }
                    let f = self.use_node_fn("node:child_process", "spawnSyncStatus");
                    Some((format!("{}({}, {})", f, args[0], args[1]), consumed))
                }
                _ => None,
            },

            "node:http" => match member {
                "httpGet" | "httpGetText" => {
                    let (args, consumed) = parse_call(after)?;
                    let first = args.first()?;
                    let f = self.use_node_fn("node:http", member);
                    Some((format!("{}({})", f, first), consumed))
                }
                "httpPost" => {
                    let (args, consumed) = parse_call(after)?;
                    if args.len() < 2 {
                        return None;
                    }
                    let ct = args
                        .get(2)
                        .cloned()
                        .unwrap_or_else(|| "\"text/plain\"".to_string());
                    let f = self.use_node_fn("node:http", "httpPost");
                    Some((format!("{}({}, {}, {})", f, args[0], args[1], ct), consumed))
                }
                "httpRequest" => {
                    let (args, consumed) = parse_call(after)?;
                    if args.len() < 4 {
                        return None;
                    }
                    let hdrs = quote_map_literal_keys(&args[2]);
                    let f = self.use_node_fn("node:http", "httpRequest");
                    Some((
                        format!("{}({}, {}, {}, {})", f, args[0], args[1], hdrs, args[3]),
                        consumed,
                    ))
                }
                _ => None,
            },

            "node:net" => match member {
                "isIP" | "isIPv4" | "isIPv6" => {
                    let (args, consumed) = parse_call(after)?;
                    let first = args.first()?;
                    let f = self.use_node_fn("node:net", member);
                    Some((format!("{}({})", f, first), consumed))
                }
                "tcpCheckOpen" => {
                    let (args, consumed) = parse_call(after)?;
                    if args.len() < 2 {
                        return None;
                    }
                    let f = self.use_node_fn("node:net", "tcpCheckOpen");
                    Some((format!("{}({}, {})", f, args[0], args[1]), consumed))
                }
                "tcpSendReceive" => {
                    let (args, consumed) = parse_call(after)?;
                    if args.len() < 3 {
                        return None;
                    }
                    let f = self.use_node_fn("node:net", "tcpSendReceive");
                    Some((
                        format!("{}({}, {}, {})", f, args[0], args[1], args[2]),
                        consumed,
                    ))
                }
                _ => None,
            },

            "node:dns" => match member {
                "lookup" | "lookupHost" => {
                    let (args, consumed) = parse_call(after)?;
                    let first = args.first()?;
                    let f = self.use_node_fn("node:dns", "lookupHost");
                    Some((format!("{}({})", f, first), consumed))
                }
                "resolve4" | "resolveAll" | "lookupAll" => {
                    let (args, consumed) = parse_call(after)?;
                    let first = args.first()?;
                    let f = self.use_node_fn("node:dns", "resolveAll");
                    Some((format!("{}({})", f, first), consumed))
                }
                _ => None,
            },

            "node:timers" => match member {
                "setTimeout" | "sleepMs" => {
                    let (args, consumed) = parse_call(after)?;
                    let first = args.first()?;
                    let f = self.use_node_fn("node:timers", "sleepMs");
                    Some((format!("{}({})", f, first), consumed))
                }
                "nowMs" => {
                    let (_, consumed) = parse_call(after)?;
                    let f = self.use_node_fn("node:timers", "nowMs");
                    Some((format!("{}()", f), consumed))
                }
                _ => None,
            },

            "node:util" => match member {
                "stripVTControlCharacters" => {
                    let (args, consumed) = parse_call(after)?;
                    let first = args.first()?;
                    let f = self.use_node_fn("node:util", "stripVTControlCharacters");
                    Some((format!("{}({})", f, first), consumed))
                }
                "format" | "formatText" => {
                    let (args, consumed) = parse_call(after)?;
                    if args.len() >= 2 {
                        let f = self.use_node_fn("node:util", "formatText");
                        Some((format!("{}({}, {})", f, args[0], args[1]), consumed))
                    } else {
                        None
                    }
                }
                _ => None,
            },

            "node:assert" => match member {
                "ok" | "assertOk" => {
                    let (args, consumed) = parse_call(after)?;
                    let cond = args.first()?;
                    let msg = args
                        .get(1)
                        .cloned()
                        .unwrap_or_else(|| "\"assertion failed\"".to_string());
                    let f = self.use_node_fn("node:assert", "assertOk");
                    Some((format!("{}({}, {})", f, cond, msg), consumed))
                }
                "strictEqual" | "equal" => {
                    let (args, consumed) = parse_call(after)?;
                    if args.len() < 2 {
                        return None;
                    }
                    let msg = args
                        .get(2)
                        .cloned()
                        .unwrap_or_else(|| "\"strictEqual failed\"".to_string());
                    let f = self.use_node_fn("node:assert", "assertOk");
                    Some((
                        format!("{}(({}) === ({}), {})", f, args[0], args[1], msg),
                        consumed,
                    ))
                }
                "notStrictEqual" | "notEqual" => {
                    let (args, consumed) = parse_call(after)?;
                    if args.len() < 2 {
                        return None;
                    }
                    let msg = args
                        .get(2)
                        .cloned()
                        .unwrap_or_else(|| "\"notStrictEqual failed\"".to_string());
                    let f = self.use_node_fn("node:assert", "assertOk");
                    Some((
                        format!("{}(({}) !== ({}), {})", f, args[0], args[1], msg),
                        consumed,
                    ))
                }
                "fail" | "assertFail" => {
                    let (args, consumed) = parse_call(after)?;
                    let msg = args
                        .first()
                        .cloned()
                        .unwrap_or_else(|| "\"assertion failed\"".to_string());
                    let f = self.use_node_fn("node:assert", "assertFail");
                    Some((format!("{}({})", f, msg), consumed))
                }
                _ => None,
            },

            _ => None,
        }
    }
}

fn capitalize_ascii(s: &str) -> String {
    let mut chars = s.chars();
    match chars.next() {
        None => String::new(),
        Some(c) => {
            let mut out = String::new();
            out.push(c.to_ascii_uppercase());
            let mut cap_next = false;
            for ch in chars {
                if ch == '_' || ch == '-' {
                    cap_next = true;
                } else if cap_next {
                    out.push(ch.to_ascii_uppercase());
                    cap_next = false;
                } else {
                    out.push(ch);
                }
            }
            out
        }
    }
}

fn strip_method_empty_call<'a>(slice: &'a str, method_prefix: &str) -> Option<&'a str> {
    let after = slice.strip_prefix(method_prefix)?;
    if !after.starts_with('(') {
        return None;
    }
    let rp = find_matching_delim(after, 0, b'(', b')')?;
    if !after[1..rp].trim().is_empty() {
        return None;
    }
    Some(&after[rp + 1..])
}

fn unwrap_buffer_from_arg(arg: &str) -> String {
    let t = arg.trim();
    if let Some(after) = t.strip_prefix("Buffer.from(")
        && let Some(rp) = find_matching_delim(t, "Buffer.from".len(), b'(', b')')
        && rp + 1 == t.len()
    {
        let inner = &after[..after.len() - 1];
        let parts = split_top_level(inner, ',', false);
        if let Some(first) = parts.first() {
            return first.trim().to_string();
        }
    }
    t.to_string()
}

fn quote_map_literal_keys(arg: &str) -> String {
    let t = arg.trim();
    if !(t.starts_with('{') && t.ends_with('}')) {
        return t.to_string();
    }
    let inner = &t[1..t.len() - 1];
    let mut pairs = Vec::new();
    for part in split_top_level(inner, ',', false) {
        let p = part.trim();
        if p.is_empty() {
            continue;
        }
        if let Some((k, v)) = split_colon_top_level(p) {
            let kt = k.trim();
            let quoted_k = if (kt.starts_with('"') && kt.ends_with('"'))
                || (kt.starts_with('\'') && kt.ends_with('\''))
            {
                kt.to_string()
            } else {
                format!("\"{}\"", kt)
            };
            pairs.push(format!("{}: {}", quoted_k, v.trim()));
        } else {
            return t.to_string();
        }
    }
    format!("{{ {} }}", pairs.join(", "))
}

/// Scans `src` for `const <id>`, `let <id>`, `var <id>`, and function parameters so synthesized
/// `node:*` imports automatically alias away from local bindings (avoiding TS TDZ errors like
/// `const fromHex = fromHex(...)`).
fn scan_ts_local_binding_names(src: &str) -> HashSet<String> {
    let mut out = HashSet::new();
    for line in src.lines() {
        let t = line.trim();
        for kw in ["const ", "let ", "var "] {
            if let Some(rest) = t.strip_prefix(kw) {
                let ident: String = rest
                    .trim_start()
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '$')
                    .collect();
                if !ident.is_empty() {
                    out.insert(ident);
                }
            }
        }
        if let Some(lp) = t.find('(')
            && let Some(rp) = find_matching_delim(t, lp, b'(', b')')
            && (t[..lp].contains("function ") || t[rp + 1..].contains("=>"))
        {
            for p in split_top_level(&t[lp + 1..rp], ',', false) {
                let p = p.trim().trim_start_matches("...");
                let ident: String = p
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '$')
                    .collect();
                if !ident.is_empty() {
                    out.insert(ident);
                }
            }
        }
    }
    out
}
