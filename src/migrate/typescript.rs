//! TypeScript (`.ts`) -> Clarity (`.clarity`) source migrator.

use std::collections::{HashMap, HashSet};

use crate::migrate::MigratedSource;
use crate::migrate::common::{
    detect_mutated_vars, find_matching_delim, find_plain_assignment, find_top_level, indent_lines,
    line_number_at, rewrite_common_expr, split_block_statements, split_top_level,
    strip_c_style_comments,
};
use crate::migrate::naming::{
    to_clarity_action_name, to_clarity_type_name, to_clarity_value_name, to_clarity_variant_name,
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
}

pub fn migrate_typescript_source(source: &str) -> MigratedSource {
    let cleaned = strip_c_style_comments(source);
    let mut m = TsMigrator {
        cleaned,
        out: String::new(),
        warnings: Vec::new(),
        has_main: false,
        exported_symbols: Vec::new(),
        ident_map: HashMap::new(),
        known_records: HashSet::new(),
        external_idents: HashSet::new(),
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
                if let Some(consumed) = self.try_emit_arrow_function(after_export, is_public, line)
                {
                    pos += export_len + consumed;
                    continue;
                }
                let end = find_stmt_end(after_export);
                let stmt = after_export[..end].trim();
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
                    let clarity_name = if orig.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
                        let t = to_clarity_type_name(orig);
                        self.known_records.insert(t.clone());
                        t
                    } else {
                        to_clarity_value_name(orig)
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
            } else {
                self.warnings.push((
                    line,
                    format!("Default/namespace relative import '{}' needs explicit named Clarity import.", s),
                ));
                self.out.push_str(&format!(
                    "// TODO(clarity-migrate): {}\n",
                    s
                ));
            }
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
        let raw_name = header.split(['<', ' ']).next()?.trim();
        let clarity_name = to_clarity_type_name(raw_name);
        self.ident_map
            .insert(raw_name.to_string(), clarity_name.clone());
        self.known_records.insert(clarity_name.clone());
        if is_public {
            self.exported_symbols.push(clarity_name.clone());
        }

        let body = &rest[open + 1..close];
        let mut fields = Vec::new();
        for raw_field in split_interface_fields(body) {
            let f = raw_field.trim().trim_end_matches([';', ',']).trim();
            if f.is_empty() {
                continue;
            }
            let f = f.strip_prefix("readonly ").unwrap_or(f).trim();
            if let Some((fname_raw, ftype_raw)) = split_colon_top_level(f) {
                let optional = fname_raw.trim().ends_with('?');
                let fname = to_clarity_value_name(fname_raw.trim().trim_end_matches('?'));
                let mut ftype = map_ts_type(ftype_raw.trim(), &self.ident_map);
                if optional && !ftype.starts_with("optional ") {
                    ftype = format!("optional {}", ftype);
                }
                fields.push(format!("    {}: {}", fname, ftype));
            }
        }

        if !self.out.is_empty() && !self.out.ends_with("\n\n") {
            self.out.push('\n');
        }
        let vis = if is_public { "public " } else { "" };
        self.out
            .push_str(&format!("{}record {} {{\n", vis, clarity_name));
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
        let clarity_name = to_clarity_type_name(raw_name);
        self.ident_map
            .insert(raw_name.to_string(), clarity_name.clone());
        if is_public {
            self.exported_symbols.push(clarity_name.clone());
        }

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
                self.out
                    .push_str(&format!("{}choice {} {{\n", vis, clarity_name));
                for v in variants_raw {
                    let vname = to_clarity_variant_name(&unquote_js(v));
                    self.out.push_str(&format!("    {}\n", vname));
                }
                self.out.push_str("}\n\n");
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
                                    to_clarity_value_name(k),
                                    map_ts_type(ty, &self.ident_map),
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
                        .push_str(&format!("{}choice {} {{\n", vis, clarity_name));
                    for (t, fields) in parsed_variants {
                        if fields.is_empty() {
                            self.out.push_str(&format!("    {}\n", t));
                        } else {
                            let fs: Vec<String> = fields
                                .into_iter()
                                .map(|(n, ty)| format!("{}: {}", n, ty))
                                .collect();
                            self.out
                                .push_str(&format!("    {}({})\n", t, fs.join(", ")));
                        }
                    }
                    self.out.push_str("}\n\n");
                    return;
                }
            }
        }

        // 2. Object type literal -> `record`
        if rhs.starts_with('{') && rhs.ends_with('}') {
            self.known_records.insert(clarity_name.clone());
            self.out
                .push_str(&format!("{}record {} {{\n", vis, clarity_name));
            for raw_f in split_interface_fields(&rhs[1..rhs.len() - 1]) {
                let f = raw_f.trim().trim_end_matches([';', ',']).trim();
                if f.is_empty() {
                    continue;
                }
                if let Some((k, ty)) = split_colon_top_level(f) {
                    let opt = k.trim().ends_with('?');
                    let fname = to_clarity_value_name(k.trim().trim_end_matches('?'));
                    let mut fty = map_ts_type(ty.trim(), &self.ident_map);
                    if opt && !fty.starts_with("optional ") {
                        fty = format!("optional {}", fty);
                    }
                    self.out.push_str(&format!("    {}: {}\n", fname, fty));
                }
            }
            self.out.push_str("}\n\n");
            return;
        }

        // 3. Plain type alias
        let mapped = map_ts_type(rhs, &self.ident_map);
        self.out
            .push_str(&format!("{}type {} = {}\n\n", vis, clarity_name, mapped));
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
        self.out
            .push_str(&format!("{}choice {} {{\n", vis, clarity_name));
        for item in rest[open + 1..close].split(',') {
            let trimmed = item.trim();
            if trimmed.is_empty() {
                continue;
            }
            let vname = trimmed.split('=').next().unwrap_or(trimmed).trim();
            self.out
                .push_str(&format!("    {}\n", to_clarity_variant_name(vname)));
        }
        self.out.push_str("}\n\n");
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
        let raw_name = header.split(['<', ' ']).next()?.trim();
        let clarity_name = to_clarity_type_name(raw_name);
        self.ident_map
            .insert(raw_name.to_string(), clarity_name.clone());
        if is_public {
            self.exported_symbols.push(clarity_name.clone());
        }

        if !self.out.is_empty() && !self.out.ends_with("\n\n") {
            self.out.push('\n');
        }
        let vis = if is_public { "public " } else { "" };
        let dec_suffix = if decorators.is_empty() {
            String::new()
        } else {
            format!(" marked with {}", decorators.join(", "))
        };
        self.out.push_str(&format!(
            "{}class {}{} {{\n",
            vis, clarity_name, dec_suffix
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
            // Strip visibility modifiers
            let stripped = mrest
                .strip_prefix("public ")
                .or_else(|| mrest.strip_prefix("private "))
                .or_else(|| mrest.strip_prefix("protected "))
                .unwrap_or(mrest)
                .trim_start();
            let mod_offset = mrest.len() - stripped.len();

            if stripped.starts_with("constructor") {
                if let Some(lp) = stripped.find('(')
                    && let Some(rp) = find_matching_delim(stripped, lp, b'(', b')')
                    && let Some(lb) = stripped[rp + 1..].find('{')
                    && let Some(rb) = find_matching_delim(stripped, rp + 1 + lb, b'{', b'}')
                {
                    let params_str = &stripped[lp + 1..rp];
                    for p in split_top_level(params_str, ',', true) {
                        let p = p.trim();
                        if p.is_empty() {
                            continue;
                        }
                        let cleaned_p = p
                            .replace("private ", "")
                            .replace("public ", "")
                            .replace("readonly ", "");
                        if let Some((pname, pty)) = split_colon_top_level(&cleaned_p) {
                            self.out.push_str(&format!(
                                "    needs {}: {}\n",
                                to_clarity_value_name(pname.trim()),
                                map_ts_type(pty.trim(), &self.ident_map)
                            ));
                        }
                    }
                    member_decs.clear();
                    pos += mod_offset + rb + 1;
                    continue;
                }
            }

            // Method: `[async] name(params)[: Ret] { ... }`
            if let Some(lp) = stripped.find('(') {
                let before_lp = stripped[..lp].trim();
                let first_semi_or_nl = stripped.find([';', '\n']).unwrap_or(stripped.len());
                if lp < first_semi_or_nl
                    && let Some(rp) = find_matching_delim(stripped, lp, b'(', b')')
                    && let Some(lb_rel) = stripped[rp + 1..].find('{')
                    && let Some(rb) = find_matching_delim(stripped, rp + 1 + lb_rel, b'{', b'}')
                {
                    let is_async = before_lp.starts_with("async ");
                    let raw_mname = before_lp.strip_prefix("async ").unwrap_or(before_lp).trim();
                    let mname = to_clarity_action_name(raw_mname);
                    let params_raw = &stripped[lp + 1..rp];
                    let ret_raw = stripped[rp + 1..rp + 1 + lb_rel]
                        .trim()
                        .strip_prefix(':')
                        .map(str::trim);
                    let mbody = &stripped[rp + 1 + lb_rel + 1..rb];
                    let decs = std::mem::take(&mut member_decs);
                    let handling = if decs.is_empty() {
                        String::new()
                    } else {
                        format!(" handling {}", decs.join(", "))
                    };
                    let async_kw = if is_async { "async " } else { "" };
                    let (params_clarity, mut local_map) = self.translate_params(params_raw);
                    let ret_clause = ret_raw
                        .map(|r| map_ts_return_type(r, is_async, false, &self.ident_map))
                        .unwrap_or_default();
                    self.out.push_str(&format!(
                        "    {}to {}{}{} {{\n",
                        async_kw,
                        format_action_sig(&mname, &params_clarity),
                        ret_clause,
                        handling
                    ));
                    let translated_body =
                        self.translate_block(mbody, &mut local_map, false, false, None, line);
                    self.out.push_str(&indent_lines(&translated_body, 8));
                    self.out.push_str("    }\n");
                    pos += mod_offset + rb + 1;
                    continue;
                }
            }

            // Fallback: skip one statement inside class
            member_decs.clear();
            let end = find_stmt_end(mrest).max(1);
            pos += end;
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

        let lp = cursor.find('(')?;
        let raw_name = cursor[..lp].trim().split('<').next()?.trim();
        let rp = find_matching_delim(cursor, lp, b'(', b')')?;
        let lb_rel = cursor[rp + 1..].find('{')?;
        let lb = rp + 1 + lb_rel;
        let rb = find_matching_delim(cursor, lb, b'{', b'}')?;

        let params_raw = &cursor[lp + 1..rp];
        let ret_raw = cursor[rp + 1..lb]
            .trim()
            .strip_prefix(':')
            .map(str::trim);
        let body = &cursor[lb + 1..rb];

        let consumed = (rest.len() - cursor.len()) + rb + 1;
        self.write_action(
            raw_name,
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
        if !rhs_after_async.starts_with('(') {
            return None;
        }
        let rp = find_matching_delim(rhs_after_async, 0, b'(', b')')?;
        let after_rp = rhs_after_async[rp + 1..].trim_start();
        let arrow = after_rp.find("=>")?;
        let ret_raw = after_rp[..arrow]
            .trim()
            .strip_prefix(':')
            .map(str::trim);
        let after_arrow = after_rp[arrow + 2..].trim_start();
        let params_raw = &rhs_after_async[1..rp];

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
        let clarity_name = to_clarity_action_name(raw_name);
        if clarity_name == "main" {
            self.has_main = true;
        }
        self.ident_map
            .insert(raw_name.to_string(), clarity_name.clone());
        if is_public {
            self.exported_symbols.push(clarity_name.clone());
        }

        let (params_clarity, mut local_map) = self.translate_params(params_raw);
        let ret_clause = ret_raw
            .map(|r| map_ts_return_type(r, is_async, is_generator, &self.ident_map))
            .unwrap_or_default();
        let ret_record_hint = ret_raw
            .map(|r| map_ts_type(r, &self.ident_map))
            .filter(|t| self.known_records.contains(t));

        let vis = if is_public { "public " } else { "" };
        let prefix = if is_generator {
            "stream to "
        } else if is_async {
            "async to "
        } else {
            "to "
        };

        if !self.out.is_empty() && !self.out.ends_with("\n\n") {
            self.out.push('\n');
        }
        self.out.push_str(&format!(
            "{}{}{}{} {{\n",
            vis,
            prefix,
            format_action_sig(&clarity_name, &params_clarity),
            ret_clause
        ));

        let translated = self.translate_block(
            body,
            &mut local_map,
            is_generator,
            false,
            ret_record_hint.as_deref(),
            line,
        );
        self.out.push_str(&indent_lines(&translated, 4));
        self.out.push_str("}\n\n");
    }

    fn translate_params(&self, params_raw: &str) -> (Vec<(String, String)>, HashMap<String, String>) {
        let mut local_map = self.ident_map.clone();
        let mut params = Vec::new();
        for p in split_top_level(params_raw, ',', true) {
            let p = p.trim();
            if p.is_empty() {
                continue;
            }
            // Strip default value `= ...`
            let p_no_default = if let Some(eq) = find_plain_assignment(p) {
                p[..eq].trim()
            } else {
                p
            };
            if let Some((pname_raw, pty_raw)) = split_colon_top_level(p_no_default) {
                let raw_id = pname_raw.trim().trim_end_matches('?').trim_start_matches("...");
                let opt = pname_raw.trim().ends_with('?');
                let cname = to_clarity_value_name(raw_id);
                let mut cty = map_ts_type(pty_raw.trim(), &self.ident_map);
                if opt && !cty.starts_with("optional ") {
                    cty = format!("optional {}", cty);
                }
                local_map.insert(raw_id.to_string(), cname.clone());
                params.push((cname, cty));
            } else {
                let raw_id = p_no_default.trim().trim_end_matches('?');
                let cname = to_clarity_value_name(raw_id);
                local_map.insert(raw_id.to_string(), cname.clone());
                params.push((cname, "Text".to_string()));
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
                    let (raw_var, ty_ann) = if let Some((v, t)) = split_colon_top_level(lhs) {
                        (v.trim(), Some(map_ts_type(t.trim(), local_map)))
                    } else {
                        (lhs, None)
                    };
                    let cname = to_clarity_value_name(raw_var);
                    let is_mut = mutated.contains(raw_var);
                    let rec_hint = ty_ann
                        .as_deref()
                        .filter(|t| self.known_records.contains(*t));
                    let expr = self.translate_expr(rhs, local_map, rec_hint);
                    local_map.insert(raw_var.to_string(), cname.clone());
                    let mut_kw = if is_mut { "mutable " } else { "" };
                    if let Some(ty) = ty_ann {
                        out.push_str(&format!("{}{}: {} = {}\n", mut_kw, cname, ty, expr));
                    } else {
                        out.push_str(&format!("{}{} = {}\n", mut_kw, cname, expr));
                    }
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
                if is_fallible {
                    out.push_str(&format!("succeed with {}\n", expr));
                } else {
                    out.push_str(&format!("return {}\n", expr));
                }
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

            // `throw ...`
            if starts_with_keyword(s, "throw") {
                self.warnings.push((
                    base_line,
                    format!(
                        "Clarity has no exceptions; replace '{}' with 'fail with ...' and a '... or fails with ...' return type.",
                        truncate_snippet(s)
                    ),
                ));
                out.push_str(&format!("// TODO(clarity-migrate): {}\n", s));
                continue;
            }

            // `console.log(...)`
            if let Some(rest) = s.strip_prefix("console.log(")
                && let Some(inner) = rest.strip_suffix(')')
            {
                let expr = self.translate_expr(inner.trim(), local_map, None);
                out.push_str(&format!("print({})\n", expr));
                continue;
            }

            // `arr.push(x)` -> `append x to arr`
            if let Some((lhs, rhs)) = s.split_once(".push(")
                && let Some(arg) = rhs.strip_suffix(')')
            {
                let target = self.translate_expr(lhs.trim(), local_map, None);
                let val = self.translate_expr(arg.trim(), local_map, None);
                out.push_str(&format!("append {} to {}\n", val, target));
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

            // `x += e` / `x -= e`
            if let Some((lhs, rhs)) = s.split_once("+=") {
                let target = self.translate_expr(lhs.trim(), local_map, None);
                let val = self.translate_expr(rhs.trim(), local_map, None);
                out.push_str(&format!("add {} to {}\n", val, target));
                continue;
            }
            if let Some((lhs, rhs)) = s.split_once("-=") {
                let target = self.translate_expr(lhs.trim(), local_map, None);
                let val = self.translate_expr(rhs.trim(), local_map, None);
                out.push_str(&format!("subtract {} from {}\n", val, target));
                continue;
            }

            // Plain assignment `x = expr`
            if let Some(eq) = find_plain_assignment(s) {
                let lhs = s[..eq].trim();
                let rhs = s[eq + 1..].trim();
                let target = self.translate_expr(lhs, local_map, None);
                let val = self.translate_expr(rhs, local_map, None);
                out.push_str(&format!("set {} to {}\n", target, val));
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
        let mut out = String::new();
        let mut cursor = s.trim();
        let mut first = true;

        loop {
            if first {
                cursor = cursor.strip_prefix("if")?.trim_start();
            } else if let Some(after_else) = cursor.strip_prefix("else") {
                let after_else = after_else.trim_start();
                if let Some(after_if) = after_else.strip_prefix("if") {
                    cursor = after_if.trim_start();
                    out.push_str(" else ");
                } else {
                    let lb = after_else.find('{')?;
                    let rb = find_matching_delim(after_else, lb, b'{', b'}')?;
                    let inner = self.translate_block(
                        &after_else[lb + 1..rb],
                        local_map,
                        is_generator,
                        is_fallible,
                        ret_record_hint,
                        base_line,
                    );
                    out.push_str(" else {\n");
                    out.push_str(&indent_lines(&inner, 4));
                    out.push_str("}\n");
                    return Some(out);
                }
            } else {
                out.push('\n');
                return Some(out);
            }

            let lp = cursor.find('(')?;
            let rp = find_matching_delim(cursor, lp, b'(', b')')?;
            let cond = self.translate_expr(&cursor[lp + 1..rp], local_map, None);
            let after_cond = cursor[rp + 1..].trim_start();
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

            out.push_str(&format!("if {} {{\n", cond));
            out.push_str(&indent_lines(&inner, 4));
            out.push('}');

            cursor = after_cond[rb + 1..].trim_start();
            first = false;
            if cursor.is_empty() {
                out.push('\n');
                return Some(out);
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
            let kw = if is_await {
                "wait for each"
            } else {
                "for each"
            };
            let mut out = format!("{} {} in {} {{\n", kw, cvar, iter_expr);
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
                let range_kw = if inclusive { "through" } else { "to" };
                let mut out = format!(
                    "for each {} from {} {} {} {{\n",
                    cvar, start_c, range_kw, end_c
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

        let mut out = format!("check {} {{\n", scrutinee);
        let mut current_pat: Option<String> = None;
        let mut current_lines: Vec<String> = Vec::new();

        let flush_arm = |pat: Option<String>,
                         lines: &mut Vec<String>,
                         out: &mut String,
                         this: &mut TsMigrator,
                         local_map: &mut HashMap<String, String>| {
            if let Some(p) = pat {
                let raw_body = lines
                    .iter()
                    .filter(|l| l.trim() != "break;" && l.trim() != "break")
                    .cloned()
                    .collect::<Vec<_>>()
                    .join("\n");
                let body = this.translate_block(
                    &raw_body,
                    local_map,
                    is_generator,
                    is_fallible,
                    ret_record_hint,
                    base_line,
                );
                out.push_str(&format!("    when {} {{\n", p));
                out.push_str(&indent_lines(&body, 8));
                out.push_str("    }\n");
            }
            lines.clear();
        };

        for line in inner.lines() {
            let t = line.trim();
            if let Some(rest) = t.strip_prefix("case ")
                && let Some((pat_raw, after_colon)) = rest.split_once(':')
            {
                flush_arm(current_pat.take(), &mut current_lines, &mut out, self, local_map);
                let pat = self.translate_expr(pat_raw.trim(), local_map, None);
                current_pat = Some(pat);
                if !after_colon.trim().is_empty() {
                    current_lines.push(after_colon.trim().to_string());
                }
            } else if let Some(after_colon) = t.strip_prefix("default:") {
                flush_arm(current_pat.take(), &mut current_lines, &mut out, self, local_map);
                current_pat = Some("anything else".to_string());
                if !after_colon.trim().is_empty() {
                    current_lines.push(after_colon.trim().to_string());
                }
            } else if !t.is_empty() {
                current_lines.push(t.to_string());
            }
        }
        flush_arm(current_pat.take(), &mut current_lines, &mut out, self, local_map);
        out.push_str("}\n");
        Some(out)
    }

    fn translate_expr(
        &self,
        raw: &str,
        local_map: &HashMap<String, String>,
        record_hint: Option<&str>,
    ) -> String {
        let s = raw.trim().trim_end_matches(';').trim();
        if s.is_empty() {
            return String::new();
        }

        // `await expr` -> `wait for expr`
        if let Some(rest) = s.strip_prefix("await ") {
            return format!("wait for {}", self.translate_expr(rest, local_map, record_hint));
        }

        // Object literal `{ title, cents: 100 }` with record hint -> `Line Item { title, cents: 100 }`
        if s.starts_with('{') && s.ends_with('}') && let Some(rec) = record_hint {
            let inner = &s[1..s.len() - 1];
            let mut fields = Vec::new();
            for pair in split_top_level(inner, ',', false) {
                let pair = pair.trim();
                if pair.is_empty() {
                    continue;
                }
                if let Some((k, v)) = split_colon_top_level(pair) {
                    fields.push(format!(
                        "{}: {}",
                        to_clarity_value_name(k.trim()),
                        self.translate_expr(v.trim(), local_map, None)
                    ));
                } else {
                    fields.push(self.translate_expr(pair, local_map, None));
                }
            }
            return format!("{} {{ {} }}", rec, fields.join(", "));
        }

        // Ternary `cond ? a : b` -> `if cond { a } else { b }`
        if let Some(q) = find_top_level(s, "?")
            && s.as_bytes().get(q + 1) != Some(&b'?')
            && s.as_bytes().get(q + 1) != Some(&b'.')
        {
            let rest_after_q = &s[q + 1..];
            if let Some(c) = find_top_level(rest_after_q, ":") {
                let cond = self.translate_expr(&s[..q], local_map, None);
                let then_e = self.translate_expr(&rest_after_q[..c], local_map, record_hint);
                let else_e = self.translate_expr(&rest_after_q[c + 1..], local_map, record_hint);
                return format!("if {} {{ {} }} else {{ {} }}", cond, then_e, else_e);
            }
        }

        // `x.length === 0` / `x.length == 0` -> `x is empty`
        for pat in [".length === 0", ".length == 0"] {
            if let Some(target) = s.strip_suffix(pat) {
                let t = self.translate_expr(target, local_map, None);
                return format!("{} is empty", t);
            }
        }
        for pat in [".length > 0", ".length !== 0", ".length != 0"] {
            if let Some(target) = s.strip_suffix(pat) {
                let t = self.translate_expr(target, local_map, None);
                return format!("{} is not empty", t);
            }
        }

        // `x.length` -> `length of (x)`
        if let Some(target) = s.strip_suffix(".length")
            && !target.contains(' ')
        {
            let t = self.translate_expr(target, local_map, None);
            return format!("length of ({})", t);
        }

        rewrite_common_expr(s, local_map, false)
    }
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
        format!(" returning {}", mapped)
    }
}

pub fn map_ts_type(raw: &str, ident_map: &HashMap<String, String>) -> String {
    let t = raw.trim();
    if t.is_empty() {
        return "Nothing".to_string();
    }

    // `T | null` or `T | undefined` -> `optional T`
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
            return format!("optional {}", map_ts_type(non_null[0], ident_map));
        }
    }

    // `T[]` -> `List of T`
    if let Some(elem) = t.strip_suffix("[]") {
        return format!("List of {}", map_ts_type(elem, ident_map));
    }
    if let Some(inner) = unwrap_generic(t, "Array").or_else(|| unwrap_generic(t, "ReadonlyArray")) {
        return format!("List of {}", map_ts_type(inner, ident_map));
    }
    if let Some(inner) = unwrap_generic(t, "Map").or_else(|| unwrap_generic(t, "Record")) {
        let parts = split_top_level(inner, ',', true);
        if parts.len() == 2 {
            return format!(
                "Map of {} to {}",
                map_ts_type(parts[0], ident_map),
                map_ts_type(parts[1], ident_map)
            );
        }
    }
    if let Some(inner) = unwrap_generic(t, "Promise") {
        return map_ts_type(inner, ident_map);
    }
    if let Some(inner) =
        unwrap_generic(t, "AsyncGenerator").or_else(|| unwrap_generic(t, "AsyncIterable"))
    {
        let first = split_top_level(inner, ',', true)
            .first()
            .copied()
            .unwrap_or(inner);
        return format!("Stream of {}", map_ts_type(first, ident_map));
    }

    // Function type `(a: A, b: B) => C` -> `action(A, B) returning C`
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
            "action({}) returning {}",
            params.join(", "),
            map_ts_type(ret.trim(), ident_map)
        );
    }

    match t {
        "string" => "Text".to_string(),
        "boolean" => "Boolean".to_string(),
        "number" | "bigint" => "Whole".to_string(),
        "void" | "undefined" | "never" => "Nothing".to_string(),
        other => {
            if let Some(mapped) = ident_map.get(other) {
                mapped.clone()
            } else {
                let base = other.split('<').next().unwrap_or(other).trim();
                to_clarity_type_name(base)
            }
        }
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

fn format_action_sig(name: &str, params: &[(String, String)]) -> String {
    if params.is_empty() {
        name.to_string()
    } else {
        let p: Vec<String> = params
            .iter()
            .map(|(n, ty)| format!("{}: {}", n, ty))
            .collect();
        format!("{} ({})", name, p.join(", "))
    }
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
            b'\n' if paren == 0 && bracket == 0 && brace == 0 => return i + 1,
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
