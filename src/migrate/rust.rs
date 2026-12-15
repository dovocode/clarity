//! Rust (`.rs`) -> Clarity (`.clarity`) source migrator.

use std::collections::{HashMap, HashSet};

use crate::migrate::MigratedSource;
use crate::migrate::common::{
    find_call_open_paren, find_matching_delim, find_plain_assignment, find_top_level,
    format_action_decl, format_action_signature, format_assignment_stmt, format_call_with_args,
    format_choice_decl, format_compact_if_expr, format_compound_assignment_stmt,
    format_generic_type_usage, format_if_branch_chain, format_list_type, format_match_arm,
    format_optional_type, format_record_literal, indent_lines, line_number_at,
    rewrite_rust_common_expr, simplify_clarity_idioms, split_block_statements, split_top_level,
    strip_c_style_comments,
};
use crate::migrate::naming::{
    to_clarity_action_name, to_clarity_type_name, to_clarity_value_name, to_clarity_variant_name,
};

struct RustMigrator {
    cleaned: String,
    out: String,
    warnings: Vec<(usize, String)>,
    has_main: bool,
    exported_symbols: Vec<String>,
    ident_map: HashMap<String, String>,
    known_records: HashSet<String>,
    known_enums: HashSet<String>,
    declared_mods: HashSet<String>,
}

pub fn migrate_rust_source(source: &str) -> MigratedSource {
    let cleaned = strip_c_style_comments(source);
    let mut m = RustMigrator {
        cleaned,
        out: String::new(),
        warnings: Vec::new(),
        has_main: false,
        exported_symbols: Vec::new(),
        ident_map: HashMap::new(),
        known_records: HashSet::new(),
        known_enums: HashSet::new(),
        declared_mods: HashSet::new(),
    };
    m.migrate_all();
    MigratedSource {
        clarity_code: m.out,
        warnings: m.warnings,
        has_main: m.has_main,
        exported_symbols: m.exported_symbols,
    }
}

impl RustMigrator {
    fn migrate_all(&mut self) {
        let src = self.cleaned.clone();
        // Pre-scan top-level `fn` names so forward references resolve cleanly
        for raw_line in src.lines() {
            let t = raw_line.trim();
            let (_, after_pub, _) = strip_rust_vis(t);
            let after_quals = strip_rust_fn_quals(after_pub).0;
            if let Some(after_fn) = after_quals.strip_prefix("fn ")
                && let Some(lp) = after_fn.find('(')
            {
                let fname = after_fn[..lp].split('<').next().unwrap_or("").trim();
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
        let bytes = src.as_bytes();
        let mut pos = 0usize;

        while pos < bytes.len() {
            while pos < bytes.len() && bytes[pos].is_ascii_whitespace() {
                pos += 1;
            }
            if pos >= bytes.len() {
                break;
            }

            let line = line_number_at(&src, pos);
            let rest = &src[pos..];

            // Skip attributes `#[...]` and `#![...]`
            if rest.starts_with("#[") || rest.starts_with("#![") {
                if let Some(lb) = rest.find('[')
                    && let Some(rb) = find_matching_delim(rest, lb, b'[', b']')
                {
                    pos += rb + 1;
                    continue;
                }
            }

            // Optional `pub` / `pub(crate)`
            let (is_public, after_pub, pub_len) = strip_rust_vis(rest);

            // `mod foo;` (external file module) or inline `mod foo { ... }`
            if starts_with_kw(after_pub, "mod") {
                let semi = after_pub.find(';').unwrap_or(usize::MAX);
                let brace = after_pub.find('{').unwrap_or(usize::MAX);
                if semi < brace {
                    let mod_name = after_pub["mod".len()..semi].trim();
                    if !mod_name.is_empty()
                        && mod_name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                    {
                        self.declared_mods.insert(mod_name.to_string());
                    }
                    pos += pub_len + semi + 1;
                    continue;
                }
                if brace != usize::MAX
                    && let Some(rb) = find_matching_delim(after_pub, brace, b'{', b'}')
                {
                    let mod_name = after_pub["mod".len()..brace].trim();
                    let inner = &after_pub[brace + 1..rb];
                    let inner_migrated = migrate_rust_source(inner);
                    if !self.out.is_empty() && !self.out.ends_with("\n\n") {
                        self.out.push('\n');
                    }
                    let vis = if is_public { "public " } else { "" };
                    self.out.push_str(&format!(
                        "// {}module {} {{\n",
                        vis,
                        to_clarity_value_name(mod_name)
                    ));
                    for l in inner_migrated.clarity_code.lines() {
                        if l.trim().is_empty() {
                            self.out.push_str("//\n");
                        } else {
                            self.out.push_str(&format!("//     {}\n", l));
                        }
                    }
                    self.out.push_str("// }\n\n");
                    pos += pub_len + rb + 1;
                    continue;
                }
            }

            // `use ...;`
            if starts_with_kw(after_pub, "use") {
                if let Some(semi) = after_pub.find(';') {
                    let stmt = after_pub[..semi].trim();
                    self.emit_use(stmt, line);
                    pos += pub_len + semi + 1;
                    continue;
                }
            }

            // `struct Name { ... }`
            if starts_with_kw(after_pub, "struct") {
                if let Some(consumed) = self.emit_struct(after_pub, is_public) {
                    pos += pub_len + consumed;
                    continue;
                }
            }

            // `enum Name { ... }`
            if starts_with_kw(after_pub, "enum") {
                if let Some(consumed) = self.emit_enum(after_pub, is_public) {
                    pos += pub_len + consumed;
                    continue;
                }
            }

            // `type Name = ...;`
            if starts_with_kw(after_pub, "type") {
                if let Some(semi) = after_pub.find(';') {
                    let decl = after_pub[..semi].trim();
                    self.emit_type_alias(decl, is_public);
                    pos += pub_len + semi + 1;
                    continue;
                }
            }

            // `const NAME: T = val;` or `static NAME: T = val;`
            if starts_with_kw(after_pub, "const") || starts_with_kw(after_pub, "static") {
                if let Some(semi) = find_top_level(after_pub, ";") {
                    let decl = after_pub[..semi].trim();
                    self.emit_const_decl(decl, is_public);
                    pos += pub_len + semi + 1;
                    continue;
                }
            }

            // `[const] [async] [unsafe] [extern "..."] fn name(...) ... { ... }`
            if is_rust_fn_start(after_pub) {
                if let Some(consumed) = self.emit_fn(after_pub, is_public, None, line) {
                    pos += pub_len + consumed;
                    continue;
                }
            }

            // `trait Name { ... }`
            if starts_with_kw(after_pub, "trait")
                || (starts_with_kw(after_pub, "unsafe")
                    && starts_with_kw(after_pub["unsafe".len()..].trim_start(), "trait"))
            {
                if let Some(consumed) = self.emit_trait(after_pub, is_public, line) {
                    pos += pub_len + consumed;
                    continue;
                }
            }

            // `macro_rules! name { ... }`
            if starts_with_kw(after_pub, "macro_rules")
                && after_pub["macro_rules".len()..].trim_start().starts_with('!')
            {
                if let Some(consumed) = self.emit_macro_rules(after_pub, line) {
                    pos += pub_len + consumed;
                    continue;
                }
            }

            // `[unsafe] impl [Trait for] Type { ... }`
            if starts_with_kw(after_pub, "impl")
                || (starts_with_kw(after_pub, "unsafe")
                    && starts_with_kw(after_pub["unsafe".len()..].trim_start(), "impl"))
            {
                let impl_slice = if starts_with_kw(after_pub, "unsafe") {
                    after_pub["unsafe".len()..].trim_start()
                } else {
                    after_pub
                };
                let unsafe_off = after_pub.len() - impl_slice.len();
                if let Some(consumed) = self.emit_impl(impl_slice, line) {
                    pos += pub_len + unsafe_off + consumed;
                    continue;
                }
            }

            // Top-level macro invocation: `foo!(...);` / `foo! { ... }` / `foo![...];`
            if let Some(consumed) = self.try_emit_top_level_macro_call(after_pub) {
                pos += pub_len + consumed;
                continue;
            }

            // Fallback: skip to semicolon or next newline
            let end = find_rust_item_end(rest).max(1);
            let snippet = rest[..end].trim();
            if !snippet.is_empty() {
                self.warnings.push((
                    line,
                    format!(
                        "Unsupported top-level Rust construct: {}",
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

    fn emit_use(&mut self, stmt: &str, line: usize) {
        let rest = stmt.strip_prefix("use").unwrap_or(stmt).trim();
        // Skip std::collections (Map/List are built-in) and std::fmt
        if rest.starts_with("std::collections") || rest.starts_with("std::fmt") {
            return;
        }

        // Local crate/super import: `use crate::pricing::{LineItem, calculate_subtotal}` or `use crate::codegen`
        // Local module import: `use crate::foo::bar;`, `use super::...`, `use self::...`,
        // or `use helper::bar;` when `mod helper;` was declared in this file.
        let declared_local = rest
            .split("::")
            .next()
            .map(str::trim)
            .filter(|head| self.declared_mods.contains(*head))
            .map(|_| rest);
        if let Some(local) = rest
            .strip_prefix("crate::")
            .or_else(|| rest.strip_prefix("super::"))
            .or_else(|| rest.strip_prefix("self::"))
            .or(declared_local)
        {
            if let Some((mod_path, syms_raw)) = local.rsplit_once("::") {
                let rel_path = format!("./{}", mod_path.replace("::", "/"));
                let syms_inner = syms_raw.trim().trim_start_matches('{').trim_end_matches('}');
                let mut names = Vec::new();
                for item in syms_inner.split(',') {
                    let item = item.trim();
                    if item.is_empty() || item == "*" {
                        continue;
                    }
                    let orig = item.split(" as ").next().unwrap_or(item).trim();
                    let alias = item.split(" as ").nth(1).map(str::trim).unwrap_or(orig);
                    let cname = if orig.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
                        let t = to_clarity_type_name(orig);
                        self.known_records.insert(t.clone());
                        t
                    } else {
                        to_clarity_value_name(orig)
                    };
                    self.ident_map.insert(alias.to_string(), cname.clone());
                    names.push(cname);
                }
                if !names.is_empty() {
                    self.out.push_str(&format!(
                        "from \"{}\" use {{ {} }}\n",
                        rel_path,
                        names.join(", ")
                    ));
                    return;
                }
            } else {
                let orig = local.split(" as ").next().unwrap_or(local).trim();
                let alias = local.split(" as ").nth(1).map(str::trim).unwrap_or(orig);
                let cname = to_clarity_value_name(orig);
                self.ident_map.insert(alias.to_string(), cname.clone());
                self.out.push_str(&format!(
                    "from \"./{}\" use {{ {} }}\n",
                    orig, cname
                ));
                return;
            }
            self.warnings.push((
                line,
                format!("Could not translate local Rust import '{}'.", stmt),
            ));
            self.out
                .push_str(&format!("// TODO(clarity-migrate): {};\n", stmt));
            return;
        }

        // External crate import: `use other_crate::calc_tax;` or `use other_crate::{a, b};`
        let crate_name = rest.split("::").next().unwrap_or(rest).trim();
        if !crate_name.is_empty() && !matches!(crate_name, "std" | "core" | "alloc") {
            if let Some((_, syms_raw)) = rest.split_once("::")
                && !syms_raw.contains("::")
            {
                let syms_inner = syms_raw.trim().trim_start_matches('{').trim_end_matches('}');
                let mut names = Vec::new();
                for item in syms_inner.split(',') {
                    let item = item.trim();
                    if item.is_empty() || item == "*" {
                        continue;
                    }
                    let orig = item.split(" as ").next().unwrap_or(item).trim();
                    let alias = item.split(" as ").nth(1).map(str::trim).unwrap_or(orig);
                    let cname = if orig.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
                        to_clarity_type_name(orig)
                    } else {
                        to_clarity_value_name(orig)
                    };
                    self.ident_map.insert(alias.to_string(), cname.clone());
                    names.push(cname);
                }
                if !names.is_empty() {
                    self.out.push_str(&format!(
                        "from rust \"{}\" use {{ {} }}\n",
                        crate_name,
                        names.join(", ")
                    ));
                    return;
                }
            }
            let alias = to_clarity_value_name(crate_name);
            self.ident_map.insert(crate_name.to_string(), alias.clone());
            self.out
                .push_str(&format!("from rust \"{}\" as {}\n", crate_name, alias));
        }
    }

    fn emit_struct(&mut self, rest: &str, is_public: bool) -> Option<usize> {
        let after_kw = rest.strip_prefix("struct")?.trim_start();
        let kw_offset = rest.len() - after_kw.len();
        let lb = after_kw.find('{').unwrap_or(usize::MAX);
        let lp = after_kw.find('(').unwrap_or(usize::MAX);
        let semi = after_kw.find(';').unwrap_or(usize::MAX);

        // Unit struct: `struct Marker;`
        if semi < lb && semi < lp {
            let raw_name = after_kw[..semi].split(['<', ' ']).next()?.trim();
            let clarity_name = to_clarity_type_name(raw_name);
            self.ident_map
                .insert(raw_name.to_string(), clarity_name.clone());
            self.known_records.insert(clarity_name.clone());
            if is_public {
                self.exported_symbols.push(clarity_name.clone());
            }
            if !self.out.is_empty() && !self.out.ends_with("\n\n") {
                self.out.push('\n');
            }
            let vis = if is_public { "public " } else { "" };
            self.out
                .push_str(&format!("{}record {} {{}}\n\n", vis, clarity_name));
            return Some(kw_offset + semi + 1);
        }

        // Tuple struct: `struct UserId(pub String);`
        if lp < lb {
            let rp = find_matching_delim(after_kw, lp, b'(', b')')?;
            let raw_name = after_kw[..lp].split(['<', ' ']).next()?.trim();
            let clarity_name = to_clarity_type_name(raw_name);
            self.ident_map
                .insert(raw_name.to_string(), clarity_name.clone());
            self.known_records.insert(clarity_name.clone());
            if is_public {
                self.exported_symbols.push(clarity_name.clone());
            }
            if !self.out.is_empty() && !self.out.ends_with("\n\n") {
                self.out.push('\n');
            }
            let vis = if is_public { "public " } else { "" };
            self.out
                .push_str(&format!("{}record {} {{\n", vis, clarity_name));
            let elems: Vec<&str> = split_top_level(&after_kw[lp + 1..rp], ',', true)
                .into_iter()
                .map(|e| strip_rust_vis(strip_leading_attrs(e.trim())).1.trim())
                .filter(|e| !e.is_empty())
                .collect();
            for (idx, ty) in elems.iter().enumerate() {
                let fname = if elems.len() == 1 {
                    "value".to_string()
                } else {
                    format!("field_{}", idx + 1)
                };
                self.out.push_str(&format!(
                    "    {}: {}\n",
                    fname,
                    map_rust_type(ty, &self.ident_map)
                ));
            }
            self.out.push_str("}\n\n");
            let mut end = rp + 1;
            if let Some(semi_rel) = after_kw[end..].find(';') {
                end += semi_rel + 1;
            }
            return Some(kw_offset + end);
        }

        // Named-field struct: `struct Name { ... }`
        let lb = rest.find('{')?;
        let rb = find_matching_delim(rest, lb, b'{', b'}')?;
        let header = rest["struct".len()..lb].trim();
        let raw_name = header.split(['<', ' ']).next()?.trim();
        let clarity_name = to_clarity_type_name(raw_name);
        self.ident_map
            .insert(raw_name.to_string(), clarity_name.clone());
        self.known_records.insert(clarity_name.clone());
        if is_public {
            self.exported_symbols.push(clarity_name.clone());
        }

        if !self.out.is_empty() && !self.out.ends_with("\n\n") {
            self.out.push('\n');
        }
        let vis = if is_public { "public " } else { "" };
        self.out
            .push_str(&format!("{}record {} {{\n", vis, clarity_name));
        for field in split_top_level(&rest[lb + 1..rb], ',', true) {
            let f = field.trim();
            if f.is_empty() {
                continue;
            }
            // Strip leading `#[...]` attribute on field if any
            let f = strip_leading_attrs(f);
            let (_, f, _) = strip_rust_vis(f);
            if let Some((fname_raw, fty_raw)) = f.split_once(':') {
                let fname = to_clarity_value_name(fname_raw.trim());
                let fty = map_rust_type(fty_raw.trim(), &self.ident_map);
                self.out.push_str(&format!("    {}: {}\n", fname, fty));
            }
        }
        self.out.push_str("}\n\n");
        Some(rb + 1)
    }

    fn emit_enum(&mut self, rest: &str, is_public: bool) -> Option<usize> {
        let lb = rest.find('{')?;
        let rb = find_matching_delim(rest, lb, b'{', b'}')?;
        let header = rest["enum".len()..lb].trim();
        let raw_name = header.split(['<', ' ']).next()?.trim();
        let clarity_name = to_clarity_type_name(raw_name);
        self.ident_map
            .insert(raw_name.to_string(), clarity_name.clone());
        self.known_enums.insert(clarity_name.clone());
        if is_public {
            self.exported_symbols.push(clarity_name.clone());
        }

        if !self.out.is_empty() && !self.out.ends_with("\n\n") {
            self.out.push('\n');
        }
        let vis = if is_public { "public " } else { "" };
        let mut variants: Vec<(String, Vec<(String, String)>)> = Vec::new();

        for variant in split_top_level(&rest[lb + 1..rb], ',', true) {
            let v = strip_leading_attrs(variant.trim());
            if v.is_empty() {
                continue;
            }
            if let Some(vlb) = v.find('{')
                && let Some(vrb) = find_matching_delim(v, vlb, b'{', b'}')
            {
                let vname = to_clarity_variant_name(v[..vlb].trim());
                let mut fields = Vec::new();
                for f in split_top_level(&v[vlb + 1..vrb], ',', true) {
                    let f = f.trim();
                    if let Some((k, ty)) = f.split_once(':') {
                        fields.push((
                            to_clarity_value_name(k.trim()),
                            map_rust_type(ty.trim(), &self.ident_map),
                        ));
                    }
                }
                variants.push((vname, fields));
            } else if let Some(vlp) = v.find('(')
                && let Some(vrp) = find_matching_delim(v, vlp, b'(', b')')
            {
                let vname = to_clarity_variant_name(v[..vlp].trim());
                let tuple_types: Vec<&str> = split_top_level(&v[vlp + 1..vrp], ',', true)
                    .into_iter()
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                    .collect();
                let mut fields = Vec::new();
                for (idx, ty) in tuple_types.iter().enumerate() {
                    let fname = if tuple_types.len() == 1 {
                        "value".to_string()
                    } else {
                        format!("field_{}", idx + 1)
                    };
                    fields.push((fname, map_rust_type(ty, &self.ident_map)));
                }
                variants.push((vname, fields));
            } else {
                let vname = to_clarity_variant_name(v.split('=').next().unwrap_or(v).trim());
                variants.push((vname, Vec::new()));
            }
        }
        self.out
            .push_str(&format_choice_decl(vis, &clarity_name, "", &variants));
        Some(rb + 1)
    }

    fn emit_type_alias(&mut self, decl: &str, is_public: bool) {
        let rest = decl.strip_prefix("type").unwrap_or(decl).trim();
        let Some((lhs, rhs)) = rest.split_once('=') else {
            return;
        };
        let raw_name = lhs.trim().split('<').next().unwrap_or(lhs.trim()).trim();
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
        self.out.push_str(&format!(
            "{}type {} = {}\n\n",
            vis,
            clarity_name,
            map_rust_type(rhs.trim(), &self.ident_map)
        ));
    }

    fn emit_const_decl(&mut self, decl: &str, is_public: bool) {
        let rest = decl
            .strip_prefix("const")
            .or_else(|| decl.strip_prefix("static"))
            .unwrap_or(decl)
            .trim();
        let Some((lhs, rhs)) = rest.split_once('=') else {
            return;
        };
        let (raw_name, ty_opt) = if let Some((n, t)) = lhs.split_once(':') {
            (n.trim(), Some(map_rust_type(t.trim(), &self.ident_map)))
        } else {
            (lhs.trim(), None)
        };
        let cname = to_clarity_value_name(raw_name);
        self.ident_map.insert(raw_name.to_string(), cname.clone());
        let val = self.translate_expr(rhs.trim(), &self.ident_map);
        let vis = if is_public { "public " } else { "" };
        if let Some(ty) = ty_opt {
            self.out
                .push_str(&format!("{}constant {}: {} = {}\n\n", vis, cname, ty, val));
        } else {
            self.out
                .push_str(&format!("{}constant {} = {}\n\n", vis, cname, val));
        }
    }

    fn emit_trait(&mut self, rest: &str, is_public: bool, line: usize) -> Option<usize> {
        let after_unsafe = if starts_with_kw(rest, "unsafe") {
            rest["unsafe".len()..].trim_start()
        } else {
            rest
        };
        let after_kw = after_unsafe.strip_prefix("trait")?.trim_start();
        let lb = after_kw.find('{')?;
        let rb = find_matching_delim(after_kw, lb, b'{', b'}')?;
        let header = after_kw[..lb].trim();
        let raw_name = header.split(['<', ':', ' ']).next()?.trim();
        let clarity_name = to_clarity_type_name(raw_name);
        self.ident_map
            .insert(raw_name.to_string(), clarity_name.clone());

        if !self.out.is_empty() && !self.out.ends_with("\n\n") {
            self.out.push('\n');
        }
        let vis = if is_public { "public " } else { "" };
        self.out
            .push_str(&format!("// {}interface {} {{\n", vis, clarity_name));

        let body = &after_kw[lb + 1..rb];
        let bbytes = body.as_bytes();
        let mut pos = 0usize;
        while pos < bbytes.len() {
            while pos < bbytes.len() && bbytes[pos].is_ascii_whitespace() {
                pos += 1;
            }
            if pos >= bbytes.len() {
                break;
            }
            let mrest = &body[pos..];
            if mrest.starts_with("#[") {
                if let Some(alb) = mrest.find('[')
                    && let Some(arb) = find_matching_delim(mrest, alb, b'[', b']')
                {
                    pos += arb + 1;
                    continue;
                }
            }
            if is_rust_fn_start(mrest) {
                let semi = mrest.find(';').unwrap_or(usize::MAX);
                let mlb = mrest.find('{').unwrap_or(usize::MAX);
                if semi < mlb {
                    // Trait method signature without default body
                    let sig_raw = mrest[..semi].trim();
                    let (after_q, is_async) = strip_rust_fn_quals(sig_raw);
                    if let Some(after_fn) = after_q.strip_prefix("fn")
                        && let Some(lp) = after_fn.find('(')
                        && let Some(rp) = find_matching_delim(after_fn, lp, b'(', b')')
                    {
                        let mname = to_clarity_action_name(
                            after_fn[..lp].trim().split('<').next().unwrap_or("").trim(),
                        );
                        let params_raw = &after_fn[lp + 1..rp];
                        let ret_raw = after_fn[rp + 1..]
                            .trim()
                            .strip_prefix("->")
                            .map(|r| r.split("where").next().unwrap_or(r).trim());
                        let mut pmap = self.ident_map.clone();
                        pmap.insert("Self".to_string(), clarity_name.clone());
                        let mut plist = Vec::new();
                        for p in split_top_level(params_raw, ',', true) {
                            let p = p.trim();
                            if p.is_empty()
                                || matches!(p, "self" | "&self" | "&mut self" | "mut self")
                            {
                                continue;
                            }
                            if let Some((pn, pt)) = p.split_once(':') {
                                let pn = pn.trim().strip_prefix("mut ").unwrap_or(pn.trim());
                                plist.push(format!(
                                    "{}: {}",
                                    to_clarity_value_name(pn),
                                    map_rust_type(pt.trim(), &pmap)
                                ));
                            }
                        }
                        let async_kw = if is_async { "async " } else { "" };
                        let ret_clause = ret_raw
                            .map(|r| {
                                let m = map_rust_type(r, &pmap);
                                if m == "Nothing" {
                                    String::new()
                                } else {
                                    format!(" returns {}", m)
                                }
                            })
                            .unwrap_or_default();
                        self.out.push_str(&format!(
                            "//     {}function {}({}){}\n",
                            async_kw,
                            mname,
                            plist.join(", "),
                            ret_clause
                        ));
                    }
                    pos += semi + 1;
                    continue;
                } else if mlb != usize::MAX
                    && let Some(mrb) = find_matching_delim(mrest, mlb, b'{', b'}')
                {
                    let mut sub = RustMigrator {
                        cleaned: String::new(),
                        out: String::new(),
                        warnings: Vec::new(),
                        has_main: false,
                        exported_symbols: Vec::new(),
                        ident_map: self.ident_map.clone(),
                        known_records: self.known_records.clone(),
                        known_enums: self.known_enums.clone(),
                        declared_mods: self.declared_mods.clone(),
                    };
                    sub.emit_fn(&mrest[..=mrb], false, Some(&clarity_name), line);
                    for l in sub.out.lines() {
                        if !l.trim().is_empty() {
                            self.out.push_str(&format!("//     {}\n", l));
                        }
                    }
                    pos += mrb + 1;
                    continue;
                }
            }
            let end = find_rust_item_end(mrest).max(1);
            pos += end;
        }
        self.out.push_str("// }\n\n");
        Some((rest.len() - after_kw.len()) + rb + 1)
    }

    fn emit_impl(&mut self, rest: &str, line: usize) -> Option<usize> {
        let lb = rest.find('{')?;
        let rb = find_matching_delim(rest, lb, b'{', b'}')?;
        let header = rest["impl".len()..lb].trim();
        // Strip leading generic params `impl<T> ...`
        let header_no_gen = if header.starts_with('<')
            && let Some(gt) = find_matching_delim(header, 0, b'<', b'>')
        {
            header[gt + 1..].trim()
        } else {
            header
        };
        let header_no_where = header_no_gen
            .split(" where ")
            .next()
            .unwrap_or(header_no_gen)
            .trim();

        // Trait impl: `impl Display for Order { ... }` -> translate methods cleanly for review!
        let (trait_header, target_raw) = if let Some((tr, ty)) = header_no_where.split_once(" for ")
        {
            let tr_name = to_clarity_type_name(tr.trim().split('<').next().unwrap_or(tr.trim()));
            let ty_clean = ty.trim().split('<').next().unwrap_or(ty.trim()).trim();
            (Some(tr_name), ty_clean)
        } else {
            let ty_clean = header_no_where
                .split('<')
                .next()
                .unwrap_or(header_no_where)
                .trim();
            (None, ty_clean)
        };

        let target_clarity = self
            .ident_map
            .get(target_raw)
            .cloned()
            .unwrap_or_else(|| to_clarity_type_name(target_raw));

        if let Some(ref tr_name) = trait_header {
            if !self.out.is_empty() && !self.out.ends_with("\n\n") {
                self.out.push('\n');
            }
            self.out
                .push_str(&format!("// implement {} for {}\n", tr_name, target_clarity));
        }

        let body = &rest[lb + 1..rb];
        let bbytes = body.as_bytes();
        let mut pos = 0usize;
        while pos < bbytes.len() {
            while pos < bbytes.len() && bbytes[pos].is_ascii_whitespace() {
                pos += 1;
            }
            if pos >= bbytes.len() {
                break;
            }
            let mrest = &body[pos..];
            if mrest.starts_with("#[") {
                if let Some(alb) = mrest.find('[')
                    && let Some(arb) = find_matching_delim(mrest, alb, b'[', b']')
                {
                    pos += arb + 1;
                    continue;
                }
            }
            let (is_pub, after_pub, pub_len) = strip_rust_vis(mrest);
            if is_rust_fn_start(after_pub) {
                if let Some(consumed) =
                    self.emit_fn(after_pub, is_pub, Some(&target_clarity), line)
                {
                    pos += pub_len + consumed;
                    continue;
                }
            }
            let end = find_rust_item_end(mrest).max(1);
            pos += end;
        }
        Some(rb + 1)
    }

    fn emit_fn(
        &mut self,
        rest: &str,
        is_public: bool,
        self_type: Option<&str>,
        line: usize,
    ) -> Option<usize> {
        let (mut cursor, is_async) = strip_rust_fn_quals(rest);
        cursor = cursor.strip_prefix("fn")?.trim_start();

        let lp = cursor.find('(')?;
        let raw_name = cursor[..lp].trim().split('<').next()?.trim();
        let rp = find_matching_delim(cursor, lp, b'(', b')')?;
        let lb_rel = cursor[rp + 1..].find('{')?;
        let lb = rp + 1 + lb_rel;
        let rb = find_matching_delim(cursor, lb, b'{', b'}')?;

        let params_raw = &cursor[lp + 1..rp];
        let ret_section = cursor[rp + 1..lb].trim();
        let ret_raw = ret_section
            .strip_prefix("->")
            .map(|r| r.split("where").next().unwrap_or(r).trim());
        let body = &cursor[lb + 1..rb];

        let clarity_name = to_clarity_action_name(raw_name);
        if clarity_name == "main" {
            self.has_main = true;
        }
        self.ident_map
            .insert(raw_name.to_string(), clarity_name.clone());
        if is_public {
            self.exported_symbols.push(clarity_name.clone());
        }

        let mut local_map = self.ident_map.clone();
        if let Some(sty) = self_type {
            local_map.insert("Self".to_string(), sty.to_string());
        }
        let mut params = Vec::new();
        for p in split_top_level(params_raw, ',', true) {
            let p = p.trim();
            if p.is_empty() {
                continue;
            }
            if p == "self" || p == "&self" || p == "&mut self" || p == "mut self" {
                let sty = self_type.unwrap_or("Self").to_string();
                local_map.insert("self".to_string(), "item".to_string());
                params.push(("item".to_string(), sty));
                continue;
            }
            if let Some((pname_raw, pty_raw)) = p.split_once(':') {
                let raw_id = pname_raw.trim().strip_prefix("mut ").unwrap_or(pname_raw.trim());
                let cname = to_clarity_value_name(raw_id);
                let cty = map_rust_type(pty_raw.trim(), &local_map);
                local_map.insert(raw_id.to_string(), cname.clone());
                params.push((cname, cty));
            }
        }

        let (ret_clause, is_fallible, has_return_value) = match ret_raw {
            Some(r) => {
                let mapped = map_rust_type(r, &local_map);
                let fallible = mapped.contains(" or error ") || mapped.contains(" ! ");
                if mapped == "Nothing" {
                    (String::new(), false, false)
                } else {
                    (format!(" returns {}", mapped), fallible, true)
                }
            }
            None => (String::new(), false, false),
        };

        if !self.out.is_empty() && !self.out.ends_with("\n\n") {
            self.out.push('\n');
        }
        let vis = if is_public { "public " } else { "" };
        let async_kw = if is_async { "async " } else { "" };
        let sig = format_action_signature(
            &format!("{}{}function ", vis, async_kw),
            &clarity_name,
            "",
            &params,
            &ret_clause,
        );
        let translated =
            self.translate_block(body, &mut local_map, is_fallible, has_return_value, line);
        self.out.push_str(&format_action_decl(
            &sig,
            &translated,
            !has_return_value,
            0,
        ));
        self.out.push('\n');

        let consumed = (rest.len() - cursor.len()) + rb + 1;
        Some(consumed)
    }

    fn translate_block(
        &mut self,
        body: &str,
        local_map: &mut HashMap<String, String>,
        is_fallible: bool,
        has_tail_return: bool,
        base_line: usize,
    ) -> String {
        let stmts = split_block_statements(body);
        let total = stmts.len();
        let mut out = String::new();

        for (idx, stmt) in stmts.into_iter().enumerate() {
            let s = stmt.trim();
            if s.is_empty() {
                continue;
            }
            let is_last = idx + 1 == total;

            // `let [mut] x [: T] = expr [else { ... }]`
            if let Some(rest) = s.strip_prefix("let ") {
                if let Some(eq) = find_plain_assignment(rest) {
                    let lhs = rest[..eq].trim();
                    let rhs = rest[eq + 1..].trim();

                    // Rust `let Pat = expr else { ... }` (let-else) — never hijack `let x = if ... { ... } else { ... }`!
                    if !starts_with_kw(rhs, "if")
                        && let Some(else_pos) = find_top_level_else_block(rhs)
                    {
                        let expr_raw = rhs[..else_pos].trim();
                        let after_else = rhs[else_pos..].trim_start().strip_prefix("else").unwrap_or("").trim_start();
                        if let Some(elb) = after_else.find('{')
                            && let Some(erb) = find_matching_delim(after_else, elb, b'{', b'}')
                        {
                            let scrutinee = self.translate_expr(expr_raw, local_map);
                            let mut pat_bindings = HashMap::new();
                            let pat = translate_rust_pattern(lhs, &mut pat_bindings);
                            for (k, v) in &pat_bindings {
                                local_map.insert(k.clone(), v.clone());
                            }
                            let fallback_pat = if pat.starts_with("some(") || pat == "some" {
                                "none"
                            } else {
                                "otherwise"
                            };
                            let else_body = self.translate_block(
                                &after_else[elb + 1..erb],
                                local_map,
                                is_fallible,
                                false,
                                base_line,
                            );
                            let bound_vals: Vec<String> = {
                                let mut vs: Vec<String> = pat_bindings.values().cloned().collect();
                                vs.sort();
                                vs
                            };
                            if bound_vals.len() == 1 {
                                let b = &bound_vals[0];
                                out.push_str(&format!("let {} = match {} {{\n", b, scrutinee));
                                out.push_str(&format!("    when {} {{ {} }}\n", pat, b));
                                out.push_str(&format_match_arm(fallback_pat, None, &else_body));
                                out.push_str("}\n");
                            } else if bound_vals.len() > 1 {
                                let tup = format!("({})", bound_vals.join(", "));
                                out.push_str(&format!("let {} = match {} {{\n", tup, scrutinee));
                                out.push_str(&format!("    when {} {{ {} }}\n", pat, tup));
                                out.push_str(&format_match_arm(fallback_pat, None, &else_body));
                                out.push_str("}\n");
                            } else {
                                out.push_str(&format!("match {} {{\n", scrutinee));
                                out.push_str(&format!("    when {} {{}}\n", pat));
                                out.push_str(&format_match_arm(fallback_pat, None, &else_body));
                                out.push_str("}\n");
                            }
                            continue;
                        }
                    }

                    let (lhs_no_ty, ty_ann) = if let Some(colon) = find_top_level(lhs, ":") {
                        (lhs[..colon].trim(), Some(map_rust_type(lhs[colon + 1..].trim(), local_map)))
                    } else {
                        (lhs, None)
                    };

                    let expr = if starts_with_kw(rhs, "if") {
                        let candidate = self.translate_expr(rhs, local_map);
                        if candidate.starts_with("if ") {
                            candidate
                        } else {
                            self.translate_if_chain(rhs, local_map, is_fallible, false, base_line)
                                .map(|s| s.trim_end().to_string())
                                .unwrap_or(candidate)
                        }
                    } else if starts_with_kw(rhs, "match") {
                        self.translate_match(rhs, local_map, is_fallible, false, base_line)
                            .map(|s| s.trim_end().to_string())
                            .unwrap_or_else(|| self.translate_expr(rhs, local_map))
                    } else {
                        self.translate_expr(rhs, local_map)
                    };

                    // Tuple destructuring: `let (a, mut b) = expr`
                    if lhs_no_ty.starts_with('(') && lhs_no_ty.ends_with(')') {
                        let inner = &lhs_no_ty[1..lhs_no_ty.len() - 1];
                        let mut vars = Vec::new();
                        for part in split_top_level(inner, ',', false) {
                            let p = part.trim();
                            if p.is_empty() {
                                continue;
                            }
                            let (m, raw_v) = if let Some(am) = p.strip_prefix("mut ") {
                                (true, am.trim())
                            } else {
                                (false, p)
                            };
                            let cv = to_clarity_value_name(raw_v);
                            if raw_v != "_" {
                                local_map.insert(raw_v.to_string(), cv.clone());
                            }
                            if m {
                                vars.push(format!("variable {}", cv));
                            } else {
                                vars.push(cv);
                            }
                        }
                        if let Some(ty) = ty_ann {
                            out.push_str(&format!("let ({}): {} = {}\n", vars.join(", "), ty, expr));
                        } else {
                            out.push_str(&format!("let ({}) = {}\n", vars.join(", "), expr));
                        }
                        continue;
                    }

                    // Struct destructuring: `let User { name, age } = user`
                    if let Some(lb) = lhs_no_ty.find('{')
                        && lhs_no_ty.ends_with('}')
                    {
                        let ty_raw = lhs_no_ty[..lb].trim();
                        let clarity_ty = local_map
                            .get(ty_raw)
                            .cloned()
                            .unwrap_or_else(|| to_clarity_type_name(ty_raw));
                        let inner = &lhs_no_ty[lb + 1..lhs_no_ty.len() - 1];
                        let mut fields = Vec::new();
                        for part in split_top_level(inner, ',', false) {
                            let p = part.trim();
                            if p.is_empty() || p == ".." {
                                continue;
                            }
                            let bind_raw = p.split(':').last().unwrap_or(p).trim();
                            let bind_raw = bind_raw.strip_prefix("mut ").unwrap_or(bind_raw).trim();
                            let cv = to_clarity_value_name(bind_raw);
                            if bind_raw != "_" {
                                local_map.insert(bind_raw.to_string(), cv.clone());
                            }
                            fields.push(cv);
                        }
                        out.push_str(&format!("let {} {{ {} }} = {}\n", clarity_ty, fields.join(", "), expr));
                        continue;
                    }

                    let (is_mut, raw_var) = if let Some(after_mut) = lhs_no_ty.strip_prefix("mut ") {
                        (true, after_mut.trim())
                    } else {
                        (false, lhs_no_ty)
                    };
                    let cvar = to_clarity_value_name(raw_var);
                    local_map.insert(raw_var.to_string(), cvar.clone());
                    let mut_kw = if is_mut { "variable " } else { "let " };
                    if let Some(ty) = ty_ann {
                        out.push_str(&format!("{}{}: {} = {}\n", mut_kw, cvar, ty, expr));
                    } else {
                        out.push_str(&format!("{}{} = {}\n", mut_kw, cvar, expr));
                    }
                    continue;
                } else {
                    // Uninitialized `let [mut] x [: T]`
                    let (is_mut, rest_clean) = if let Some(am) = rest.trim().strip_prefix("mut ") {
                        (true, am.trim())
                    } else {
                        (false, rest.trim())
                    };
                    let (raw_var, ty_ann) = if let Some((v, t)) = rest_clean.split_once(':') {
                        (v.trim(), Some(map_rust_type(t.trim(), local_map)))
                    } else {
                        (rest_clean, None)
                    };
                    let cvar = to_clarity_value_name(raw_var);
                    local_map.insert(raw_var.to_string(), cvar.clone());
                    let mut_kw = if is_mut { "variable " } else { "let " };
                    if let Some(ty) = ty_ann {
                        out.push_str(&format!("{}{}: {} = none\n", mut_kw, cvar, ty));
                    } else {
                        out.push_str(&format!("{}{} = none\n", mut_kw, cvar));
                    }
                    continue;
                }
            }

            // `if let Pat = expr { ... } [else { ... }]` -> `check expr { when pat { ... } ... }`
            if starts_with_kw(s, "if")
                && starts_with_kw(s["if".len()..].trim_start(), "let")
            {
                if let Some(translated) = self.translate_if_let(
                    s,
                    local_map,
                    is_fallible,
                    has_tail_return && is_last,
                    base_line,
                ) {
                    out.push_str(&translated);
                    continue;
                }
            }

            // `if ... { ... } [else ...]`
            if starts_with_kw(s, "if") {
                if let Some(translated) =
                    self.translate_if_chain(s, local_map, is_fallible, has_tail_return && is_last, base_line)
                {
                    out.push_str(&translated);
                    continue;
                }
            }

            // `match ... { ... }`
            if starts_with_kw(s, "match") {
                if let Some(translated) =
                    self.translate_match(s, local_map, is_fallible, has_tail_return && is_last, base_line)
                {
                    out.push_str(&translated);
                    continue;
                }
            }

            // `for ... in ... { ... }`
            if starts_with_kw(s, "for") {
                if let Some(translated) =
                    self.translate_for_loop(s, local_map, is_fallible, base_line)
                {
                    out.push_str(&translated);
                    continue;
                }
            }

            // `while let Pat = expr { ... }`
            if starts_with_kw(s, "while")
                && starts_with_kw(s["while".len()..].trim_start(), "let")
            {
                if let Some(translated) =
                    self.translate_while_let(s, local_map, is_fallible, base_line)
                {
                    out.push_str(&translated);
                    continue;
                }
            }

            // `while ... { ... }`
            if starts_with_kw(s, "while") {
                if let Some(lb) = find_top_level(s, "{")
                    && let Some(rb) = find_matching_delim(s, lb, b'{', b'}')
                {
                    let cond = self.translate_expr(s["while".len()..lb].trim(), local_map);
                    let inner =
                        self.translate_block(&s[lb + 1..rb], local_map, is_fallible, false, base_line);
                    out.push_str(&format!("while {} {{\n", cond));
                    out.push_str(&indent_lines(&inner, 4));
                    out.push_str("}\n");
                    continue;
                }
            }

            // `loop { ... }`
            if starts_with_kw(s, "loop") {
                if let Some(lb) = s.find('{')
                    && let Some(rb) = find_matching_delim(s, lb, b'{', b'}')
                {
                    let inner =
                        self.translate_block(&s[lb + 1..rb], local_map, is_fallible, false, base_line);
                    out.push_str("while true {\n");
                    out.push_str(&indent_lines(&inner, 4));
                    out.push_str("}\n");
                    continue;
                }
            }

            // `return ...`
            if s == "return" {
                out.push_str("return\n");
                continue;
            }
            if let Some(rest) = s.strip_prefix("return ") {
                out.push_str(&self.emit_return_expr(rest.trim(), local_map, is_fallible));
                continue;
            }

            if s == "break" || s == "continue" {
                out.push_str(s);
                out.push('\n');
                continue;
            }

            // Rust macro invocation statement: `println!(...)`, `assert_eq!(...)`, `panic!(...)`, `my_macro!(...)`
            if let Some(translated) = self.try_translate_macro_invocation(s, local_map) {
                out.push_str(&translated);
                out.push('\n');
                continue;
            }

            // `xs.push(v)` -> `append v to xs`
            if let Some((lhs, rhs)) = s.split_once(".push(")
                && let Some(arg) = rhs.strip_suffix(')')
                && is_simple_receiver(lhs)
            {
                let target = self.translate_expr(lhs.trim(), local_map);
                let val = self.translate_expr(arg.trim(), local_map);
                out.push_str(&format!("append {} to {}\n", val, target));
                continue;
            }

            // `map.insert(k, v)` -> `set map[k] to v`
            if let Some((lhs, rhs)) = s.split_once(".insert(")
                && let Some(inner) = rhs.strip_suffix(')')
                && is_simple_receiver(lhs)
            {
                let args = split_top_level(inner, ',', false);
                if args.len() == 2 {
                    let target = self.translate_expr(lhs.trim(), local_map);
                    let k = self.translate_expr(args[0].trim(), local_map);
                    let v = self.translate_expr(args[1].trim(), local_map);
                    out.push_str(&format!("set {}[{}] to {}\n", target, k, v));
                    continue;
                }
            }

            // `map.remove(k)` -> `remove k from map`
            if let Some((lhs, rhs)) = s.split_once(".remove(")
                && let Some(arg) = rhs.strip_suffix(')')
                && is_simple_receiver(lhs)
            {
                let target = self.translate_expr(lhs.trim(), local_map);
                let k = self.translate_expr(arg.trim(), local_map);
                out.push_str(&format!("remove {} from {}\n", k, target));
                continue;
            }

            // `x += e` / `x -= e` / `x *= e` / `x /= e`
            if let Some((lhs, rhs)) = s.split_once("+=") {
                let target = self.translate_expr(lhs.trim(), local_map);
                let val = self.translate_expr(rhs.trim(), local_map);
                out.push_str(&format_compound_assignment_stmt(&target, "+=", &val));
                out.push('\n');
                continue;
            }
            if let Some((lhs, rhs)) = s.split_once("-=") {
                let target = self.translate_expr(lhs.trim(), local_map);
                let val = self.translate_expr(rhs.trim(), local_map);
                out.push_str(&format_compound_assignment_stmt(&target, "-=", &val));
                out.push('\n');
                continue;
            }
            if let Some((lhs, rhs)) = s.split_once("*=") {
                let target = self.translate_expr(lhs.trim(), local_map);
                let val = self.translate_expr(rhs.trim(), local_map);
                out.push_str(&format_compound_assignment_stmt(&target, "*=", &val));
                out.push('\n');
                continue;
            }
            if let Some((lhs, rhs)) = s.split_once("/=") {
                let target = self.translate_expr(lhs.trim(), local_map);
                let val = self.translate_expr(rhs.trim(), local_map);
                out.push_str(&format_compound_assignment_stmt(&target, "/=", &val));
                out.push('\n');
                continue;
            }

            // Plain assignment `x = expr`
            if let Some(eq) = find_plain_assignment(s) {
                let lhs = s[..eq].trim();
                let rhs = s[eq + 1..].trim();
                let target = self.translate_expr(lhs, local_map);
                let val = self.translate_expr(rhs, local_map);
                out.push_str(&format_assignment_stmt(&target, &val));
                out.push('\n');
                continue;
            }

            // Tail expression in a function with return type
            if is_last && has_tail_return {
                out.push_str(&self.emit_return_expr(s, local_map, is_fallible));
                continue;
            }

            let expr = self.translate_expr(s, local_map);
            out.push_str(&expr);
            out.push('\n');
        }

        out
    }

    fn emit_return_expr(
        &self,
        raw: &str,
        local_map: &HashMap<String, String>,
        is_fallible: bool,
    ) -> String {
        let s = raw.trim();
        if is_fallible {
            if let Some(inner) = s.strip_prefix("Ok(").and_then(|r| r.strip_suffix(')')) {
                return format!("return {}\n", self.translate_expr(inner, local_map));
            }
            if let Some(inner) = s.strip_prefix("Err(").and_then(|r| r.strip_suffix(')')) {
                return format!("fail with {}\n", self.translate_expr(inner, local_map));
            }
        }
        format!("return {}\n", self.translate_expr(s, local_map))
    }

    fn translate_while_let(
        &mut self,
        s: &str,
        local_map: &mut HashMap<String, String>,
        is_fallible: bool,
        base_line: usize,
    ) -> Option<String> {
        let after = s
            .strip_prefix("while")?
            .trim_start()
            .strip_prefix("let")?
            .trim_start();
        let lb = find_top_level(after, "{")?;
        let header = after[..lb].trim();
        let eq = find_plain_assignment(header)?;
        let pat_raw = header[..eq].trim();
        let expr_raw = header[eq + 1..].trim();
        let rb = find_matching_delim(after, lb, b'{', b'}')?;

        let scrutinee = self.translate_expr(expr_raw, local_map);
        let mut arm_map = local_map.clone();
        let pat = translate_rust_pattern(pat_raw, &mut arm_map);
        let body = self.translate_block(&after[lb + 1..rb], &mut arm_map, is_fallible, false, base_line);
        let fallback = if pat.starts_with("some(") || pat == "some" {
            "none"
        } else {
            "otherwise"
        };

        let mut out = String::from("while true {\n");
        out.push_str(&format!("    match {} {{\n", scrutinee));
        out.push_str(&indent_lines(&format_match_arm(&pat, None, &body), 4));
        if fallback == "otherwise" {
            out.push_str("        otherwise {\n            break\n        }\n");
        } else {
            out.push_str(&format!("        when {} {{\n            break\n        }}\n", fallback));
        }
        out.push_str("    }\n}\n");
        Some(out)
    }

    fn translate_if_let(
        &mut self,
        s: &str,
        local_map: &mut HashMap<String, String>,
        is_fallible: bool,
        has_tail_return: bool,
        base_line: usize,
    ) -> Option<String> {
        let after_if_let = s.strip_prefix("if")?.trim_start().strip_prefix("let")?.trim_start();
        let lb = find_top_level(after_if_let, "{")?;
        let header = after_if_let[..lb].trim();
        let eq = find_plain_assignment(header)?;
        let pat_raw = header[..eq].trim();
        let rhs_all = header[eq + 1..].trim();

        // Support Rust let-chain `if let Some(x) = expr && guard`
        let (expr_raw, guard_raw) = if let Some(amp) = find_top_level(rhs_all, "&&") {
            let after_amp = rhs_all[amp + 2..].trim();
            if starts_with_kw(after_amp, "let") {
                return None;
            }
            (rhs_all[..amp].trim(), Some(after_amp))
        } else {
            (rhs_all, None)
        };
        let rb = find_matching_delim(after_if_let, lb, b'{', b'}')?;

        let scrutinee = self.translate_expr(expr_raw, local_map);
        let mut arm_map = local_map.clone();
        let pat = translate_rust_pattern(pat_raw, &mut arm_map);
        let guard_opt = guard_raw.map(|g| self.translate_expr(g, &arm_map));
        let then_body = self.translate_block(
            &after_if_let[lb + 1..rb],
            &mut arm_map,
            is_fallible,
            has_tail_return,
            base_line,
        );

        let fallback_arm_pat = if guard_opt.is_none() && (pat.starts_with("some(") || pat == "some")
        {
            "none"
        } else {
            "otherwise"
        };

        let mut out = format!("match {} {{\n", scrutinee);
        out.push_str(&format_match_arm(&pat, guard_opt.as_deref(), &then_body));

        let after_rb = after_if_let[rb + 1..].trim_start();
        if let Some(after_else) = after_rb.strip_prefix("else") {
            let after_else = after_else.trim_start();
            if starts_with_kw(after_else, "if") {
                let nested = if starts_with_kw(after_else["if".len()..].trim_start(), "let") {
                    self.translate_if_let(
                        after_else,
                        local_map,
                        is_fallible,
                        has_tail_return,
                        base_line,
                    )
                } else {
                    self.translate_if_chain(
                        after_else,
                        local_map,
                        is_fallible,
                        has_tail_return,
                        base_line,
                    )
                };
                if let Some(else_body) = nested {
                    out.push_str(&format_match_arm(fallback_arm_pat, None, &else_body));
                }
            } else if let Some(elb) = after_else.find('{')
                && let Some(erb) = find_matching_delim(after_else, elb, b'{', b'}')
            {
                let else_body = self.translate_block(
                    &after_else[elb + 1..erb],
                    local_map,
                    is_fallible,
                    has_tail_return,
                    base_line,
                );
                out.push_str(&format_match_arm(fallback_arm_pat, None, &else_body));
            }
        } else if fallback_arm_pat == "otherwise" {
            out.push_str("    otherwise {}\n");
        } else {
            out.push_str(&format!("    when {} {{}}\n", fallback_arm_pat));
        }
        out.push_str("}\n");
        Some(out)
    }

    fn translate_if_chain(
        &mut self,
        s: &str,
        local_map: &mut HashMap<String, String>,
        is_fallible: bool,
        has_tail_return: bool,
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
                    let lb = after_else.find('{')?;
                    let rb = find_matching_delim(after_else, lb, b'{', b'}')?;
                    let inner = self.translate_block(
                        &after_else[lb + 1..rb],
                        local_map,
                        is_fallible,
                        has_tail_return,
                        base_line,
                    );
                    branches.push((None, inner));
                    return Some(format_if_branch_chain(&branches));
                }
            } else {
                return Some(format_if_branch_chain(&branches));
            }

            let lb = find_top_level(cursor, "{")?;
            let cond = self.translate_expr(&cursor[..lb], local_map);
            let rb = find_matching_delim(cursor, lb, b'{', b'}')?;
            let inner = self.translate_block(
                &cursor[lb + 1..rb],
                local_map,
                is_fallible,
                has_tail_return,
                base_line,
            );
            branches.push((Some(cond), inner));

            cursor = cursor[rb + 1..].trim_start();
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
        is_fallible: bool,
        base_line: usize,
    ) -> Option<String> {
        let rest = s.strip_prefix("for")?.trim_start();
        let lb = rest.find('{')?;
        let rb = find_matching_delim(rest, lb, b'{', b'}')?;
        let header = rest[..lb].trim();
        let body = &rest[lb + 1..rb];

        let (var_raw, iter_raw) = header.split_once(" in ")?;
        let raw_var = var_raw.trim();
        let cvar = if raw_var.starts_with('(') && raw_var.ends_with(')') {
            let parts: Vec<String> = split_top_level(&raw_var[1..raw_var.len() - 1], ',', false)
                .into_iter()
                .map(|p| {
                    let p = p.trim().strip_prefix("mut ").unwrap_or(p.trim()).trim();
                    let p = p.trim_start_matches('&').trim();
                    let cv = to_clarity_value_name(p);
                    if p != "_" {
                        local_map.insert(p.to_string(), cv.clone());
                    }
                    cv
                })
                .collect();
            parts.join(", ")
        } else {
            let clean_v = raw_var.trim_start_matches('&').strip_prefix("mut ").unwrap_or(raw_var.trim_start_matches('&')).trim();
            let cv = to_clarity_value_name(clean_v);
            if clean_v != "_" {
                local_map.insert(clean_v.to_string(), cv.clone());
            }
            cv
        };

        let iter_trim = iter_raw.trim();
        let loop_hdr = if let Some((start, end)) = iter_trim.split_once("..=") {
            format!(
                "for each {} in {}..={}",
                cvar,
                self.translate_expr(start, local_map),
                self.translate_expr(end, local_map)
            )
        } else if let Some((start, end)) = iter_trim.split_once("..") {
            format!(
                "for each {} in {}..{}",
                cvar,
                self.translate_expr(start, local_map),
                self.translate_expr(end, local_map)
            )
        } else {
            let clean_iter = iter_trim
                .strip_suffix(".iter()")
                .or_else(|| iter_trim.strip_suffix(".into_iter()"))
                .unwrap_or(iter_trim)
                .trim_start_matches('&');
            format!(
                "for each {} in {}",
                cvar,
                self.translate_expr(clean_iter, local_map)
            )
        };

        let inner = self.translate_block(body, local_map, is_fallible, false, base_line);
        let mut out = format!("{} {{\n", loop_hdr);
        out.push_str(&indent_lines(&inner, 4));
        out.push_str("}\n");
        Some(out)
    }

    fn translate_match(
        &mut self,
        s: &str,
        local_map: &mut HashMap<String, String>,
        is_fallible: bool,
        has_tail_return: bool,
        base_line: usize,
    ) -> Option<String> {
        let rest = s.strip_prefix("match")?.trim_start();
        let lb = rest.find('{')?;
        let rb = find_matching_delim(rest, lb, b'{', b'}')?;
        let scrutinee = self.translate_expr(&rest[..lb], local_map);
        let inner = &rest[lb + 1..rb];

        let mut out = format!("match {} {{\n", scrutinee);
        let arms = split_rust_match_arms(inner);
        for arm in arms {
            let arm = arm.trim();
            if arm.is_empty() {
                continue;
            }
            let Some(arrow) = find_top_level(arm, "=>") else {
                continue;
            };
            let pat_and_guard = arm[..arrow].trim();
            let body_raw = arm[arrow + 2..].trim().trim_end_matches(',').trim();

            let mut arm_map = local_map.clone();
            let (pat_str, guard_opt) = if let Some(if_pos) = find_top_level(pat_and_guard, " if ") {
                (
                    translate_rust_pattern(&pat_and_guard[..if_pos], &mut arm_map),
                    Some(self.translate_expr(&pat_and_guard[if_pos + 4..], &arm_map)),
                )
            } else {
                (translate_rust_pattern(pat_and_guard, &mut arm_map), None)
            };

            let body_inner = if body_raw.starts_with('{') && body_raw.ends_with('}') {
                &body_raw[1..body_raw.len() - 1]
            } else {
                body_raw
            };
            let translated_body = self.translate_block(
                body_inner,
                &mut arm_map,
                is_fallible,
                has_tail_return,
                base_line,
            );

            out.push_str(&format_match_arm(
                &pat_str,
                guard_opt.as_deref(),
                &translated_body,
            ));
        }
        out.push_str("}\n");
        Some(out)
    }

    fn translate_expr(&self, raw: &str, local_map: &HashMap<String, String>) -> String {
        self.translate_expr_impl(raw, local_map, true)
    }

    fn translate_sub_expr(&self, raw: &str, local_map: &HashMap<String, String>) -> String {
        self.translate_expr_impl(raw, local_map, false)
    }

    fn translate_expr_impl(
        &self,
        raw: &str,
        local_map: &HashMap<String, String>,
        allow_open_trailing: bool,
    ) -> String {
        let mut s = raw.trim().trim_end_matches(';').trim();
        if s.is_empty() {
            return String::new();
        }

        // Strip leading `&` / `&mut ` borrow on simple expressions
        if let Some(stripped) = s.strip_prefix("&mut ").or_else(|| s.strip_prefix('&')) {
            s = stripped.trim();
        }

        // Strip `.to_string()`, `.to_owned()`, `.clone()`, `.into()`
        for suffix in [".to_string()", ".to_owned()", ".clone()", ".into()"] {
            if let Some(stripped) = s.strip_suffix(suffix) {
                return self.translate_expr_impl(stripped, local_map, allow_open_trailing);
            }
        }

        // Common Rust collection / string constructors
        match s {
            "Vec::new()" => return "[]".to_string(),
            "HashMap::new()" | "BTreeMap::new()" | "HashSet::new()" | "BTreeSet::new()" => {
                return "{}".to_string();
            }
            "String::new()" => return "\"\"".to_string(),
            _ => {}
        }
        if let Some(inner) = s
            .strip_prefix("String::from(")
            .and_then(|r| r.strip_suffix(')'))
        {
            return self.translate_expr(inner, local_map);
        }

        // Compact `if cond { a } else { b }` expression -> single-line when short
        if let Some(after_if) = s.strip_prefix("if ")
            && !after_if.trim_start().starts_with("let ")
            && let Some(lb) = find_top_level(after_if, "{")
            && let Some(rb) = find_matching_delim(after_if, lb, b'{', b'}')
        {
            let rest = after_if[rb + 1..].trim_start();
            if let Some(after_else) = rest.strip_prefix("else") {
                let after_else = after_else.trim_start();
                if after_else.starts_with('{')
                    && let Some(erb) = find_matching_delim(after_else, 0, b'{', b'}')
                    && after_else[erb + 1..].trim().is_empty()
                {
                    let cond = self.translate_expr(&after_if[..lb], local_map);
                    let then_e = self.translate_expr(&after_if[lb + 1..rb], local_map);
                    let else_e = self.translate_expr(&after_else[1..erb], local_map);
                    return format_compact_if_expr(&cond, &then_e, &else_e);
                }
            }
        }

        // Rust closure `[move] |a, b| expr` -> `(a, b) => expr`
        if let Some(translated) = self.try_translate_rust_closure(s, local_map) {
            return translated;
        }

        // `expr.await` -> `await expr`
        if let Some(stripped) = s.strip_suffix(".await") {
            return format!("await {}", self.translate_expr(stripped, local_map));
        }

        // `x.is_empty()` -> `x is empty` (only when `x` is a simple receiver)
        if let Some(stripped) = s.strip_suffix(".is_empty()")
            && is_simple_receiver(stripped)
        {
            return format!("{} is empty", self.translate_expr(stripped, local_map));
        }

        // `x.len()` -> `x.length` (only when `x` is a simple receiver)
        if let Some(stripped) = s.strip_suffix(".len()")
            && is_simple_receiver(stripped)
        {
            return format!("{}.length", self.translate_expr(stripped, local_map));
        }

        // `x.ok_or(err)?` -> `x or fail with err`
        if let Some(no_q) = s.strip_suffix('?')
            && let Some((lhs, rhs)) = no_q.split_once(".ok_or(")
            && let Some(inner) = rhs.strip_suffix(')')
        {
            return format!(
                "{} or fail with {}",
                self.translate_expr(lhs, local_map),
                self.translate_expr(inner.trim(), local_map)
            );
        }

        // `x.ok_or_else(|| err)?` -> `x or fail with err`
        if let Some(no_q) = s.strip_suffix('?')
            && let Some((lhs, rhs)) = no_q.split_once(".ok_or_else(")
            && let Some(inner) = rhs.strip_suffix(')')
        {
            let err_body = inner
                .trim()
                .strip_prefix("||")
                .map(str::trim)
                .unwrap_or(inner.trim());
            let err_body = if err_body.starts_with('{') && err_body.ends_with('}') {
                err_body[1..err_body.len() - 1].trim()
            } else {
                err_body
            };
            return format!(
                "{} or fail with {}",
                self.translate_expr(lhs, local_map),
                self.translate_expr(err_body, local_map)
            );
        }

        // `x.unwrap_or_default()` -> `x or default`
        if let Some(lhs) = s.strip_suffix(".unwrap_or_default()") {
            return format!("{} or default", self.translate_expr(lhs, local_map));
        }

        // `x.unwrap()` -> `x or fail`
        if let Some(lhs) = s.strip_suffix(".unwrap()") {
            return format!("{} or fail", self.translate_expr(lhs, local_map));
        }

        // `x.get(k)` -> `value for (k) in (x)`
        if let Some((lhs, rhs)) = s.split_once(".get(")
            && let Some(arg) = rhs.strip_suffix(')')
            && is_simple_receiver(lhs)
        {
            return format!(
                "value for ({}) in ({})",
                self.translate_expr(arg.trim(), local_map),
                self.translate_expr(lhs.trim(), local_map)
            );
        }

        // `x.contains(y)` -> `x contains y`
        if let Some((lhs, rhs)) = s.split_once(".contains(")
            && let Some(arg) = rhs.strip_suffix(')')
            && is_simple_receiver(lhs)
        {
            return format!(
                "{} contains {}",
                self.translate_expr(lhs.trim(), local_map),
                self.translate_expr(arg.trim(), local_map)
            );
        }

        // `x.unwrap_or(d)` -> `x or default d`
        if let Some((lhs, rhs)) = s.split_once(".unwrap_or(")
            && let Some(arg) = rhs.strip_suffix(')')
        {
            return format!(
                "{} or default {}",
                self.translate_expr(lhs, local_map),
                self.translate_expr(arg, local_map)
            );
        }

        // `x.unwrap_or_else(|| d)` -> `x or default d`
        if let Some((lhs, rhs)) = s.split_once(".unwrap_or_else(")
            && let Some(inner) = rhs.strip_suffix(')')
        {
            let body = inner
                .trim()
                .strip_prefix("||")
                .map(str::trim)
                .unwrap_or(inner.trim());
            let body = if body.starts_with('{') && body.ends_with('}') {
                body[1..body.len() - 1].trim()
            } else {
                body
            };
            return format!(
                "{} or default {}",
                self.translate_expr(lhs, local_map),
                self.translate_expr(body, local_map)
            );
        }

        // `x.expect("msg")` -> `x or fail with "msg"`
        if let Some((lhs, rhs)) = s.split_once(".expect(")
            && let Some(arg) = rhs.strip_suffix(')')
        {
            return format!(
                "{} or fail with {}",
                self.translate_expr(lhs, local_map),
                self.translate_expr(arg, local_map)
            );
        }

        // Any Rust macro invocation expression: `vec![...]`, `format!(...)`, `matches!(...)`, `env!(...)`, custom macros
        if let Some(translated) = self.try_translate_macro_invocation(s, local_map) {
            return translated;
        }

        // Enum struct-variant literal `EnumName::Variant { field: val }` -> `Enum Name.variant(field: val)`
        if let Some(lb) = s.find('{')
            && s.ends_with('}')
        {
            let type_part = s[..lb].trim();
            if let Some((enum_part, variant_part)) = type_part.split_once("::")
                && enum_part
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || c == '_')
                && variant_part
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || c == '_')
                && enum_part
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_ascii_uppercase())
            {
                let clarity_enum = local_map
                    .get(enum_part)
                    .cloned()
                    .unwrap_or_else(|| to_clarity_type_name(enum_part));
                let clarity_variant = to_clarity_variant_name(variant_part);
                let inner = &s[lb + 1..s.len() - 1];
                let mut fields = Vec::new();
                for pair in split_top_level(inner, ',', false) {
                    let pair = pair.trim();
                    if pair.is_empty() {
                        continue;
                    }
                    if let Some((k, v)) = pair.split_once(':') {
                        fields.push(format!(
                            "{}: {}",
                            to_clarity_value_name(k.trim()),
                            self.translate_expr(v.trim(), local_map)
                        ));
                    } else {
                        fields.push(self.translate_expr(pair, local_map));
                    }
                }
                return format!("{}.{}({})", clarity_enum, clarity_variant, fields.join(", "));
            }
            if !type_part.is_empty()
                && !type_part.contains(' ')
                && !type_part.contains("::")
                && type_part
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_ascii_uppercase())
            {
                let clarity_ty = local_map
                    .get(type_part)
                    .cloned()
                    .unwrap_or_else(|| to_clarity_type_name(type_part));
                let inner = &s[lb + 1..s.len() - 1];
                let mut fields: Vec<(Option<String>, String)> = Vec::new();
                let mut base_update: Option<String> = None;
                for pair in split_top_level(inner, ',', false) {
                    let pair = pair.trim();
                    if pair.is_empty() {
                        continue;
                    }
                    if let Some(rest_base) = pair.strip_prefix("..") {
                        base_update = Some(self.translate_expr(rest_base.trim(), local_map));
                        continue;
                    }
                    if let Some((k, v)) = pair.split_once(':') {
                        fields.push((
                            Some(to_clarity_value_name(k.trim())),
                            self.translate_expr(v.trim(), local_map),
                        ));
                    } else {
                        fields.push((None, self.translate_expr(pair, local_map)));
                    }
                }
                if let Some(base) = base_update {
                    return format_record_literal(&format!("{} with", base), &fields);
                }
                return format_record_literal(&clarity_ty, &fields);
            }
        }

        // `EnumName::Variant(...)` or `EnumName::Variant`
        if let Some((enum_part, rest)) = s.split_once("::")
            && enum_part
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_')
            && enum_part
                .chars()
                .next()
                .is_some_and(|c| c.is_ascii_uppercase())
        {
            let clarity_enum = local_map
                .get(enum_part)
                .cloned()
                .unwrap_or_else(|| to_clarity_type_name(enum_part));
            if let Some(lp) = rest.find('(')
                && rest.ends_with(')')
            {
                let vname = to_clarity_variant_name(&rest[..lp]);
                let args: Vec<String> = split_top_level(&rest[lp + 1..rest.len() - 1], ',', false)
                    .into_iter()
                    .map(|a| self.translate_expr(a, local_map))
                    .collect();
                return format!("{}.{}({})", clarity_enum, vname, args.join(", "));
            }
            if !rest.contains(' ') && !rest.contains('{') {
                return format!("{}.{}", clarity_enum, to_clarity_variant_name(rest));
            }
        }

        // Standalone Rust closure `|x| expr` / `move |x| { ... }`
        if (s.starts_with('|') || s.starts_with("move |"))
            && let Some(translated) = self.try_translate_rust_closure(s, local_map)
        {
            return translated;
        }

        // Calls containing inline Rust closures (`xs.iter().filter(|x| *x > 1).collect()`,
        // `stream.pipe(tap(|token| { ... }), map(|r| r.data))`, `xs.fold(0, |a, b| a + b)`)
        let call_candidate = s.strip_suffix(".collect()").unwrap_or(s).trim();
        if call_candidate.contains('|')
            && call_candidate.ends_with(')')
            && let Some(lp) = find_call_open_paren(call_candidate)
        {
            let callee_raw = call_candidate[..lp].trim();
            let args_inner = &call_candidate[lp + 1..call_candidate.len() - 1];
            if !callee_raw.is_empty() && !callee_raw.ends_with('|') && !callee_raw.ends_with("=>") {
                let callee = self.translate_sub_expr(callee_raw, local_map);
                let args: Vec<String> = split_rust_call_args(args_inner)
                    .into_iter()
                    .map(str::trim)
                    .filter(|a| !a.is_empty())
                    .map(|a| self.translate_expr(a, local_map))
                    .collect();
                if args.iter().any(|a| a.contains("with (")) {
                    return format_call_with_args(&callee, &args, allow_open_trailing);
                }
            }
        }

        // Rewrite inline nested macros (`matches!(...)`, `format!(...)`, `vec![...]`)
        // and Rust closures before falling back to common expression rewriting.
        let pre = self.rewrite_inline_macros_and_closures(s, local_map);
        let cleaned_rust = strip_rust_chain_noise(&pre);
        let rewritten = rewrite_rust_common_expr(&cleaned_rust, local_map, false);
        simplify_clarity_idioms(&rewrite_rust_inline_idioms(&rewritten))
    }

    fn try_translate_rust_closure(
        &self,
        s: &str,
        local_map: &HashMap<String, String>,
    ) -> Option<String> {
        let rest = s.strip_prefix("move ").unwrap_or(s).trim_start();
        let after_first = rest.strip_prefix('|')?;
        let close_bar = after_first.find('|')?;
        let params_raw = after_first[..close_bar].trim();
        // Guard against `a | b` or multiline garbage inside params
        if params_raw.contains('\n') || params_raw.contains(';') || params_raw.contains('{') {
            return None;
        }
        let body_raw = after_first[close_bar + 1..].trim();
        if body_raw.is_empty() {
            return None;
        }
        let mut closure_map = local_map.clone();
        let mut params = Vec::new();
        for p in split_top_level(params_raw, ',', true) {
            let p = p.trim();
            if p.is_empty() {
                continue;
            }
            let (raw_name, ty_opt) = if let Some((n, t)) = p.split_once(':') {
                (n.trim(), Some(map_rust_type(t.trim(), local_map)))
            } else {
                (p, None)
            };
            let raw_name = raw_name.strip_prefix("mut ").unwrap_or(raw_name).trim();
            let cname = to_clarity_value_name(raw_name);
            if raw_name != "_" {
                closure_map.insert(raw_name.to_string(), cname.clone());
            }
            if let Some(ty) = ty_opt {
                params.push(format!("{}: {}", cname, ty));
            } else {
                params.push(cname);
            }
        }
        let header = format!("with ({})", params.join(", "));
        if body_raw.starts_with('{') && body_raw.ends_with('}') {
            let inner_body = body_raw[1..body_raw.len() - 1].trim();
            if inner_body.is_empty() {
                return Some(format!("{} {{}}", header));
            }
            if inner_body.contains('\n') || inner_body.contains(';') {
                let stmts = split_block_statements(inner_body);
                let mut rendered = Vec::new();
                for st in stmts {
                    let st = st.trim().trim_end_matches(';').trim();
                    if st.is_empty() {
                        continue;
                    }
                    if let Some(ret) = st.strip_prefix("return ") {
                        rendered.push(format!(
                            "return {}",
                            self.translate_expr(ret.trim(), &closure_map)
                        ));
                    } else if let Some(after_let) = st.strip_prefix("let ") {
                        let (is_mut, rest_let) = if let Some(m) = after_let.strip_prefix("mut ") {
                            (true, m.trim())
                        } else {
                            (false, after_let.trim())
                        };
                        if let Some(eq) = find_plain_assignment(rest_let) {
                            let raw_var = rest_let[..eq].trim();
                            let cvar = to_clarity_value_name(raw_var);
                            closure_map.insert(raw_var.to_string(), cvar.clone());
                            let rhs = self.translate_expr(rest_let[eq + 1..].trim(), &closure_map);
                            if is_mut {
                                rendered.push(format!("variable {} = {}", cvar, rhs));
                            } else {
                                rendered.push(format!("let {} = {}", cvar, rhs));
                            }
                        } else {
                            rendered.push(self.translate_expr(st, &closure_map));
                        }
                    } else if let Some(eq) = find_plain_assignment(st) {
                        let lhs = self.translate_expr(st[..eq].trim(), &closure_map);
                        let rhs = self.translate_expr(st[eq + 1..].trim(), &closure_map);
                        rendered.push(format_assignment_stmt(&lhs, &rhs));
                    } else {
                        rendered.push(self.translate_expr(st, &closure_map));
                    }
                }
                return Some(format!("{} {{\n{}\n}}", header, rendered.join("\n")));
            }
            let translated_body = self.translate_expr(inner_body, &closure_map);
            return Some(format!("{} returns {}", header, translated_body));
        }
        let translated_body = self.translate_expr(body_raw, &closure_map);
        Some(format!("{} returns {}", header, translated_body))
    }

    fn rewrite_inline_macros_and_closures(
        &self,
        s: &str,
        local_map: &HashMap<String, String>,
    ) -> String {
        let mut out = s.to_string();
        for macro_kw in ["matches!", "format!", "vec!"] {
            let mut search_from = 0usize;
            while let Some(rel) = out[search_from..].find(macro_kw) {
                let pos = search_from + rel;
                // Avoid matching inside string literals (simple even-quote parity check)
                if is_inside_quotes(&out[..pos]) {
                    search_from = pos + macro_kw.len();
                    continue;
                }
                let prev_ident = pos > 0
                    && (out.as_bytes()[pos - 1].is_ascii_alphanumeric()
                        || out.as_bytes()[pos - 1] == b'_');
                if prev_ident {
                    search_from = pos + macro_kw.len();
                    continue;
                }
                let after_bang = pos + macro_kw.len();
                let ws_len = out[after_bang..]
                    .bytes()
                    .take_while(|b| b.is_ascii_whitespace())
                    .count();
                let open_pos = after_bang + ws_len;
                let Some(&open_ch) = out.as_bytes().get(open_pos) else {
                    break;
                };
                let close_ch = match open_ch {
                    b'(' => b')',
                    b'[' => b']',
                    b'{' => b'}',
                    _ => {
                        search_from = after_bang;
                        continue;
                    }
                };
                if let Some(close_pos) = find_matching_delim(&out, open_pos, open_ch, close_ch) {
                    let slice = out[pos..=close_pos].to_string();
                    if let Some(rep) = self.try_translate_macro_invocation(&slice, local_map) {
                        out.replace_range(pos..=close_pos, &rep);
                        search_from = pos + rep.len();
                        continue;
                    }
                }
                search_from = after_bang;
            }
        }
        // Rewrite inline Rust closures inside higher-order calls like `.map(|x| x * 2)` or `.filter(|x| x > 0)`
        for method in [
            ".map(",
            ".filter(",
            ".filter_map(",
            ".flat_map(",
            ".find(",
            ".any(",
            ".all(",
            ".for_each(",
            ".map_err(",
            ".and_then(",
            ".or_else(",
        ] {
            let mut search_from = 0usize;
            while let Some(rel) = out[search_from..].find(method) {
                let pos = search_from + rel;
                if is_inside_quotes(&out[..pos]) {
                    search_from = pos + method.len();
                    continue;
                }
                let lp = pos + method.len() - 1;
                if let Some(rp) = find_matching_delim(&out, lp, b'(', b')') {
                    let arg = out[lp + 1..rp].trim();
                    if (arg.starts_with('|') || arg.starts_with("move |"))
                        && let Some(translated_closure) =
                            self.try_translate_rust_closure(arg, local_map)
                    {
                        out.replace_range(lp + 1..rp, &translated_closure);
                        search_from = lp + 1 + translated_closure.len() + 1;
                        continue;
                    }
                }
                search_from = pos + method.len();
            }
        }
        out
    }

    fn emit_macro_rules(&mut self, rest: &str, line: usize) -> Option<usize> {
        let after_kw = rest["macro_rules".len()..].trim_start().strip_prefix('!')?.trim_start();
        let open_pos = after_kw.find(['{', '(', '['])?;
        let raw_name = after_kw[..open_pos].trim();
        let (open_ch, close_ch) = match after_kw.as_bytes()[open_pos] {
            b'{' => (b'{', b'}'),
            b'(' => (b'(', b')'),
            b'[' => (b'[', b']'),
            _ => return None,
        };
        let close_pos = find_matching_delim(after_kw, open_pos, open_ch, close_ch)?;
        let clarity_name = to_clarity_action_name(raw_name);
        self.ident_map
            .insert(raw_name.to_string(), clarity_name.clone());

        let body = &after_kw[open_pos + 1..close_pos];
        if !self.out.is_empty() && !self.out.ends_with("\n\n") {
            self.out.push('\n');
        }
        self.out.push_str(&format!("// macro {} {{\n", clarity_name));

        for arm in split_top_level(body, ';', false) {
            let arm = arm.trim();
            if arm.is_empty() {
                continue;
            }
            if let Some(arrow) = find_top_level(arm, "=>") {
                let pat = arm[..arrow].trim();
                let exp = arm[arrow + 2..].trim();
                let inner_exp = strip_outer_delims(exp);
                let mut local_map = self.ident_map.clone();
                let translated = self.translate_block(inner_exp, &mut local_map, false, false, line);
                self.out.push_str(&format!("//     when {} {{\n", pat));
                for l in translated.lines() {
                    if !l.trim().is_empty() {
                        self.out.push_str(&format!("//         {}\n", l));
                    }
                }
                self.out.push_str("//     }\n");
            }
        }
        self.out.push_str("// }\n\n");

        let mut consumed = (rest.len() - after_kw.len()) + close_pos + 1;
        if rest[consumed..].trim_start().starts_with(';') {
            let semi_rel = rest[consumed..].find(';').unwrap_or(0);
            consumed += semi_rel + 1;
        }
        Some(consumed)
    }

    fn try_emit_top_level_macro_call(&mut self, rest: &str) -> Option<usize> {
        let (path_end, open_pos, open_ch, close_ch) = scan_macro_call_header(rest)?;
        let close_pos = find_matching_delim(rest, open_pos, open_ch, close_ch)?;
        let raw_name = rest[..path_end].trim();
        let inner = rest[open_pos + 1..close_pos].trim();
        let clarity_name = to_clarity_action_name(raw_name.rsplit("::").next().unwrap_or(raw_name));

        let mut consumed = close_pos + 1;
        if rest[consumed..].trim_start().starts_with(';') {
            let semi_rel = rest[consumed..].find(';').unwrap_or(0);
            consumed += semi_rel + 1;
        }

        if !self.out.is_empty() && !self.out.ends_with("\n\n") {
            self.out.push('\n');
        }
        if inner.contains('\n') {
            self.out.push_str(&format!("// expand {} {{\n", clarity_name));
            for l in inner.lines() {
                let lt = l.trim();
                if !lt.is_empty() {
                    self.out.push_str(&format!(
                        "//     {}\n",
                        self.translate_expr(lt, &self.ident_map)
                    ));
                }
            }
            self.out.push_str("// }\n\n");
        } else {
            let args: Vec<String> = split_top_level(inner, ',', false)
                .into_iter()
                .map(str::trim)
                .filter(|a| !a.is_empty())
                .map(|a| self.translate_expr(a, &self.ident_map))
                .collect();
            self.out.push_str(&format!(
                "// expand {} ({})\n\n",
                clarity_name,
                args.join(", ")
            ));
        }
        Some(consumed)
    }

    fn try_translate_macro_invocation(
        &self,
        s: &str,
        local_map: &HashMap<String, String>,
    ) -> Option<String> {
        let (path_end, open_pos, open_ch, close_ch) = scan_macro_call_header(s)?;
        let close_pos = find_matching_delim(s, open_pos, open_ch, close_ch)?;
        if close_pos + 1 != s.len() {
            return None;
        }
        let macro_path = s[..path_end].trim();
        let macro_name = macro_path.rsplit("::").next().unwrap_or(macro_path);
        let inner = s[open_pos + 1..close_pos].trim();

        match macro_name {
            "println" | "print" | "eprintln" | "eprint" => {
                let arg = translate_rust_format_args(inner, local_map, self);
                Some(format!("print({})", arg))
            }
            "format" => Some(translate_rust_format_args(inner, local_map, self)),
            "write" | "writeln" => {
                let args = split_top_level(inner, ',', false);
                if args.len() >= 2 {
                    let target = self.translate_expr(args[0].trim(), local_map);
                    let rest_joined = args[1..].join(", ");
                    let text = translate_rust_format_args(&rest_joined, local_map, self);
                    Some(format!("append {} to {}", text, target))
                } else {
                    Some(format!("print({})", self.translate_expr(inner, local_map)))
                }
            }
            "vec" => {
                if let Some((val, count)) = split_top_level_semi(inner) {
                    Some(format!(
                        "repeat ({}) times ({})",
                        self.translate_expr(val, local_map),
                        self.translate_expr(count, local_map)
                    ))
                } else {
                    let elems: Vec<String> = split_top_level(inner, ',', false)
                        .into_iter()
                        .map(str::trim)
                        .filter(|e| !e.is_empty())
                        .map(|e| self.translate_expr(e, local_map))
                        .collect();
                    Some(format!("[{}]", elems.join(", ")))
                }
            }
            "assert" | "debug_assert" => {
                let args = split_top_level(inner, ',', false);
                let cond = self.translate_expr(args.first().copied().unwrap_or(""), local_map);
                if args.len() > 1 {
                    let msg = translate_rust_format_args(&args[1..].join(", "), local_map, self);
                    Some(format!("assert ({}) with ({})", cond, msg))
                } else {
                    Some(format!("assert ({})", cond))
                }
            }
            "assert_eq" | "debug_assert_eq" => {
                let args = split_top_level(inner, ',', false);
                if args.len() >= 2 {
                    let lhs = self.translate_expr(args[0].trim(), local_map);
                    let rhs = self.translate_expr(args[1].trim(), local_map);
                    if args.len() > 2 {
                        let msg =
                            translate_rust_format_args(&args[2..].join(", "), local_map, self);
                        Some(format!("assert ({} is {}) with ({})", lhs, rhs, msg))
                    } else {
                        Some(format!("assert ({} is {})", lhs, rhs))
                    }
                } else {
                    Some(format!("assert ({})", self.translate_expr(inner, local_map)))
                }
            }
            "assert_ne" | "debug_assert_ne" => {
                let args = split_top_level(inner, ',', false);
                if args.len() >= 2 {
                    let lhs = self.translate_expr(args[0].trim(), local_map);
                    let rhs = self.translate_expr(args[1].trim(), local_map);
                    Some(format!("assert ({} is not {})", lhs, rhs))
                } else {
                    Some(format!("assert ({})", self.translate_expr(inner, local_map)))
                }
            }
            "matches" => {
                let args = split_top_level(inner, ',', false);
                if args.len() >= 2 {
                    let scrutinee = self.translate_expr(args[0].trim(), local_map);
                    let raw_pat = args[1].trim();
                    let mut pat_map = local_map.clone();
                    let pat = translate_rust_pattern(raw_pat, &mut pat_map);
                    // Simple unit / wildcard variant check: `matches!(state, CircuitState::Open { .. })`
                    // or `matches!(opt, Some(_))` -> `state is open` / `opt is some`
                    let is_simple_pat = !raw_pat.contains('|')
                        && !pat.contains('(')
                        && !pat.contains('{')
                        && !pat.contains(" if ")
                        && !pat.contains(" where ");
                    if is_simple_pat {
                        Some(format!("{} is {}", scrutinee, pat))
                    } else {
                        Some(format!(
                            "match {} {{ when {} {{ true }} otherwise {{ false }} }}",
                            scrutinee, pat
                        ))
                    }
                } else {
                    None
                }
            }
            "panic" => {
                let msg = if inner.is_empty() {
                    "\"panic\"".to_string()
                } else {
                    translate_rust_format_args(inner, local_map, self)
                };
                Some(format!("fail with {}", msg))
            }
            "todo" => {
                let msg = if inner.is_empty() {
                    "\"not yet implemented\"".to_string()
                } else {
                    translate_rust_format_args(inner, local_map, self)
                };
                Some(format!("fail with {}", msg))
            }
            "unimplemented" => {
                let msg = if inner.is_empty() {
                    "\"unimplemented\"".to_string()
                } else {
                    translate_rust_format_args(inner, local_map, self)
                };
                Some(format!("fail with {}", msg))
            }
            "unreachable" => {
                let msg = if inner.is_empty() {
                    "\"unreachable\"".to_string()
                } else {
                    translate_rust_format_args(inner, local_map, self)
                };
                Some(format!("fail with {}", msg))
            }
            "dbg" => Some(format!("print({})", self.translate_expr(inner, local_map))),
            "env" | "option_env" => Some(format!(
                "environment variable ({})",
                self.translate_expr(inner, local_map)
            )),
            "include_str" => Some(format!(
                "include text ({})",
                self.translate_expr(inner, local_map)
            )),
            "concat" => {
                let parts: Vec<String> = split_top_level(inner, ',', false)
                    .into_iter()
                    .map(str::trim)
                    .filter(|p| !p.is_empty())
                    .map(|p| self.translate_expr(p, local_map))
                    .collect();
                Some(parts.join(" + "))
            }
            "cfg" => Some(format!("config ({})", self.translate_expr(inner, local_map))),
            _ => {
                let cname = to_clarity_action_name(macro_name);
                if inner.is_empty() {
                    Some(format!("expand {}()", cname))
                } else {
                    let args: Vec<String> = split_top_level(inner, ',', false)
                        .into_iter()
                        .map(str::trim)
                        .filter(|a| !a.is_empty())
                        .map(|a| self.translate_expr(a, local_map))
                        .collect();
                    Some(format!("expand {} ({})", cname, args.join(", ")))
                }
            }
        }
    }
}

/// Scans `<ident_or_path>! <(|[|{>` at the start of `s`, returns
/// `(path_end, open_delim_pos, open_ch, close_ch)`.
fn scan_macro_call_header(s: &str) -> Option<(usize, usize, u8, u8)> {
    let bytes = s.as_bytes();
    let mut i = 0;
    if i >= bytes.len() || !(bytes[i].is_ascii_alphabetic() || bytes[i] == b'_') {
        return None;
    }
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_alphanumeric() || b == b'_' {
            i += 1;
        } else if b == b':' && i + 1 < bytes.len() && bytes[i + 1] == b':' {
            i += 2;
        } else {
            break;
        }
    }
    let path_end = i;
    while i < bytes.len() && bytes[i].is_ascii_whitespace() {
        i += 1;
    }
    if i >= bytes.len() || bytes[i] != b'!' {
        return None;
    }
    i += 1;
    while i < bytes.len() && bytes[i].is_ascii_whitespace() {
        i += 1;
    }
    if i >= bytes.len() {
        return None;
    }
    let (open_ch, close_ch) = match bytes[i] {
        b'(' => (b'(', b')'),
        b'[' => (b'[', b']'),
        b'{' => (b'{', b'}'),
        _ => return None,
    };
    Some((path_end, i, open_ch, close_ch))
}

fn strip_outer_delims(s: &str) -> &str {
    let t = s.trim();
    if t.len() >= 2
        && ((t.starts_with('{') && t.ends_with('}'))
            || (t.starts_with('(') && t.ends_with(')'))
            || (t.starts_with('[') && t.ends_with(']')))
    {
        t[1..t.len() - 1].trim()
    } else {
        t
    }
}

fn split_top_level_semi(s: &str) -> Option<(&str, &str)> {
    let parts = split_top_level(s, ';', false);
    if parts.len() == 2 {
        Some((parts[0].trim(), parts[1].trim()))
    } else {
        None
    }
}

fn is_simple_receiver(s: &str) -> bool {
    let t = s.trim();
    !t.is_empty()
        && !t.contains(' ')
        && !t.contains('<')
        && !t.contains('>')
        && !t.contains('=')
        && !t.contains('+')
        && !t.contains('-')
        && !t.contains('*')
        && !t.contains('/')
}

/// Splits Rust call arguments on top-level commas without splitting commas inside
/// closure parameter lists (`|acc, x| acc + x` or `move |a, b| ...`).
fn split_rust_call_args(s: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let bytes = s.as_bytes();
    let mut depth_paren = 0usize;
    let mut depth_brace = 0usize;
    let mut depth_bracket = 0usize;
    let mut in_closure_params = false;
    let mut in_str = false;
    let mut start = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if b == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' => in_str = true,
            b'(' => depth_paren += 1,
            b')' => depth_paren = depth_paren.saturating_sub(1),
            b'{' => depth_brace += 1,
            b'}' => depth_brace = depth_brace.saturating_sub(1),
            b'[' => depth_bracket += 1,
            b']' => depth_bracket = depth_bracket.saturating_sub(1),
            b'|' if depth_paren == 0 && depth_brace == 0 && depth_bracket == 0 => {
                if in_closure_params {
                    in_closure_params = false;
                } else {
                    let prefix = s[start..i].trim();
                    if prefix.is_empty() || prefix == "move" {
                        in_closure_params = true;
                    }
                }
            }
            b',' if depth_paren == 0
                && depth_brace == 0
                && depth_bracket == 0
                && !in_closure_params =>
            {
                parts.push(&s[start..i]);
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    if start < s.len() {
        parts.push(&s[start..]);
    }
    parts
}

fn strip_rust_chain_noise(s: &str) -> String {
    s.replace("Vec::new()", "[]")
        .replace("HashMap::new()", "{}")
        .replace("BTreeMap::new()", "{}")
        .replace("HashSet::new()", "{}")
        .replace("BTreeSet::new()", "{}")
        .replace("String::new()", "\"\"")
        .replace(".to_string()", "")
        .replace(".to_owned()", "")
        .replace(".clone()", "")
        .replace(".as_str()", "")
        .replace(".as_deref()", "")
        .replace(".copied()", "")
        .replace(".cloned()", "")
        .replace(".iter().", ".")
        .replace(".into_iter().", ".")
        .replace(".collect()", "")
}

fn rewrite_rust_inline_idioms(s: &str) -> String {
    let out = s
        .replace("Vec.newVal()", "[]")
        .replace("HashMap.newVal()", "{}")
        .replace("BTreeMap.newVal()", "{}")
        .replace("HashSet.newVal()", "{}")
        .replace("BTreeSet.newVal()", "{}")
        .replace("String.newVal()", "\"\"")
        .replace(".isNone()", " is none")
        .replace(".is_none()", " is none")
        .replace(".isSome()", " is some")
        .replace(".is_some()", " is some")
        .replace(".isOk()", " is ok")
        .replace(".is_ok()", " is ok")
        .replace(".isErr()", " is error")
        .replace(".is_err()", " is error")
        .replace(".isEmpty()", " is empty")
        .replace(".is_empty()", " is empty")
        .replace(".unwrapOrDefault()", " or default")
        .replace(".unwrap_or_default()", " or default")
        .replace(".unwrap()", " or fail")
        .replace(".len()", ".length");

    out
}

fn translate_rust_pattern(raw: &str, arm_map: &mut HashMap<String, String>) -> String {
    translate_rust_pattern_inner(raw, arm_map, true)
}

fn translate_rust_pattern_inner(
    raw: &str,
    arm_map: &mut HashMap<String, String>,
    is_top_level: bool,
) -> String {
    let parts: Vec<&str> = split_top_level(raw, '|', false)
        .into_iter()
        .map(str::trim)
        .filter(|p| !p.is_empty())
        .collect();
    if parts.len() > 1 {
        let mapped: Vec<String> = parts
            .into_iter()
            .map(|p| translate_single_rust_pattern(p, arm_map, false))
            .collect();
        return mapped.join(" or ");
    }
    translate_single_rust_pattern(raw.trim(), arm_map, is_top_level)
}

fn translate_single_rust_pattern(
    p: &str,
    arm_map: &mut HashMap<String, String>,
    is_top_level: bool,
) -> String {
    let p = p.trim();
    if p == "_" {
        return if is_top_level {
            "otherwise".to_string()
        } else {
            "_".to_string()
        };
    }
    if p == "()" {
        return "()".to_string();
    }
    if p == "None" {
        return "none".to_string();
    }

    // Binding pattern `name @ subpat` -> `name as subpat`
    if let Some(at) = find_top_level(p, "@") {
        let bind_raw = p[..at].trim().strip_prefix("ref ").unwrap_or(p[..at].trim());
        let bind_raw = bind_raw.strip_prefix("mut ").unwrap_or(bind_raw).trim();
        let cbind = to_clarity_value_name(bind_raw);
        arm_map.insert(bind_raw.to_string(), cbind.clone());
        let sub = translate_rust_pattern_inner(p[at + 1..].trim(), arm_map, false);
        return format!("{} as {}", cbind, sub);
    }

    // Strip leading `ref mut `, `ref `, `mut `, `&mut `, `&`
    let p = p
        .strip_prefix("ref mut ")
        .or_else(|| p.strip_prefix("ref "))
        .or_else(|| p.strip_prefix("mut "))
        .or_else(|| p.strip_prefix("&mut "))
        .or_else(|| p.strip_prefix('&'))
        .unwrap_or(p)
        .trim();

    // Tuple pattern `(a, b)`
    if p.starts_with('(') && p.ends_with(')') {
        let elems: Vec<String> = split_top_level(&p[1..p.len() - 1], ',', false)
            .into_iter()
            .map(str::trim)
            .filter(|e| !e.is_empty())
            .map(|e| translate_rust_pattern_inner(e, arm_map, false))
            .collect();
        return format!("({})", elems.join(", "));
    }

    // Slice pattern `[a, b, ..]`
    if p.starts_with('[') && p.ends_with(']') {
        let elems: Vec<String> = split_top_level(&p[1..p.len() - 1], ',', false)
            .into_iter()
            .map(str::trim)
            .filter(|e| !e.is_empty())
            .map(|e| {
                if e == ".." {
                    "...".to_string()
                } else {
                    translate_rust_pattern_inner(e, arm_map, false)
                }
            })
            .collect();
        return format!("[{}]", elems.join(", "));
    }

    // Range pattern `1..=5` / `1..5` (only on bare ranges, never struct `{ .. }` or slice `[..]` patterns)
    if !p.contains('{') && !p.contains('(') && !p.contains('[') {
        if let Some((start, end)) = p.split_once("..=") {
            return format!("{}..={}", start.trim(), end.trim());
        }
        if let Some((start, end)) = p.split_once("..")
            && !start.trim().is_empty()
            && !end.trim().is_empty()
        {
            return format!("{}..{}", start.trim(), end.trim());
        }
    }

    // `Ok(v)` / `Err(e)` / `Some(v)`
    for (rust_ctor, clarity_ctor, bare_ctor) in [
        ("Ok(", "ok(", "ok"),
        ("Err(", "error(", "error"),
        ("Some(", "some(", "some"),
    ] {
        if let Some(inner) = p.strip_prefix(rust_ctor).and_then(|r| r.strip_suffix(')')) {
            if inner.trim() == "_" {
                return bare_ctor.to_string();
            }
            let sub = translate_rust_pattern_inner(inner, arm_map, false);
            return format!("{}{})", clarity_ctor, sub);
        }
    }

    // `Enum::Variant(x)` or `Enum::Variant { a, b }` or `Enum::Variant`
    let stripped = if let Some((_, after_colons)) = p.rsplit_once("::") {
        after_colons.trim()
    } else {
        p
    };

    if let Some(lp) = stripped.find('(')
        && stripped.ends_with(')')
    {
        let vname = to_clarity_variant_name(&stripped[..lp]);
        let args: Vec<String> = split_top_level(&stripped[lp + 1..stripped.len() - 1], ',', false)
            .into_iter()
            .map(|a| translate_rust_pattern_inner(a.trim(), arm_map, false))
            .collect();
        if args.is_empty() {
            return vname;
        }
        return format!("{}({})", vname, args.join(", "));
    }

    if let Some(lb) = stripped.find('{')
        && stripped.ends_with('}')
    {
        let vname = to_clarity_variant_name(&stripped[..lb]);
        let args: Vec<String> = split_top_level(&stripped[lb + 1..stripped.len() - 1], ',', false)
            .into_iter()
            .map(str::trim)
            .filter(|a| !a.is_empty() && *a != "..")
            .map(|a| {
                if let Some((field, pat)) = a.split_once(':') {
                    let fname = to_clarity_value_name(field.trim());
                    let sub = translate_rust_pattern_inner(pat.trim(), arm_map, false);
                    format!("{}: {}", fname, sub)
                } else {
                    let raw_bind = a.strip_prefix("ref ").unwrap_or(a);
                    let raw_bind = raw_bind.strip_prefix("mut ").unwrap_or(raw_bind).trim();
                    let cname = to_clarity_value_name(raw_bind);
                    arm_map.insert(raw_bind.to_string(), cname.clone());
                    cname
                }
            })
            .collect();
        if args.is_empty() {
            return vname;
        }
        return format!("{}({})", vname, args.join(", "));
    }

    // Literals (strings, numbers, booleans, char/byte literals)
    if stripped.starts_with('"')
        || stripped.starts_with('\'')
        || stripped.starts_with("b'")
        || stripped.starts_with("b\"")
        || stripped
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_digit() || c == '-')
        || stripped == "true"
        || stripped == "false"
    {
        return stripped.to_string();
    }

    // Uppercase bare variant vs lowercase binding
    if stripped
        .chars()
        .next()
        .is_some_and(|c| c.is_ascii_uppercase())
    {
        return to_clarity_variant_name(stripped);
    }

    let cname = to_clarity_value_name(stripped);
    arm_map.insert(stripped.to_string(), cname.clone());
    cname
}

fn translate_rust_format_args(
    inner: &str,
    local_map: &HashMap<String, String>,
    migrator: &RustMigrator,
) -> String {
    let args = split_top_level(inner, ',', false);
    if args.is_empty() {
        return "\"\"".to_string();
    }
    let fmt_lit = args[0].trim();
    if args.len() == 1 {
        return fmt_lit.to_string();
    }
    if fmt_lit.starts_with('"') && fmt_lit.ends_with('"') {
        let mut body = fmt_lit[1..fmt_lit.len() - 1].to_string();
        for arg in &args[1..] {
            let expr = migrator.translate_expr(arg.trim(), local_map);
            if let Some(pos) = body.find("{}") {
                body.replace_range(pos..pos + 2, &format!("{{{}}}", expr));
            } else if let Some(pos) = body.find("{:?}") {
                body.replace_range(pos..pos + 4, &format!("{{{}}}", expr));
            }
        }
        return format!("\"{}\"", body);
    }
    migrator.translate_expr(inner, local_map)
}

fn split_rust_match_arms(inner: &str) -> Vec<String> {
    let bytes = inner.as_bytes();
    let mut arms = Vec::new();
    let mut current = String::new();
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    let mut seen_arrow = false;
    let mut i = 0;

    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' {
            let start = i;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            current.push_str(&inner[start..i]);
            continue;
        }
        if paren == 0 && bracket == 0 && brace == 0 && i + 1 < bytes.len() && &bytes[i..i + 2] == b"=>"
        {
            seen_arrow = true;
            current.push_str("=>");
            i += 2;
            continue;
        }
        if paren == 0 && bracket == 0 && brace == 0 && seen_arrow && b == b',' {
            let trimmed = current.trim();
            if !trimmed.is_empty() {
                arms.push(trimmed.to_string());
            }
            current.clear();
            seen_arrow = false;
            i += 1;
            continue;
        }
        match b {
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => bracket += 1,
            b']' => bracket = bracket.saturating_sub(1),
            b'{' => brace += 1,
            b'}' => {
                brace = brace.saturating_sub(1);
                current.push('}');
                if brace == 0 && paren == 0 && bracket == 0 && seen_arrow {
                    let trimmed = current.trim();
                    if !trimmed.is_empty() {
                        arms.push(trimmed.to_string());
                    }
                    current.clear();
                    seen_arrow = false;
                }
                i += 1;
                continue;
            }
            _ => {}
        }
        let ch = inner[i..].chars().next().unwrap();
        current.push(ch);
        i += ch.len_utf8();
    }
    let trimmed = current.trim();
    if !trimmed.is_empty() {
        arms.push(trimmed.to_string());
    }
    arms
}

pub fn map_rust_type(raw: &str, ident_map: &HashMap<String, String>) -> String {
    let mut t = raw.trim();
    // Strip leading `&`, `&mut `, `&'a `, `&'static `
    while let Some(after_amp) = t.strip_prefix('&') {
        t = after_amp.trim_start();
        if t.starts_with('\'') {
            t = t
                .split_once(char::is_whitespace)
                .map(|(_, r)| r.trim_start())
                .unwrap_or(t);
        }
        if let Some(after_mut) = t.strip_prefix("mut ") {
            t = after_mut.trim_start();
        }
    }

    // Tuple type `(A, B)` -> `(MappedA, MappedB)`
    if t.starts_with('(') && t.ends_with(')') && t != "()" {
        let elems: Vec<String> = split_top_level(&t[1..t.len() - 1], ',', true)
            .into_iter()
            .map(str::trim)
            .filter(|e| !e.is_empty())
            .map(|e| map_rust_type(e, ident_map))
            .collect();
        if !elems.is_empty() {
            return format!("({})", elems.join(", "));
        }
    }

    // `[T]` slice or `[T; N]` array -> `T[]`
    if t.starts_with('[') && t.ends_with(']') {
        let inner = &t[1..t.len() - 1];
        let elem = split_top_level(inner, ';', true)
            .first()
            .copied()
            .unwrap_or(inner);
        return format_list_type(&map_rust_type(elem, ident_map));
    }

    // `impl Fn(A) -> B` / `dyn Fn(A) -> B` / `fn(A) -> B`
    let fn_t = t
        .strip_prefix("impl ")
        .or_else(|| t.strip_prefix("dyn "))
        .unwrap_or(t)
        .trim();
    for prefix in ["FnMut(", "FnOnce(", "Fn(", "fn("] {
        if let Some(after) = fn_t.strip_prefix(prefix)
            && let Some(rp) = find_matching_delim(fn_t, prefix.len() - 1, b'(', b')')
        {
            let params_slice = &fn_t[prefix.len()..rp];
            let params: Vec<String> = split_top_level(params_slice, ',', true)
                .into_iter()
                .map(str::trim)
                .filter(|p| !p.is_empty())
                .map(|p| map_rust_type(p, ident_map))
                .collect();
            let ret_part = fn_t[rp + 1..].trim();
            if let Some(ret) = ret_part.strip_prefix("->") {
                return format!(
                    "function({}) returns {}",
                    params.join(", "),
                    map_rust_type(ret.trim(), ident_map)
                );
            }
            let _ = after;
            return format!("function({})", params.join(", "));
        }
    }

    if let Some(inner) = unwrap_angle(t, "Vec") {
        return format_list_type(&map_rust_type(inner, ident_map));
    }
    if let Some(inner) = unwrap_angle(t, "HashSet").or_else(|| unwrap_angle(t, "BTreeSet")) {
        return format_generic_type_usage("Set", &[map_rust_type(inner, ident_map)]);
    }
    if let Some(inner) = unwrap_angle(t, "Option") {
        return format_optional_type(&map_rust_type(inner, ident_map));
    }
    if let Some(inner) = unwrap_angle(t, "Result")
        .or_else(|| unwrap_angle(t, "anyhow::Result"))
        .or_else(|| unwrap_angle(t, "io::Result"))
    {
        let parts = split_top_level(inner, ',', true);
        if parts.len() == 2 {
            return format!(
                "{} or error {}",
                map_rust_type(parts[0], ident_map),
                map_rust_type(parts[1], ident_map)
            );
        }
        if parts.len() == 1 {
            return format!("{} or error Error", map_rust_type(parts[0], ident_map));
        }
    }
    if let Some(inner) = unwrap_angle(t, "HashMap").or_else(|| unwrap_angle(t, "BTreeMap")) {
        let parts = split_top_level(inner, ',', true);
        if parts.len() == 2 {
            return format!(
                "Map of {} to {}",
                map_rust_type(parts[0], ident_map),
                map_rust_type(parts[1], ident_map)
            );
        }
    }
    if let Some(inner) = unwrap_angle(t, "Cow") {
        let parts = split_top_level(inner, ',', true);
        if let Some(last) = parts.last() {
            return map_rust_type(last, ident_map);
        }
    }
    for wrapper in ["Box", "Arc", "Rc", "Mutex", "RwLock", "Pin", "Cell", "RefCell"] {
        if let Some(inner) = unwrap_angle(t, wrapper) {
            return map_rust_type(inner, ident_map);
        }
    }

    match t {
        "String" | "str" => "Text".to_string(),
        "bool" => "Boolean".to_string(),
        "i8" | "i16" | "i32" | "i64" | "i128" | "isize" | "u8" | "u16" | "u32" | "u64"
        | "u128" | "usize" => "Integer".to_string(),
        "f32" | "f64" => "Float".to_string(),
        "()" => "Nothing".to_string(),
        other => {
            if let Some(mapped) = ident_map.get(other) {
                mapped.clone()
            } else if let Some(la) = other.find('<')
                && other.ends_with('>')
            {
                let base_raw = other[..la].trim();
                let short = base_raw.rsplit("::").next().unwrap_or(base_raw);
                let base = ident_map
                    .get(short)
                    .cloned()
                    .unwrap_or_else(|| to_clarity_type_name(short));
                let inner = &other[la + 1..other.len() - 1];
                let args: Vec<String> = split_top_level(inner, ',', true)
                    .into_iter()
                    .map(str::trim)
                    .filter(|a| !a.is_empty() && !a.starts_with('\''))
                    .map(|a| map_rust_type(a, ident_map))
                    .collect();
                format_generic_type_usage(&base, &args)
            } else {
                let base = other.split('<').next().unwrap_or(other).trim();
                to_clarity_type_name(base)
            }
        }
    }
}

fn unwrap_angle<'a>(t: &'a str, name: &str) -> Option<&'a str> {
    let rest = t.strip_prefix(name)?.trim_start();
    if rest.starts_with('<') && rest.ends_with('>') {
        Some(&rest[1..rest.len() - 1])
    } else {
        None
    }
}

fn strip_rust_vis(rest: &str) -> (bool, &str, usize) {
    if !starts_with_kw(rest, "pub") {
        return (false, rest, 0);
    }
    let mut after = rest["pub".len()..].trim_start();
    if after.starts_with('(')
        && let Some(rp) = find_matching_delim(after, 0, b'(', b')')
    {
        after = after[rp + 1..].trim_start();
    }
    let consumed = rest.len() - after.len();
    (true, after, consumed)
}

fn strip_leading_attrs(mut s: &str) -> &str {
    loop {
        s = s.trim_start();
        if s.starts_with("#[")
            && let Some(lb) = s.find('[')
            && let Some(rb) = find_matching_delim(s, lb, b'[', b']')
        {
            s = &s[rb + 1..];
            continue;
        }
        break;
    }
    s
}

fn starts_with_kw(s: &str, kw: &str) -> bool {
    let Some(rest) = s.strip_prefix(kw) else {
        return false;
    };
    rest.is_empty()
        || rest
            .chars()
            .next()
            .is_some_and(|c| !c.is_ascii_alphanumeric() && c != '_')
}

fn find_rust_item_end(s: &str) -> usize {
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b';' {
            return i + 1;
        }
        if bytes[i] == b'{' {
            if let Some(rb) = find_matching_delim(s, i, b'{', b'}') {
                return rb + 1;
            }
        }
        i += 1;
    }
    s.len()
}

fn strip_rust_fn_quals(mut s: &str) -> (&str, bool) {
    let mut is_async = false;
    loop {
        s = s.trim_start();
        if starts_with_kw(s, "const") {
            s = s["const".len()..].trim_start();
            continue;
        }
        if starts_with_kw(s, "async") {
            is_async = true;
            s = s["async".len()..].trim_start();
            continue;
        }
        if starts_with_kw(s, "unsafe") {
            s = s["unsafe".len()..].trim_start();
            continue;
        }
        if starts_with_kw(s, "extern") {
            s = s["extern".len()..].trim_start();
            if s.starts_with('"')
                && let Some(end_q) = s[1..].find('"')
            {
                s = s[end_q + 2..].trim_start();
            }
            continue;
        }
        break;
    }
    (s, is_async)
}

fn is_rust_fn_start(s: &str) -> bool {
    let (after, _) = strip_rust_fn_quals(s);
    starts_with_kw(after, "fn")
}

fn find_top_level_else_block(s: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' {
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        if paren == 0 && bracket == 0 && brace == 0 && s[i..].starts_with("else") {
            let prev_ok = i == 0 || !bytes[i - 1].is_ascii_alphanumeric() && bytes[i - 1] != b'_';
            let after = s[i + 4..].trim_start();
            if prev_ok && after.starts_with('{') {
                return Some(i);
            }
        }
        match b {
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => bracket += 1,
            b']' => bracket = bracket.saturating_sub(1),
            b'{' => brace += 1,
            b'}' => brace = brace.saturating_sub(1),
            _ => {}
        }
        i += 1;
    }
    None
}

fn is_inside_quotes(prefix: &str) -> bool {
    let bytes = prefix.as_bytes();
    let mut in_dq = false;
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'\\' && in_dq && i + 1 < bytes.len() {
            i += 2;
            continue;
        }
        if bytes[i] == b'"' {
            in_dq = !in_dq;
        }
        i += 1;
    }
    in_dq
}

fn truncate_snippet(s: &str) -> String {
    let one_line = s.replace('\n', " ");
    if one_line.len() > 80 {
        format!("{}...", &one_line[..80])
    } else {
        one_line
    }
}
