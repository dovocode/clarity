//! Go (`.go`) -> Clarity (`.clarity`) source migrator.

use std::collections::{HashMap, HashSet};

use crate::migrate::MigratedSource;
use crate::migrate::common::{
    detect_mutated_vars, find_call_open_paren, find_matching_delim, find_plain_assignment,
    format_action_decl, format_action_signature, format_assignment_stmt, format_call_with_args,
    format_compound_assignment_stmt, format_generic_type_usage, format_if_branch_chain,
    format_list_type, format_match_arm, format_optional_type, format_record_literal, indent_lines,
    line_number_at, rewrite_common_expr, simplify_clarity_idioms, split_block_statements,
    split_top_level, strip_c_style_comments,
};
use crate::migrate::naming::{
    to_clarity_action_name, to_clarity_type_name, to_clarity_value_name,
};

struct GoMigrator<'a> {
    cleaned: String,
    go_module: Option<&'a str>,
    out: String,
    warnings: Vec<(usize, String)>,
    has_main: bool,
    exported_symbols: Vec<String>,
    ident_map: HashMap<String, String>,
    known_records: HashSet<String>,
}

pub fn migrate_go_source(source: &str, go_module: Option<&str>) -> MigratedSource {
    let cleaned = strip_c_style_comments(source);
    let mut m = GoMigrator {
        cleaned,
        go_module,
        out: String::new(),
        warnings: Vec::new(),
        has_main: false,
        exported_symbols: Vec::new(),
        ident_map: HashMap::new(),
        known_records: HashSet::new(),
    };
    m.migrate_all();
    MigratedSource {
        clarity_code: m.out,
        warnings: m.warnings,
        has_main: m.has_main,
        exported_symbols: m.exported_symbols,
    }
}

impl<'a> GoMigrator<'a> {
    fn migrate_all(&mut self) {
        let src = self.cleaned.clone();
        // Pre-scan top-level Go function names so forward calls resolve cleanly
        for raw_line in src.lines() {
            let t = raw_line.trim();
            if let Some(rest) = t.strip_prefix("func ") {
                let mut cur = rest.trim_start();
                if cur.starts_with('(')
                    && let Some(rp) = find_matching_delim(cur, 0, b'(', b')')
                {
                    cur = cur[rp + 1..].trim_start();
                }
                if let Some(lp) = cur.find('(') {
                    let fname = cur[..lp].split('[').next().unwrap_or("").trim();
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

        while pos < bytes.len() {
            while pos < bytes.len() && bytes[pos].is_ascii_whitespace() {
                pos += 1;
            }
            if pos >= bytes.len() {
                break;
            }

            let line = line_number_at(&src, pos);
            let rest = &src[pos..];

            // `package <name>`
            if starts_with_kw(rest, "package") {
                pos += next_line_end(rest);
                continue;
            }

            // `import (...)` or `import "..."`
            if starts_with_kw(rest, "import") {
                let after = rest["import".len()..].trim_start();
                let offset = rest.len() - after.len();
                if after.starts_with('(')
                    && let Some(rp) = find_matching_delim(after, 0, b'(', b')')
                {
                    for imp_line in after[1..rp].lines() {
                        self.emit_go_import_spec(imp_line.trim(), line);
                    }
                    pos += offset + rp + 1;
                    continue;
                } else {
                    let end = next_line_end(after);
                    self.emit_go_import_spec(after[..end].trim(), line);
                    pos += offset + end;
                    continue;
                }
            }

            // `type Name struct { ... }` or `type Name Base`
            if starts_with_kw(rest, "type") {
                if let Some(consumed) = self.emit_type_decl(rest, line) {
                    pos += consumed;
                    continue;
                }
            }

            // `func ...`
            if starts_with_kw(rest, "func") {
                if let Some(consumed) = self.emit_func_decl(rest, line) {
                    pos += consumed;
                    continue;
                }
            }

            // `const (...)` / `const X = ...` / `var (...)` top-level
            if starts_with_kw(rest, "const") {
                let end = find_go_top_decl_end(rest);
                self.emit_go_const_decl(rest[..end].trim());
                pos += end;
                continue;
            }
            if starts_with_kw(rest, "var") {
                let end = find_go_top_decl_end(rest);
                let snippet = rest[..end].trim();
                self.warnings.push((
                    line,
                    format!(
                        "Top-level Go declaration '{}' has no direct Clarity top-level equivalent; move into an action.",
                        truncate_snippet(snippet)
                    ),
                ));
                self.out.push_str(&format!(
                    "// TODO(clarity-migrate): {}\n\n",
                    snippet.replace('\n', " ")
                ));
                pos += end;
                continue;
            }

            let end = next_line_end(rest).max(1);
            let snippet = rest[..end].trim();
            if !snippet.is_empty() {
                self.warnings.push((
                    line,
                    format!(
                        "Unsupported top-level Go construct: {}",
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

    fn emit_go_import_spec(&mut self, spec: &str, _line: usize) {
        let s = spec.trim();
        if s.is_empty() {
            return;
        }
        let (alias_opt, pkg_raw) = if let Some((a, p)) = s.split_once(' ') {
            (Some(a.trim()), p.trim())
        } else {
            (None, s)
        };
        let pkg = pkg_raw.trim_matches('"');
        // `fmt` and `errors` are translated directly to Clarity built-ins (`print`, `fail with`)
        if pkg == "fmt" || pkg == "errors" {
            return;
        }

        if let Some(module_prefix) = self.go_module
            && let Some(sub) = pkg.strip_prefix(&format!("{}/", module_prefix))
        {
            self.out.push_str(&format!(
                "// TODO(clarity-migrate): replace local Go package import with named Clarity symbols:\n\
                 // from \"./{}\" use {{ ... }}\n",
                sub
            ));
            return;
        }

        let alias = alias_opt
            .filter(|&a| a != "_" && a != ".")
            .map(str::to_string)
            .unwrap_or_else(|| {
                pkg.rsplit('/')
                    .next()
                    .unwrap_or(pkg)
                    .to_string()
            });
        let safe_alias = to_clarity_value_name(&alias);
        self.ident_map.insert(alias, safe_alias.clone());
        self.out
            .push_str(&format!("from go \"{}\" as {}\n", pkg, safe_alias));
    }

    fn emit_go_const_decl(&mut self, snippet: &str) {
        let rest = snippet.strip_prefix("const").unwrap_or(snippet).trim();
        let lines_src: Vec<&str> = if rest.starts_with('(') && rest.ends_with(')') {
            rest[1..rest.len() - 1].lines().collect()
        } else {
            vec![rest]
        };
        let mut iota_idx: Option<i64> = None;
        let mut last_ty: Option<String> = None;
        for raw_line in lines_src {
            let t = raw_line.trim();
            if t.is_empty() {
                continue;
            }
            if let Some(eq) = find_plain_assignment(t) {
                let lhs = t[..eq].trim();
                let rhs = t[eq + 1..].trim();
                let mut parts = lhs.split_whitespace();
                let Some(raw_name) = parts.next() else {
                    continue;
                };
                let ty_raw: String = parts.collect::<Vec<_>>().join(" ");
                let ty_opt = if ty_raw.is_empty() {
                    None
                } else {
                    let mapped = map_go_type(&ty_raw, &self.ident_map);
                    last_ty = Some(mapped.clone());
                    Some(mapped)
                };
                let cname = to_clarity_value_name(raw_name);
                self.ident_map.insert(raw_name.to_string(), cname.clone());
                let vis = if is_go_exported(raw_name) { "public " } else { "" };
                let val = if rhs == "iota" {
                    iota_idx = Some(0);
                    "0".to_string()
                } else {
                    iota_idx = None;
                    self.translate_expr(rhs, &self.ident_map)
                };
                if let Some(ty) = ty_opt {
                    self.out
                        .push_str(&format!("{}constant {}: {} = {}\n", vis, cname, ty, val));
                } else {
                    self.out
                        .push_str(&format!("{}constant {} = {}\n", vis, cname, val));
                }
            } else if let Some(n) = iota_idx {
                let next_n = n + 1;
                iota_idx = Some(next_n);
                let raw_name = t.split_whitespace().next().unwrap_or(t);
                let cname = to_clarity_value_name(raw_name);
                self.ident_map.insert(raw_name.to_string(), cname.clone());
                let vis = if is_go_exported(raw_name) { "public " } else { "" };
                if let Some(ref ty) = last_ty {
                    self.out.push_str(&format!(
                        "{}constant {}: {} = {}\n",
                        vis, cname, ty, next_n
                    ));
                } else {
                    self.out
                        .push_str(&format!("{}constant {} = {}\n", vis, cname, next_n));
                }
            }
        }
        self.out.push('\n');
    }

    fn emit_type_decl(&mut self, rest: &str, _line: usize) -> Option<usize> {
        let after = rest["type".len()..].trim_start();
        let offset = rest.len() - after.len();
        let line_end = next_line_end(after);
        let first_line = after[..line_end].trim();

        // `type Name struct { ... }`
        if first_line.contains("struct") {
            let lb = after.find('{')?;
            let rb = find_matching_delim(after, lb, b'{', b'}')?;
            let raw_name = after[..lb]
                .split_whitespace()
                .next()?
                .trim();
            let is_public = is_go_exported(raw_name);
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
            for field_line in after[lb + 1..rb].lines() {
                // Strip struct tags `` `json:"..."` ``
                let f = field_line.split('`').next().unwrap_or("").trim();
                if f.is_empty() {
                    continue;
                }
                // Handle grouped fields `X, Y int`
                if let Some(comma_idx) = f.find(',') {
                    let parts: Vec<&str> = f.split_whitespace().collect();
                    if parts.len() >= 2 {
                        let ftype_raw = parts.last().copied().unwrap_or("Text");
                        let names_part = f[..f.rfind(ftype_raw).unwrap_or(comma_idx)].trim();
                        let ftype = map_go_type(ftype_raw, &self.ident_map);
                        for n in names_part.split(',') {
                            let n = n.trim();
                            if !n.is_empty() {
                                self.out.push_str(&format!(
                                    "    {}: {}\n",
                                    to_clarity_value_name(n),
                                    ftype
                                ));
                            }
                        }
                        continue;
                    }
                }
                let mut parts = f.split_whitespace();
                let Some(fname_raw) = parts.next() else {
                    continue;
                };
                let ftype_raw: String = parts.collect::<Vec<_>>().join(" ");
                if ftype_raw.is_empty() {
                    // Embedded struct/interface field (e.g. `sync.Mutex`, `BaseModel`)
                    let emb = fname_raw.trim_start_matches('*');
                    let short = emb.rsplit('.').next().unwrap_or(emb);
                    self.out.push_str(&format!(
                        "    // embeds {} ({})\n",
                        to_clarity_value_name(short),
                        map_go_type(emb, &self.ident_map)
                    ));
                    continue;
                }
                let fname = to_clarity_value_name(fname_raw);
                let ftype = map_go_type(&ftype_raw, &self.ident_map);
                self.out.push_str(&format!("    {}: {}\n", fname, ftype));
            }
            self.out.push_str("}\n\n");
            return Some(offset + rb + 1);
        }

        // `type Name interface { ... }` -> translated interface comment block
        if first_line.contains("interface") {
            if let Some(lb) = after.find('{')
                && let Some(rb) = find_matching_delim(after, lb, b'{', b'}')
            {
                let raw_name = after[..lb].split_whitespace().next().unwrap_or("Interface");
                let is_public = is_go_exported(raw_name);
                let clarity_name = to_clarity_type_name(raw_name);
                self.ident_map
                    .insert(raw_name.to_string(), clarity_name.clone());
                if !self.out.is_empty() && !self.out.ends_with("\n\n") {
                    self.out.push('\n');
                }
                let vis = if is_public { "public " } else { "" };
                self.out
                    .push_str(&format!("// {}interface {} {{\n", vis, clarity_name));
                for mline in after[lb + 1..rb].lines() {
                    let m = mline.trim();
                    if m.is_empty() {
                        continue;
                    }
                    if let Some(lp) = m.find('(')
                        && let Some(rp) = find_matching_delim(m, lp, b'(', b')')
                    {
                        let mname = to_clarity_action_name(m[..lp].trim());
                        let params = parse_go_params(&m[lp + 1..rp], &self.ident_map);
                        let (ret_clause, _) = map_go_return_type(m[rp + 1..].trim(), &self.ident_map);
                        let p: Vec<String> = params
                            .into_iter()
                            .map(|(n, ty)| format!("{}: {}", to_clarity_value_name(&n), ty))
                            .collect();
                        self.out.push_str(&format!(
                            "//     function {}({}){}\n",
                            mname,
                            p.join(", "),
                            ret_clause
                        ));
                    } else {
                        self.out.push_str(&format!("//     {}\n", map_go_type(m, &self.ident_map)));
                    }
                }
                self.out.push_str("// }\n\n");
                return Some(offset + rb + 1);
            }
        }

        // `type Name BaseType`
        let parts: Vec<&str> = first_line.split_whitespace().collect();
        if parts.len() >= 2 {
            let raw_name = parts[0];
            let base_raw = parts[1..].join(" ");
            let base_raw = base_raw.trim_start_matches('=').trim();
            let is_public = is_go_exported(raw_name);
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
                map_go_type(base_raw, &self.ident_map)
            ));
            return Some(offset + line_end);
        }

        None
    }

    fn emit_func_decl(&mut self, rest: &str, line: usize) -> Option<usize> {
        let mut cursor = rest["func".len()..].trim_start();
        let mut receiver_param: Option<(String, String, String)> = None;

        // Optional method receiver `func (r *Order) Total() int`
        if cursor.starts_with('(') {
            let rp = find_matching_delim(cursor, 0, b'(', b')')?;
            let recv_inner = cursor[1..rp].trim();
            let mut rparts = recv_inner.split_whitespace();
            if let (Some(rname), Some(rty)) = (rparts.next(), rparts.next()) {
                let clean_ty = rty.trim_start_matches('*');
                let cname = to_clarity_value_name(rname);
                let cty = map_go_type(clean_ty, &self.ident_map);
                receiver_param = Some((rname.to_string(), cname, cty));
            }
            cursor = cursor[rp + 1..].trim_start();
        }

        let lp = cursor.find('(')?;
        let raw_name = cursor[..lp].split('[').next().unwrap_or("").trim();
        let rp = find_matching_delim(cursor, lp, b'(', b')')?;
        let lb_rel = cursor[rp + 1..].find('{')?;
        let lb = rp + 1 + lb_rel;
        let rb = find_matching_delim(cursor, lb, b'{', b'}')?;

        let params_raw = &cursor[lp + 1..rp];
        let ret_raw = cursor[rp + 1..lb].trim();
        let body = &cursor[lb + 1..rb];

        let is_public = is_go_exported(raw_name);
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
        let mut params = Vec::new();
        if let Some((orig, cname, cty)) = receiver_param {
            local_map.insert(orig, cname.clone());
            params.push((cname, cty));
        }
        for (orig, cty) in parse_go_params(params_raw, &self.ident_map) {
            let cname = to_clarity_value_name(&orig);
            local_map.insert(orig, cname.clone());
            params.push((cname, cty));
        }

        let (ret_clause, is_fallible) = map_go_return_type(ret_raw, &self.ident_map);

        if !self.out.is_empty() && !self.out.ends_with("\n\n") {
            self.out.push('\n');
        }
        let vis = if is_public { "public " } else { "" };
        let sig = format_action_signature(
            &format!("{}function ", vis),
            &clarity_name,
            "",
            &params,
            &ret_clause,
        );
        let translated = self.translate_block(body, &mut local_map, is_fallible, line);
        self.out.push_str(&format_action_decl(
            &sig,
            &translated,
            ret_clause.is_empty(),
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
        base_line: usize,
    ) -> String {
        let mutated = detect_mutated_vars(body);
        let stmts = split_block_statements(body);
        let mut out = String::new();
        let mut idx = 0usize;

        while idx < stmts.len() {
            let s = stmts[idx].trim();
            if s.is_empty() {
                idx += 1;
                continue;
            }

            // `if ... { ... } [else ...]`
            if starts_with_kw(s, "if") {
                if let Some(translated) =
                    self.translate_if_chain(s, local_map, is_fallible, base_line)
                {
                    out.push_str(&translated);
                    idx += 1;
                    continue;
                }
            }

            // `for ... { ... }`
            if starts_with_kw(s, "for") {
                if let Some(translated) =
                    self.translate_for_loop(s, local_map, is_fallible, base_line)
                {
                    out.push_str(&translated);
                    idx += 1;
                    continue;
                }
            }

            // `switch ... { ... }`
            if starts_with_kw(s, "switch") {
                if let Some(translated) =
                    self.translate_switch(s, local_map, is_fallible, base_line)
                {
                    out.push_str(&translated);
                    idx += 1;
                    continue;
                }
            }

            // `select { ... }`
            if starts_with_kw(s, "select") {
                if let Some(translated) =
                    self.translate_select(s, local_map, is_fallible, base_line)
                {
                    out.push_str(&translated);
                    idx += 1;
                    continue;
                }
            }

            // Idiomatic Go error propagation in fallible function:
            //   val, err := call(...)
            //   if err != nil { return ..., err }
            if is_fallible
                && let Some((lhs, rhs)) = s.split_once(":=")
                && let Some((val_var, err_var)) = lhs.split_once(',')
                && idx + 1 < stmts.len()
                && is_go_err_return_check(stmts[idx + 1].trim(), err_var.trim())
            {
                let raw_val = val_var.trim();
                let cvar = to_clarity_value_name(raw_val);
                let expr = self.translate_expr(rhs.trim(), local_map);
                local_map.insert(raw_val.to_string(), cvar.clone());
                let mut_kw = if mutated.contains(raw_val) {
                    "variable "
                } else {
                    "let "
                };
                out.push_str(&format!("{}{} = {} or fail\n", mut_kw, cvar, expr));
                idx += 2;
                continue;
            }

            // Idiomatic Go error check in non-fallible function (e.g. `main`):
            //   val, err := call(...)
            //   if err != nil { ... }
            //   <rest>
            if !is_fallible
                && let Some((lhs, rhs)) = s.split_once(":=")
                && let Some((val_var, err_var)) = lhs.split_once(',')
                && idx + 1 < stmts.len()
                && let Some(err_body_raw) = extract_go_err_block(stmts[idx + 1].trim(), err_var.trim())
            {
                let raw_val = val_var.trim();
                let raw_err = err_var.trim();
                let cval = to_clarity_value_name(raw_val);
                let cerr = to_clarity_value_name(raw_err);
                let expr = self.translate_expr(rhs.trim(), local_map);

                let mut ok_map = local_map.clone();
                ok_map.insert(raw_val.to_string(), cval.clone());
                let rest_raw = stmts[idx + 2..].join("\n");
                let ok_body = self.translate_block(&rest_raw, &mut ok_map, is_fallible, base_line);

                let mut err_map = local_map.clone();
                err_map.insert(raw_err.to_string(), cerr.clone());
                let err_body_no_ret: String = err_body_raw
                    .lines()
                    .filter(|l| l.trim() != "return")
                    .collect::<Vec<_>>()
                    .join("\n");
                let err_body =
                    self.translate_block(&err_body_no_ret, &mut err_map, is_fallible, base_line);

                out.push_str(&format!("match {} {{\n", expr));
                out.push_str(&format_match_arm(&format!("ok({})", cval), None, &ok_body));
                out.push_str(&format_match_arm(&format!("error({})", cerr), None, &err_body));
                out.push_str("}\n");
                break;
            }

            // Short declaration `x := expr`, map comma-ok `v, ok := m[k]`, or multi-value `a, b := call()`
            if let Some((lhs, rhs)) = s.split_once(":=") {
                let lhs_t = lhs.trim();
                let rhs_t = rhs.trim();
                if lhs_t.contains(',') {
                    let vars: Vec<&str> = lhs_t.split(',').map(str::trim).collect();
                    let mut cnames = Vec::new();
                    for v in &vars {
                        let cv = to_clarity_value_name(v);
                        if *v != "_" {
                            local_map.insert((*v).to_string(), cv.clone());
                        }
                        cnames.push(cv);
                    }
                    // Map lookup comma-ok: `val, ok := m[k]` -> `(val, ok) = value for (k) in (m)`
                    let expr = if vars.len() == 2
                        && let Some(lb) = rhs_t.find('[')
                        && rhs_t.ends_with(']')
                        && !rhs_t[..lb].contains(' ')
                    {
                        let m = self.translate_expr(&rhs_t[..lb], local_map);
                        let k = self.translate_expr(&rhs_t[lb + 1..rhs_t.len() - 1], local_map);
                        format!("value for ({}) in ({})", k, m)
                    } else {
                        self.translate_expr(rhs_t, local_map)
                    };
                    out.push_str(&format!("let ({}) = {}\n", cnames.join(", "), expr));
                    idx += 1;
                    continue;
                }
                let raw_var = lhs_t;
                let cvar = to_clarity_value_name(raw_var);
                let expr = self.translate_expr(rhs_t, local_map);
                local_map.insert(raw_var.to_string(), cvar.clone());
                let mut_kw = if mutated.contains(raw_var) {
                    "variable "
                } else {
                    "let "
                };
                out.push_str(&format!("{}{} = {}\n", mut_kw, cvar, expr));
                idx += 1;
                continue;
            }

            // `var x T = expr` or `var x T`
            if let Some(rest) = s.strip_prefix("var ") {
                if let Some(eq) = find_plain_assignment(rest) {
                    let lhs = rest[..eq].trim();
                    let rhs = rest[eq + 1..].trim();
                    let mut parts = lhs.split_whitespace();
                    let raw_var = parts.next().unwrap_or("value");
                    let ty_raw: String = parts.collect::<Vec<_>>().join(" ");
                    let cvar = to_clarity_value_name(raw_var);
                    let expr = self.translate_expr(rhs, local_map);
                    local_map.insert(raw_var.to_string(), cvar.clone());
                    let mut_kw = if mutated.contains(raw_var) {
                        "variable "
                    } else {
                        "let "
                    };
                    if ty_raw.is_empty() {
                        out.push_str(&format!("{}{} = {}\n", mut_kw, cvar, expr));
                    } else {
                        let cty = map_go_type(&ty_raw, local_map);
                        out.push_str(&format!("{}{}: {} = {}\n", mut_kw, cvar, cty, expr));
                    }
                    idx += 1;
                    continue;
                } else {
                    let mut parts = rest.split_whitespace();
                    if let (Some(raw_var), Some(first_ty)) = (parts.next(), parts.next()) {
                        let mut ty_raw = first_ty.to_string();
                        for p in parts {
                            ty_raw.push(' ');
                            ty_raw.push_str(p);
                        }
                        let cvar = to_clarity_value_name(raw_var);
                        let cty = map_go_type(&ty_raw, local_map);
                        let zero = default_value_for_clarity_type(&cty);
                        local_map.insert(raw_var.to_string(), cvar.clone());
                        let mut_kw = if mutated.contains(raw_var) {
                            "variable "
                        } else {
                            "let "
                        };
                        out.push_str(&format!("{}{}: {} = {}\n", mut_kw, cvar, cty, zero));
                        idx += 1;
                        continue;
                    }
                }
            }

            // `return ...`
            if s == "return" {
                out.push_str("return\n");
                idx += 1;
                continue;
            }
            if let Some(rest) = s.strip_prefix("return ") {
                out.push_str(&self.translate_return(rest.trim(), local_map, is_fallible));
                idx += 1;
                continue;
            }

            if s == "break" || s == "continue" {
                out.push_str(s);
                out.push('\n');
                idx += 1;
                continue;
            }

            // `defer expr` -> `on exit { expr }`
            if let Some(rest) = s.strip_prefix("defer ") {
                let expr = self.translate_expr(rest.trim(), local_map);
                out.push_str(&format!("// on exit: {}\n", expr));
                idx += 1;
                continue;
            }

            // `go expr` -> `in background { expr }`
            if let Some(rest) = s.strip_prefix("go ") {
                let expr = self.translate_expr(rest.trim(), local_map);
                out.push_str(&format!("// in background: {}\n", expr));
                idx += 1;
                continue;
            }

            // Channel send `ch <- val` -> `send val to ch`
            if let Some((ch_raw, val_raw)) = s.split_once("<-")
                && !ch_raw.trim().is_empty()
                && !ch_raw.contains('=')
                && !ch_raw.contains('(')
            {
                let ch = self.translate_expr(ch_raw.trim(), local_map);
                let val = self.translate_expr(val_raw.trim(), local_map);
                out.push_str(&format!("send {} to {}\n", val, ch));
                idx += 1;
                continue;
            }

            // `fmt.Println(...)` / `fmt.Print(...)` / `log.Println(...)`
            if let Some(rest) = s
                .strip_prefix("fmt.Println(")
                .or_else(|| s.strip_prefix("fmt.Print("))
                .or_else(|| s.strip_prefix("log.Println("))
                && let Some(inner) = rest.strip_suffix(')')
            {
                let expr = self.translate_expr(inner.trim(), local_map);
                out.push_str(&format!("print({})\n", expr));
                idx += 1;
                continue;
            }

            // `fmt.Printf(...)` / `log.Printf(...)`
            if let Some(rest) = s
                .strip_prefix("fmt.Printf(")
                .or_else(|| s.strip_prefix("log.Printf("))
                && let Some(inner) = rest.strip_suffix(')')
            {
                let expr = translate_go_sprintf(inner.trim(), local_map, self);
                out.push_str(&format!("print({})\n", expr));
                idx += 1;
                continue;
            }

            // `delete(m, k)` -> `remove k from m`
            if let Some(rest) = s.strip_prefix("delete(")
                && let Some(inner) = rest.strip_suffix(')')
            {
                let args = split_top_level(inner, ',', false);
                if args.len() == 2 {
                    let m = self.translate_expr(args[0], local_map);
                    let k = self.translate_expr(args[1], local_map);
                    out.push_str(&format!("remove {} from {}\n", k, m));
                    idx += 1;
                    continue;
                }
            }

            // `xs = append(xs, v)` -> `append v to xs` (also supports multiple values)
            if let Some(eq) = find_plain_assignment(s) {
                let lhs = s[..eq].trim();
                let rhs = s[eq + 1..].trim();
                if let Some(rest) = rhs.strip_prefix("append(")
                    && let Some(inner) = rest.strip_suffix(')')
                {
                    let args = split_top_level(inner, ',', false);
                    if args.len() >= 2 && args[0].trim() == lhs {
                        let target = self.translate_expr(lhs, local_map);
                        if args.len() == 2 {
                            let val = self.translate_expr(args[1].trim().trim_end_matches("..."), local_map);
                            out.push_str(&format!("append {} to {}\n", val, target));
                        } else {
                            let vals: Vec<String> = args[1..]
                                .iter()
                                .map(|a| self.translate_expr(a.trim().trim_end_matches("..."), local_map))
                                .collect();
                            out.push_str(&format!("append [{}] to {}\n", vals.join(", "), target));
                        }
                        idx += 1;
                        continue;
                    }
                }
                // `m[k] = v` -> `set m[k] to v`
                if let Some(lb) = lhs.find('[')
                    && lhs.ends_with(']')
                {
                    let map_name = self.translate_expr(&lhs[..lb], local_map);
                    let key = self.translate_expr(&lhs[lb + 1..lhs.len() - 1], local_map);
                    let val = self.translate_expr(rhs, local_map);
                    out.push_str(&format!("set {}[{}] to {}\n", map_name, key, val));
                    idx += 1;
                    continue;
                }
                let target = self.translate_expr(lhs, local_map);
                let val = self.translate_expr(rhs, local_map);
                out.push_str(&format_assignment_stmt(&target, &val));
                out.push('\n');
                idx += 1;
                continue;
            }

            // `x++` / `x--` / `x += e` / `x -= e` / `x *= e` / `x /= e`
            if let Some(lhs) = s.strip_suffix("++") {
                let var = self.translate_expr(lhs.trim(), local_map);
                out.push_str(&format!("increase {} by 1\n", var));
                idx += 1;
                continue;
            }
            if let Some(lhs) = s.strip_suffix("--") {
                let var = self.translate_expr(lhs.trim(), local_map);
                out.push_str(&format!("decrease {} by 1\n", var));
                idx += 1;
                continue;
            }
            if let Some((lhs, rhs)) = s.split_once("+=") {
                let target = self.translate_expr(lhs.trim(), local_map);
                let val = self.translate_expr(rhs.trim(), local_map);
                out.push_str(&format_compound_assignment_stmt(&target, "+=", &val));
                out.push('\n');
                idx += 1;
                continue;
            }
            if let Some((lhs, rhs)) = s.split_once("-=") {
                let target = self.translate_expr(lhs.trim(), local_map);
                let val = self.translate_expr(rhs.trim(), local_map);
                out.push_str(&format_compound_assignment_stmt(&target, "-=", &val));
                out.push('\n');
                idx += 1;
                continue;
            }
            if let Some((lhs, rhs)) = s.split_once("*=") {
                let target = self.translate_expr(lhs.trim(), local_map);
                let val = self.translate_expr(rhs.trim(), local_map);
                out.push_str(&format_compound_assignment_stmt(&target, "*=", &val));
                out.push('\n');
                idx += 1;
                continue;
            }
            if let Some((lhs, rhs)) = s.split_once("/=") {
                let target = self.translate_expr(lhs.trim(), local_map);
                let val = self.translate_expr(rhs.trim(), local_map);
                out.push_str(&format_compound_assignment_stmt(&target, "/=", &val));
                out.push('\n');
                idx += 1;
                continue;
            }

            let expr = self.translate_expr(s, local_map);
            out.push_str(&expr);
            out.push('\n');
            idx += 1;
        }

        out
    }

    fn translate_return(
        &self,
        rest: &str,
        local_map: &HashMap<String, String>,
        is_fallible: bool,
    ) -> String {
        if is_fallible {
            let parts = split_top_level(rest, ',', false);
            if parts.len() == 2 {
                let val_part = parts[0].trim();
                let err_part = parts[1].trim();
                if err_part == "nil" {
                    return format!("return {}\n", self.translate_expr(val_part, local_map));
                }
                let err_expr = unwrap_go_error_expr(err_part, local_map, self);
                return format!("fail with {}\n", err_expr);
            }
            if rest == "nil" {
                return "return none\n".to_string();
            }
            if rest.starts_with("errors.New(") || rest.starts_with("fmt.Errorf(") {
                let err_expr = unwrap_go_error_expr(rest, local_map, self);
                return format!("fail with {}\n", err_expr);
            }
        }
        format!("return {}\n", self.translate_expr(rest, local_map))
    }

    fn translate_if_chain(
        &mut self,
        s: &str,
        local_map: &mut HashMap<String, String>,
        is_fallible: bool,
        base_line: usize,
    ) -> Option<String> {
        let mut prefix = String::new();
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
                        base_line,
                    );
                    branches.push((None, inner));
                    prefix.push_str(&format_if_branch_chain(&branches));
                    return Some(prefix);
                }
            } else {
                prefix.push_str(&format_if_branch_chain(&branches));
                return Some(prefix);
            }

            let lb = cursor.find('{')?;
            let cond_raw = cursor[..lb].trim();
            // Handle Go inline init statement: `if err := doWork(); err != nil { ... }`
            let cond = if first
                && let Some((init_raw, real_cond)) = cond_raw.split_once(';')
            {
                let init_translated =
                    self.translate_block(init_raw.trim(), local_map, is_fallible, base_line);
                prefix.push_str(&init_translated);
                self.translate_expr(real_cond.trim(), local_map)
            } else {
                self.translate_expr(cond_raw, local_map)
            };
            let rb = find_matching_delim(cursor, lb, b'{', b'}')?;
            let inner =
                self.translate_block(&cursor[lb + 1..rb], local_map, is_fallible, base_line);
            branches.push((Some(cond), inner));

            cursor = cursor[rb + 1..].trim_start();
            first = false;
            if cursor.is_empty() {
                prefix.push_str(&format_if_branch_chain(&branches));
                return Some(prefix);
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

        // `for { ... }`
        if header.is_empty() {
            let inner = self.translate_block(body, local_map, is_fallible, base_line);
            let mut out = "while true {\n".to_string();
            out.push_str(&indent_lines(&inner, 4));
            out.push_str("}\n");
            return Some(out);
        }

        // `for k, v := range xs` / `for _, item = range xs` / `for range xs`
        if let Some(iter_raw) = header.strip_prefix("range ") {
            let iter_expr = self.translate_expr(iter_raw.trim(), local_map);
            let inner = self.translate_block(body, local_map, is_fallible, base_line);
            let mut out = format!("for each _ in {} {{\n", iter_expr);
            out.push_str(&indent_lines(&inner, 4));
            out.push_str("}\n");
            return Some(out);
        }
        if let Some((lhs, rhs)) = header.split_once(":=").or_else(|| header.split_once('='))
            && let Some(iter_raw) = rhs.trim().strip_prefix("range ")
        {
            let iter_expr = self.translate_expr(iter_raw.trim(), local_map);
            let vars: Vec<&str> = lhs.split(',').map(str::trim).collect();
            let loop_hdr = if vars.len() == 2 && vars[0] == "_" {
                let cvar = to_clarity_value_name(vars[1]);
                local_map.insert(vars[1].to_string(), cvar.clone());
                format!("for each {} in {}", cvar, iter_expr)
            } else if vars.len() == 2 {
                let k = to_clarity_value_name(vars[0]);
                let v = to_clarity_value_name(vars[1]);
                local_map.insert(vars[0].to_string(), k.clone());
                local_map.insert(vars[1].to_string(), v.clone());
                format!("for each {}, {} in {}", k, v, iter_expr)
            } else {
                let k = to_clarity_value_name(vars[0]);
                local_map.insert(vars[0].to_string(), k.clone());
                format!("for each {} in {}", k, iter_expr)
            };
            let inner = self.translate_block(body, local_map, is_fallible, base_line);
            let mut out = format!("{} {{\n", loop_hdr);
            out.push_str(&indent_lines(&inner, 4));
            out.push_str("}\n");
            return Some(out);
        }

        // C-style `for i := 0; i < n; i++`
        let parts: Vec<&str> = header.split(';').map(str::trim).collect();
        if parts.len() == 3 {
            if let Some((raw_var, start_raw)) = parts[0].split_once(":=") {
                let raw_var = raw_var.trim();
                let cvar = to_clarity_value_name(raw_var);
                let start_c = self.translate_expr(start_raw.trim(), local_map);
                let (inclusive, end_raw) = if let Some((_, rhs)) = parts[1].split_once("<=") {
                    (true, rhs.trim())
                } else if let Some((_, rhs)) = parts[1].split_once('<') {
                    (false, rhs.trim())
                } else {
                    return None;
                };
                let end_c = self.translate_expr(end_raw, local_map);
                local_map.insert(raw_var.to_string(), cvar.clone());
                let inner = self.translate_block(body, local_map, is_fallible, base_line);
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

        // `for cond { ... }` -> `while cond { ... }`
        let cond = self.translate_expr(header, local_map);
        let inner = self.translate_block(body, local_map, is_fallible, base_line);
        let mut out = format!("while {} {{\n", cond);
        out.push_str(&indent_lines(&inner, 4));
        out.push_str("}\n");
        Some(out)
    }

    fn translate_switch(
        &mut self,
        s: &str,
        local_map: &mut HashMap<String, String>,
        is_fallible: bool,
        base_line: usize,
    ) -> Option<String> {
        let rest = s.strip_prefix("switch")?.trim_start();
        let lb = rest.find('{')?;
        let rb = find_matching_delim(rest, lb, b'{', b'}')?;
        let header_raw = rest[..lb].trim();
        let inner = &rest[lb + 1..rb];

        // 1. Go type switch: `switch v := x.(type) { case string: ... }`
        if header_raw.ends_with(".(type)") {
            let (bind_opt, target_raw) = if let Some((lhs, rhs)) = header_raw.split_once(":=") {
                let cv = to_clarity_value_name(lhs.trim());
                local_map.insert(lhs.trim().to_string(), cv.clone());
                (Some(cv), rhs.trim().trim_end_matches(".(type)").trim())
            } else {
                (None, header_raw.trim_end_matches(".(type)").trim())
            };
            let target = self.translate_expr(target_raw, local_map);
            let mut out = format!("match type of ({}) {{\n", target);
            let mut current_pat: Option<String> = None;
            let mut current_lines: Vec<String> = Vec::new();
            let flush = |pat: Option<String>,
                         lines: &mut Vec<String>,
                         out: &mut String,
                         this: &mut GoMigrator<'a>,
                         local_map: &mut HashMap<String, String>| {
                if let Some(p) = pat {
                    let body = this.translate_block(&lines.join("\n"), local_map, is_fallible, base_line);
                    out.push_str(&format_match_arm(&p, None, &body));
                }
                lines.clear();
            };
            for line in inner.lines() {
                let t = line.trim();
                if let Some(rest_case) = t.strip_prefix("case ")
                    && let Some((pat_raw, after_colon)) = rest_case.split_once(':')
                {
                    flush(current_pat.take(), &mut current_lines, &mut out, self, local_map);
                    let types: Vec<String> = split_top_level(pat_raw, ',', false)
                        .into_iter()
                        .map(|ty| map_go_type(ty.trim(), local_map))
                        .collect();
                    let pat = if let Some(ref b) = bind_opt {
                        format!("{} as {}", types.join(" or "), b)
                    } else {
                        types.join(" or ")
                    };
                    current_pat = Some(pat);
                    if !after_colon.trim().is_empty() {
                        current_lines.push(after_colon.trim().to_string());
                    }
                } else if let Some(after_colon) = t.strip_prefix("default:") {
                    flush(current_pat.take(), &mut current_lines, &mut out, self, local_map);
                    current_pat = Some("otherwise".to_string());
                    if !after_colon.trim().is_empty() {
                        current_lines.push(after_colon.trim().to_string());
                    }
                } else if !t.is_empty() {
                    current_lines.push(t.to_string());
                }
            }
            flush(current_pat.take(), &mut current_lines, &mut out, self, local_map);
            out.push_str("}\n");
            return Some(out);
        }

        // 2. Tagless Go `switch { case cond1: ... default: ... }` -> `if ... else if ... else ...`
        if header_raw.is_empty() {
            let mut arms: Vec<(Option<String>, Vec<String>)> = Vec::new();
            for line in inner.lines() {
                let t = line.trim();
                if let Some(rest_case) = t.strip_prefix("case ")
                    && let Some((cond_raw, after_colon)) = rest_case.split_once(':')
                {
                    let cond = self.translate_expr(cond_raw.trim(), local_map);
                    let mut body_lines = Vec::new();
                    if !after_colon.trim().is_empty() {
                        body_lines.push(after_colon.trim().to_string());
                    }
                    arms.push((Some(cond), body_lines));
                } else if let Some(after_colon) = t.strip_prefix("default:") {
                    let mut body_lines = Vec::new();
                    if !after_colon.trim().is_empty() {
                        body_lines.push(after_colon.trim().to_string());
                    }
                    arms.push((None, body_lines));
                } else if !t.is_empty()
                    && let Some((_, lines)) = arms.last_mut()
                {
                    lines.push(t.to_string());
                }
            }
            let mut out = String::new();
            for (idx, (cond_opt, lines)) in arms.into_iter().enumerate() {
                let body = self.translate_block(&lines.join("\n"), local_map, is_fallible, base_line);
                match cond_opt {
                    Some(cond) if idx == 0 => {
                        out.push_str(&format!("if {} {{\n", cond));
                        out.push_str(&indent_lines(&body, 4));
                        out.push('}');
                    }
                    Some(cond) => {
                        out.push_str(&format!(" otherwise if {} {{\n", cond));
                        out.push_str(&indent_lines(&body, 4));
                        out.push('}');
                    }
                    None => {
                        out.push_str(" otherwise {\n");
                        out.push_str(&indent_lines(&body, 4));
                        out.push('}');
                    }
                }
            }
            out.push('\n');
            return Some(out);
        }

        let scrutinee = self.translate_expr(header_raw, local_map);
        let mut out = format!("match {} {{\n", scrutinee);
        let mut current_pat: Option<String> = None;
        let mut current_lines: Vec<String> = Vec::new();

        let flush_arm = |pat: Option<String>,
                         lines: &mut Vec<String>,
                         out: &mut String,
                         this: &mut GoMigrator<'a>,
                         local_map: &mut HashMap<String, String>| {
            if let Some(p) = pat {
                let raw_body = lines.join("\n");
                let body = this.translate_block(&raw_body, local_map, is_fallible, base_line);
                out.push_str(&format_match_arm(&p, None, &body));
            }
            lines.clear();
        };

        for line in inner.lines() {
            let t = line.trim();
            if let Some(rest_case) = t.strip_prefix("case ")
                && let Some((pat_raw, after_colon)) = rest_case.split_once(':')
            {
                flush_arm(current_pat.take(), &mut current_lines, &mut out, self, local_map);
                let pats: Vec<String> = split_top_level(pat_raw, ',', false)
                    .into_iter()
                    .map(|p| self.translate_expr(p, local_map))
                    .collect();
                current_pat = Some(pats.join(" or "));
                if !after_colon.trim().is_empty() {
                    current_lines.push(after_colon.trim().to_string());
                }
            } else if let Some(after_colon) = t.strip_prefix("default:") {
                flush_arm(current_pat.take(), &mut current_lines, &mut out, self, local_map);
                current_pat = Some("otherwise".to_string());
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

    fn translate_select(
        &mut self,
        s: &str,
        local_map: &mut HashMap<String, String>,
        is_fallible: bool,
        base_line: usize,
    ) -> Option<String> {
        let rest = s.strip_prefix("select")?.trim_start();
        let lb = rest.find('{')?;
        let rb = find_matching_delim(rest, lb, b'{', b'}')?;
        let inner = &rest[lb + 1..rb];

        let mut out = String::from("wait for first {\n");
        let mut current_hdr: Option<String> = None;
        let mut current_lines: Vec<String> = Vec::new();
        let mut arm_map = local_map.clone();

        let flush = |hdr: Option<String>,
                     lines: &mut Vec<String>,
                     out: &mut String,
                     this: &mut GoMigrator<'a>,
                     amap: &mut HashMap<String, String>| {
            if let Some(h) = hdr {
                let body = this.translate_block(&lines.join("\n"), amap, is_fallible, base_line);
                out.push_str(&format_match_arm(&h, None, &body));
            }
            lines.clear();
        };

        for line in inner.lines() {
            let t = line.trim();
            if let Some(rest_case) = t.strip_prefix("case ")
                && let Some((op_raw, after_colon)) = rest_case.rsplit_once(':')
            {
                flush(current_hdr.take(), &mut current_lines, &mut out, self, &mut arm_map);
                arm_map = local_map.clone();
                let op = op_raw.trim();
                let hdr = if let Some((lhs, rhs)) = op.split_once(":=")
                    && let Some(ch_raw) = rhs.trim().strip_prefix("<-")
                {
                    let cv = to_clarity_value_name(lhs.trim());
                    arm_map.insert(lhs.trim().to_string(), cv.clone());
                    format!("{} from {}", cv, self.translate_expr(ch_raw.trim(), local_map))
                } else if let Some(ch_raw) = op.strip_prefix("<-") {
                    format!("receive from {}", self.translate_expr(ch_raw.trim(), local_map))
                } else {
                    self.translate_expr(op, local_map)
                };
                current_hdr = Some(hdr);
                if !after_colon.trim().is_empty() {
                    current_lines.push(after_colon.trim().to_string());
                }
            } else if let Some(after_colon) = t.strip_prefix("default:") {
                flush(current_hdr.take(), &mut current_lines, &mut out, self, &mut arm_map);
                arm_map = local_map.clone();
                current_hdr = Some("otherwise".to_string());
                if !after_colon.trim().is_empty() {
                    current_lines.push(after_colon.trim().to_string());
                }
            } else if !t.is_empty() {
                current_lines.push(t.to_string());
            }
        }
        flush(current_hdr.take(), &mut current_lines, &mut out, self, &mut arm_map);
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
        let s = raw.trim();
        if s.is_empty() {
            return String::new();
        }

        // Channel receive `<-ch` -> `receive from ch`
        if let Some(ch) = s.strip_prefix("<-") {
            return format!("receive from {}", self.translate_expr(ch.trim(), local_map));
        }

        // `make([]T, ...)` -> `[]`, `make(map[K]V)` -> `{}`, `make(chan T, ...)` -> `new channel`
        if let Some(rest) = s.strip_prefix("make(")
            && let Some(inner) = rest.strip_suffix(')')
        {
            let inner = inner.trim();
            if inner.starts_with("[]") {
                return "[]".to_string();
            }
            if inner.starts_with("map[") {
                return "{}".to_string();
            }
            if inner.starts_with("chan ") {
                return "new channel".to_string();
            }
        }

        // Map literal `map[K]V{"a": 1, "b": 2}` -> `{ "a": 1, "b": 2 }`
        if s.starts_with("map[")
            && let Some(lb) = s.find('{')
            && s.ends_with('}')
        {
            let inner = &s[lb + 1..s.len() - 1];
            let mut pairs = Vec::new();
            for pair in split_top_level(inner, ',', false) {
                let pair = pair.trim();
                if pair.is_empty() {
                    continue;
                }
                if let Some((k, v)) = pair.split_once(':') {
                    pairs.push(format!(
                        "{}: {}",
                        self.translate_expr(k.trim(), local_map),
                        self.translate_expr(v.trim(), local_map)
                    ));
                }
            }
            if pairs.is_empty() {
                return "{}".to_string();
            }
            return format!("{{ {} }}", pairs.join(", "));
        }

        // `fmt.Sprintf("order #%d: %s", id, name)` -> `"order #{id}: {name}"`
        if let Some(rest) = s.strip_prefix("fmt.Sprintf(")
            && let Some(inner) = rest.strip_suffix(')')
        {
            return translate_go_sprintf(inner, local_map, self);
        }

        // `len(x) == 0` -> `x is empty`, `len(x)` -> `x.length`
        if let Some(rest) = s.strip_prefix("len(") {
            if let Some(inner) = rest.strip_suffix(") == 0") {
                return format!("{} is empty", self.translate_expr(inner, local_map));
            }
            if let Some(inner) = rest
                .strip_suffix(") > 0")
                .or_else(|| rest.strip_suffix(") != 0"))
            {
                return format!("{} is not empty", self.translate_expr(inner, local_map));
            }
            if let Some(inner) = rest.strip_suffix(')') {
                return format!("{}.length", self.translate_expr(inner, local_map));
            }
        }

        // Slice literal `[]T{a, b, c}` -> `[a, b, c]`
        if s.starts_with("[]")
            && let Some(lb) = s.find('{')
            && s.ends_with('}')
        {
            let inner = &s[lb + 1..s.len() - 1];
            let elems: Vec<String> = split_top_level(inner, ',', false)
                .into_iter()
                .map(str::trim)
                .filter(|e| !e.is_empty())
                .map(|e| self.translate_expr(e, local_map))
                .collect();
            return format!("[{}]", elems.join(", "));
        }

        // Anonymous Go function literal `func(x int64) int64 { return x * 2 }`
        // -> `with (x: Integer) returns x * 2` or `with (x: Integer) { ... }`
        if let Some(after_fn) = s.strip_prefix("func")
            && after_fn.trim_start().starts_with('(')
        {
            let trimmed_fn = after_fn.trim_start();
            if let Some(rp) = find_matching_delim(trimmed_fn, 0, b'(', b')')
                && let Some(lb_rel) = trimmed_fn[rp + 1..].find('{')
                && let Some(rb) = find_matching_delim(trimmed_fn, rp + 1 + lb_rel, b'{', b'}')
                && rb + 1 == trimmed_fn.len()
            {
                let params_raw = &trimmed_fn[1..rp];
                let ret_sig = trimmed_fn[rp + 1..rp + 1 + lb_rel].trim();
                let body_raw = trimmed_fn[rp + 1 + lb_rel + 1..rb].trim();
                let mut closure_map = local_map.clone();
                let mut params = Vec::new();
                for (pname, pty) in parse_go_params(params_raw, local_map) {
                    let cname = to_clarity_value_name(&pname);
                    closure_map.insert(pname, cname.clone());
                    params.push(format!("{}: {}", cname, pty));
                }
                let header = format!("with ({})", params.join(", "));
                if body_raw.is_empty() {
                    return format!("{} {{}}", header);
                }
                if !body_raw.contains('\n') && !body_raw.contains(';') {
                    if let Some(ret_expr) = body_raw.strip_prefix("return ") {
                        return format!(
                            "{} returns {}",
                            header,
                            self.translate_expr(ret_expr.trim(), &closure_map)
                        );
                    }
                    if !ret_sig.is_empty() && find_plain_assignment(body_raw).is_none() {
                        return format!(
                            "{} returns {}",
                            header,
                            self.translate_expr(body_raw, &closure_map)
                        );
                    }
                }
                let stmts = split_block_statements(body_raw);
                let mut rendered = Vec::new();
                for st in stmts {
                    let st = st.trim();
                    if st.is_empty() {
                        continue;
                    }
                    if let Some(ret) = st.strip_prefix("return ") {
                        rendered.push(format!(
                            "return {}",
                            self.translate_expr(ret.trim(), &closure_map)
                        ));
                    } else if let Some((lhs, rhs)) = st.split_once(":=") {
                        let cvar = to_clarity_value_name(lhs.trim());
                        closure_map.insert(lhs.trim().to_string(), cvar.clone());
                        rendered.push(format!(
                            "let {} = {}",
                            cvar,
                            self.translate_expr(rhs.trim(), &closure_map)
                        ));
                    } else if let Some(eq_pos) = find_plain_assignment(st) {
                        let lhs = self.translate_expr(st[..eq_pos].trim(), &closure_map);
                        let rhs = self.translate_expr(st[eq_pos + 1..].trim(), &closure_map);
                        rendered.push(format_assignment_stmt(&lhs, &rhs));
                    } else {
                        rendered.push(self.translate_expr(st, &closure_map));
                    }
                }
                if rendered.len() == 1
                    && let Some(ret_expr) = rendered[0].strip_prefix("return ")
                    && !ret_expr.contains('\n')
                {
                    return format!("{} returns {}", header, ret_expr);
                }
                return format!("{} {{\n{}\n}}", header, rendered.join("\n"));
            }
        }

        // Calls containing inline Go function callbacks (`slices.SortFunc(xs, func(...) { ... })`,
        // `stream.Pipe(tap(func(...) { ... }))`)
        if (s.contains("func(") || s.contains("func (")) && s.ends_with(')') {
            if let Some(lp) = find_call_open_paren(s) {
                let callee_raw = s[..lp].trim();
                let args_inner = &s[lp + 1..s.len() - 1];
                if !callee_raw.is_empty() {
                    let callee = self.translate_sub_expr(callee_raw, local_map);
                    let args: Vec<String> = split_top_level(args_inner, ',', false)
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
        }

        // Struct literal `LineItem{Title: "Coffee", Cents: 1800}` -> `Line Item { ... }`
        if let Some(lb) = s.find('{')
            && s.ends_with('}')
        {
            let type_part = s[..lb].trim().trim_start_matches('&');
            if !type_part.is_empty()
                && type_part
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || c == '_')
            {
                let clarity_ty = local_map
                    .get(type_part)
                    .cloned()
                    .unwrap_or_else(|| to_clarity_type_name(type_part));
                let inner = &s[lb + 1..s.len() - 1];
                let mut fields: Vec<(Option<String>, String)> = Vec::new();
                for pair in split_top_level(inner, ',', false) {
                    let pair = pair.trim();
                    if pair.is_empty() {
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
                // Fold Go copy-update structs (`Lease{JobID: lease.JobID, WorkerID: lease.WorkerID, ...}`)
                // into Clarity `lease with { ... }` when >=2 fields copy identically from the same base.
                if let Some((base_name, changed_fields)) = detect_go_copy_update(&fields) {
                    return format_record_literal(&format!("{} with", base_name), &changed_fields);
                }
                return format_record_literal(&clarity_ty, &fields);
            }
        }

        let rewritten = rewrite_common_expr(s, local_map, false);
        simplify_clarity_idioms(&rewrite_go_inline_len(&rewritten))
    }
}

fn detect_go_copy_update(
    fields: &[(Option<String>, String)],
) -> Option<(String, Vec<(Option<String>, String)>)> {
    let mut base_counts: HashMap<String, usize> = HashMap::new();
    for (k_opt, v) in fields {
        let Some(k) = k_opt else {
            continue;
        };
        if let Some((base, member)) = v.rsplit_once('.')
            && member == k
            && !base.is_empty()
            && !base.contains(' ')
        {
            *base_counts.entry(base.to_string()).or_insert(0) += 1;
        }
    }
    let (best_base, count) = base_counts.into_iter().max_by_key(|(_, c)| *c)?;
    if count < 2 {
        return None;
    }
    let changed: Vec<(Option<String>, String)> = fields
        .iter()
        .filter(|(k_opt, v)| {
            !k_opt
                .as_deref()
                .is_some_and(|k| v == &format!("{}.{}", best_base, k))
        })
        .cloned()
        .collect();
    if changed.is_empty() {
        return None;
    }
    Some((best_base, changed))
}

fn rewrite_go_inline_len(s: &str) -> String {
    let mut out = s.to_string();
    let mut search_from = 0usize;
    while let Some(rel) = out[search_from..].find("len(") {
        let pos = search_from + rel;
        let prev_is_ident = pos > 0
            && out.as_bytes()[pos - 1]
                .is_ascii_alphanumeric()
            || (pos > 0 && out.as_bytes()[pos - 1] == b'_');
        if prev_is_ident {
            search_from = pos + 4;
            continue;
        }
        if let Some(close) = find_matching_delim(&out, pos + 3, b'(', b')') {
            let inner = out[pos + 4..close].trim().to_string();
            let replacement = if inner.contains(' ') {
                format!("({}).length", inner)
            } else {
                format!("{}.length", inner)
            };
            out.replace_range(pos..=close, &replacement);
            search_from = pos + replacement.len();
        } else {
            break;
        }
    }
    out
}

fn unwrap_go_error_expr(
    err_part: &str,
    local_map: &HashMap<String, String>,
    migrator: &GoMigrator<'_>,
) -> String {
    if let Some(rest) = err_part.strip_prefix("errors.New(")
        && let Some(inner) = rest.strip_suffix(')')
    {
        return migrator.translate_expr(inner.trim(), local_map);
    }
    if let Some(rest) = err_part.strip_prefix("fmt.Errorf(")
        && let Some(inner) = rest.strip_suffix(')')
    {
        return translate_go_sprintf(inner.trim(), local_map, migrator);
    }
    migrator.translate_expr(err_part, local_map)
}

fn translate_go_sprintf(
    inner: &str,
    local_map: &HashMap<String, String>,
    migrator: &GoMigrator<'_>,
) -> String {
    let args = split_top_level(inner, ',', false);
    if args.is_empty() {
        return "\"\"".to_string();
    }
    let fmt_lit = args[0].trim();
    if args.len() == 1 {
        return migrator.translate_expr(fmt_lit, local_map);
    }
    if fmt_lit.starts_with('"') && fmt_lit.ends_with('"') {
        let mut body = fmt_lit[1..fmt_lit.len() - 1]
            .replace('{', "{{")
            .replace('}', "}}");
        for arg in &args[1..] {
            let expr = migrator.translate_expr(arg.trim(), local_map);
            let leftmost = ["%s", "%d", "%v", "%f", "%t", "%q", "%w", "%+v", "%#v"]
                .iter()
                .filter_map(|verb| body.find(verb).map(|pos| (pos, verb.len())))
                .min_by_key(|(pos, _)| *pos);
            if let Some((pos, len)) = leftmost {
                body.replace_range(pos..pos + len, &format!("{{{}}}", expr));
            } else {
                break;
            }
        }
        return format!("\"{}\"", body);
    }
    migrator.translate_expr(inner, local_map)
}

fn is_go_err_return_check(stmt: &str, err_var: &str) -> bool {
    let compact: String = stmt.chars().filter(|c| !c.is_whitespace()).collect();
    compact.starts_with(&format!("if{}!=nil{{return", err_var))
        && compact.ends_with(&format!("{}}}", err_var))
}

fn extract_go_err_block<'a>(stmt: &'a str, err_var: &str) -> Option<&'a str> {
    let rest = stmt.strip_prefix("if")?.trim_start();
    let lb = rest.find('{')?;
    let cond: String = rest[..lb].chars().filter(|c| !c.is_whitespace()).collect();
    if cond != format!("{}!=nil", err_var) {
        return None;
    }
    let rb = find_matching_delim(rest, lb, b'{', b'}')?;
    Some(&rest[lb + 1..rb])
}

fn parse_go_params(params_raw: &str, ident_map: &HashMap<String, String>) -> Vec<(String, String)> {
    let raw_parts: Vec<&str> = split_top_level(params_raw, ',', false)
        .into_iter()
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .collect();

    // Go allows grouped types: `a, b int, s string`
    let mut parsed: Vec<(String, Option<String>)> = Vec::new();
    for part in raw_parts {
        let mut ws = part.split_whitespace();
        let Some(name) = ws.next() else {
            continue;
        };
        let rest: String = ws.collect::<Vec<_>>().join(" ");
        if rest.is_empty() {
            parsed.push((name.to_string(), None));
        } else {
            parsed.push((name.to_string(), Some(map_go_type(&rest, ident_map))));
        }
    }

    // Back-propagate grouped types from right to left
    let mut last_ty = "Text".to_string();
    for (_, ty_opt) in parsed.iter_mut().rev() {
        match ty_opt {
            Some(t) => last_ty = t.clone(),
            None => *ty_opt = Some(last_ty.clone()),
        }
    }

    parsed
        .into_iter()
        .map(|(n, ty)| (n, ty.unwrap_or_else(|| "Text".to_string())))
        .collect()
}

fn map_go_return_type(raw: &str, ident_map: &HashMap<String, String>) -> (String, bool) {
    let t = raw.trim();
    if t.is_empty() {
        return (String::new(), false);
    }
    if t.starts_with('(') && t.ends_with(')') {
        let raw_parts: Vec<&str> = split_top_level(&t[1..t.len() - 1], ',', false)
            .into_iter()
            .map(str::trim)
            .filter(|p| !p.is_empty())
            .collect();
        // Extract type from optional named returns like `(total int64, err error)`
        let types: Vec<&str> = raw_parts
            .iter()
            .map(|p| {
                if p.starts_with("map[") || p.starts_with("func(") || p.starts_with("chan ") || p.starts_with("<-chan ") {
                    *p
                } else {
                    let ws: Vec<&str> = p.split_whitespace().collect();
                    if ws.len() >= 2 && !ws[0].starts_with('[') && !ws[0].starts_with('*') {
                        ws[ws.len() - 1]
                    } else {
                        *p
                    }
                }
            })
            .collect();
        if types.len() >= 2 && *types.last().unwrap() == "error" {
            let ok_parts: Vec<String> = types[..types.len() - 1]
                .iter()
                .map(|ty| map_go_type(ty, ident_map))
                .collect();
            let ok_ty = if ok_parts.len() == 1 {
                ok_parts[0].clone()
            } else {
                format!("({})", ok_parts.join(", "))
            };
            return (format!(" returns {} or error Text", ok_ty), true);
        }
        if types.len() >= 2 {
            let mapped: Vec<String> = types.iter().map(|ty| map_go_type(ty, ident_map)).collect();
            return (format!(" returns ({})", mapped.join(", ")), false);
        }
        if types.len() == 1 {
            return (format!(" returns {}", map_go_type(types[0], ident_map)), false);
        }
    }
    if t == "error" {
        return (" returns Nothing or error Text".to_string(), true);
    }
    (format!(" returns {}", map_go_type(t, ident_map)), false)
}

pub fn map_go_type(raw: &str, ident_map: &HashMap<String, String>) -> String {
    let t = raw.trim();
    if let Some(elem) = t.strip_prefix("...") {
        return format_list_type(&map_go_type(elem, ident_map));
    }
    if let Some(elem) = t.strip_prefix("[]") {
        return format_list_type(&map_go_type(elem, ident_map));
    }
    // Fixed-size array `[N]T` -> `List of T`
    if t.starts_with('[')
        && let Some(rb) = t.find(']')
        && rb > 1
    {
        return format_list_type(&map_go_type(&t[rb + 1..], ident_map));
    }
    // Channel types: `chan T`, `<-chan T`, `chan<- T`
    if let Some(elem) = t
        .strip_prefix("<-chan ")
        .or_else(|| t.strip_prefix("chan<- "))
        .or_else(|| t.strip_prefix("chan "))
    {
        return format_generic_type_usage("Channel", &[map_go_type(elem, ident_map)]);
    }
    // Function type `func(A, B) C` -> `function(A, B) returns C`
    if let Some(after_fn) = t.strip_prefix("func(")
        && let Some(rp) = find_matching_delim(t, 4, b'(', b')')
    {
        let _ = after_fn;
        let params: Vec<String> = parse_go_params(&t[5..rp], ident_map)
            .into_iter()
            .map(|(_, ty)| ty)
            .collect();
        let ret = t[rp + 1..].trim();
        if ret.is_empty() {
            return format!("function({})", params.join(", "));
        }
        let (ret_clause, _) = map_go_return_type(ret, ident_map);
        return format!("function({}){}", params.join(", "), ret_clause);
    }
    if let Some(rest) = t.strip_prefix("map[")
        && let Some(rb) = rest.find(']')
    {
        let k = &rest[..rb];
        let v = &rest[rb + 1..];
        return format!(
            "Map of {} to {}",
            map_go_type(k, ident_map),
            map_go_type(v, ident_map)
        );
    }
    if let Some(inner) = t.strip_prefix('*') {
        return format_optional_type(&map_go_type(inner, ident_map));
    }

    match t {
        "string" => "Text".to_string(),
        "bool" => "Boolean".to_string(),
        "int" | "int8" | "int16" | "int32" | "int64" | "uint" | "uint8" | "uint16" | "uint32"
        | "uint64" | "uintptr" | "byte" | "rune" => "Integer".to_string(),
        "float32" | "float64" => "Float".to_string(),
        "error" => "Text".to_string(),
        "any" | "interface{}" => "Any".to_string(),
        other => {
            if let Some(mapped) = ident_map.get(other) {
                mapped.clone()
            } else if let Some(lb) = other.find('[')
                && other.ends_with(']')
            {
                let base_raw = other[..lb].trim();
                let base = ident_map
                    .get(base_raw)
                    .cloned()
                    .unwrap_or_else(|| to_clarity_type_name(base_raw));
                let inner = &other[lb + 1..other.len() - 1];
                let args: Vec<String> = split_top_level(inner, ',', true)
                    .into_iter()
                    .map(str::trim)
                    .filter(|a| !a.is_empty())
                    .map(|a| map_go_type(a, ident_map))
                    .collect();
                format_generic_type_usage(&base, &args)
            } else {
                to_clarity_type_name(other)
            }
        }
    }
}

fn default_value_for_clarity_type(ty: &str) -> &'static str {
    match ty {
        "Int" | "Integer" => "0",
        "Float" => "0.0",
        "Bool" | "Boolean" => "false",
        "Text" => "\"\"",
        t if t.ends_with("[]") || t.starts_with("List of ") => "[]",
        t if t.starts_with("Map<") || t.starts_with("Map of ") => "{}",
        t if t.ends_with('?') || t.starts_with("optional ") => "none",
        _ => "none",
    }
}

fn is_go_exported(name: &str) -> bool {
    name.chars().next().is_some_and(|c| c.is_ascii_uppercase())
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

fn next_line_end(s: &str) -> usize {
    s.find('\n').map(|i| i + 1).unwrap_or(s.len())
}

fn find_go_top_decl_end(s: &str) -> usize {
    let first_nl = s.find('\n').unwrap_or(s.len());
    if let Some(lp) = s[..first_nl].find('(')
        && let Some(rp) = find_matching_delim(s, lp, b'(', b')')
    {
        return rp + 1;
    }
    next_line_end(s)
}

fn truncate_snippet(s: &str) -> String {
    let one_line = s.replace('\n', " ");
    if one_line.len() > 80 {
        format!("{}...", &one_line[..80])
    } else {
        one_line
    }
}
