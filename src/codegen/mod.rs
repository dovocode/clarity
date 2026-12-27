pub mod go;
pub mod rust;
pub mod typescript;

use std::collections::BTreeMap;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use crate::ast::Target;
use crate::diagnostics::Span;
use crate::types::{CheckedPattern, CheckedProgram, CheckedStmt, CheckedStmtKind};

#[derive(Debug, Clone)]
pub struct GeneratedFile {
    pub relative_path: PathBuf,
    pub content: String,
    /// Optional 1-based generated line -> original Clarity source Span.
    pub line_spans: BTreeMap<usize, Span>,
}

impl GeneratedFile {
    pub fn plain(relative_path: PathBuf, content: String) -> Self {
        Self {
            relative_path,
            content,
            line_spans: BTreeMap::new(),
        }
    }

    pub fn lookup_span(&self, gen_line: usize) -> Option<Span> {
        self.line_spans
            .range(..=gen_line)
            .next_back()
            .map(|(_, s)| *s)
            .or_else(|| self.line_spans.values().next().copied())
    }
}

#[derive(Debug, Clone)]
pub struct GeneratedProject {
    pub target: Target,
    pub files: Vec<GeneratedFile>,
}

impl GeneratedProject {
    pub fn write_to_dir(&self, dir: &Path) -> io::Result<()> {
        fs::create_dir_all(dir)?;
        for file in &self.files {
            let full = dir.join(&file.relative_path);
            if let Some(parent) = full.parent() {
                fs::create_dir_all(parent)?;
            }
            fs::write(full, &file.content)?;
        }
        Ok(())
    }

    /// Writes only files whose contents differ from disk, returning the list of relative paths written.
    pub fn write_to_dir_incremental(&self, dir: &Path) -> io::Result<Vec<PathBuf>> {
        fs::create_dir_all(dir)?;
        let mut changed = Vec::new();
        for file in &self.files {
            let full = dir.join(&file.relative_path);
            let unchanged = fs::read_to_string(&full)
                .map(|existing| existing == file.content)
                .unwrap_or(false);
            if !unchanged {
                if let Some(parent) = full.parent() {
                    fs::create_dir_all(parent)?;
                }
                fs::write(full, &file.content)?;
                changed.push(file.relative_path.clone());
            }
        }
        Ok(changed)
    }

    pub fn find_file(&self, rel: &Path) -> Option<&GeneratedFile> {
        let norm = rel.to_string_lossy().replace('\\', "/");
        let norm_trimmed = norm.trim_start_matches("./");
        self.files.iter().find(|f| {
            let fp = f.relative_path.to_string_lossy().replace('\\', "/");
            fp == norm_trimmed || norm_trimmed.ends_with(&format!("/{}", fp))
        })
    }
}

pub fn generate_for_target(program: &CheckedProgram, target: Target) -> GeneratedProject {
    match target {
        Target::TypeScript => typescript::generate(program),
        Target::Go => go::generate(program),
        Target::Rust => rust::generate(program),
    }
}

pub fn to_pascal_case(input: &str) -> String {
    let mut out = String::new();
    for part in input.split('_') {
        if part.is_empty() {
            continue;
        }
        let mut chars = part.chars();
        if let Some(first) = chars.next() {
            out.push(first.to_ascii_uppercase());
            out.extend(chars);
        }
    }
    if out.is_empty() {
        "ClarityItem".to_string()
    } else {
        out
    }
}

/// Converts snake_case word lists (e.g. `lookup_order_text`, `total_cents`) into idiomatic
/// `camelCase` (`lookupOrderText`, `totalCents`) while preserving leading `_` and single-word
/// host identifiers verbatim.
pub fn to_camel_case(input: &str) -> String {
    let leading_underscores = input.bytes().take_while(|&b| b == b'_').count();
    let rest = &input[leading_underscores..];
    if !rest.contains('_') {
        return input.to_string();
    }
    let mut out = String::with_capacity(input.len());
    for _ in 0..leading_underscores {
        out.push('_');
    }
    let mut first_part = true;
    for part in rest.split('_') {
        if part.is_empty() {
            continue;
        }
        if first_part {
            out.push_str(part);
            first_part = false;
        } else {
            let mut chars = part.chars();
            if let Some(c) = chars.next() {
                out.push(c.to_ascii_uppercase());
                out.extend(chars);
            }
        }
    }
    if out.is_empty() {
        input.to_string()
    } else {
        out
    }
}

/// Converts `camelCase` / `PascalCase` / mixed identifiers (e.g. `totalCents`, `HTTPServer`,
/// `applyDiscount`) into idiomatic Rust `snake_case` (`total_cents`, `http_server`, `apply_discount`)
/// while preserving leading underscores and already-`snake_case` names.
pub fn to_snake_case(input: &str) -> String {
    if input.is_empty() || input == "_" {
        return input.to_string();
    }
    let leading_underscores = input.bytes().take_while(|&b| b == b'_').count();
    let rest = &input[leading_underscores..];
    if rest.is_empty() {
        return input.to_string();
    }
    let chars: Vec<char> = rest.chars().collect();
    let mut out = String::with_capacity(input.len() + 4);
    for _ in 0..leading_underscores {
        out.push('_');
    }
    for i in 0..chars.len() {
        let ch = chars[i];
        if ch.is_ascii_uppercase() {
            if i > 0 {
                let prev = chars[i - 1];
                let next_is_lower = chars.get(i + 1).is_some_and(|c| c.is_ascii_lowercase());
                if prev != '_'
                    && (prev.is_ascii_lowercase()
                        || prev.is_ascii_digit()
                        || (prev.is_ascii_uppercase() && next_is_lower))
                {
                    out.push('_');
                }
            }
            out.push(ch.to_ascii_lowercase());
        } else {
            out.push(ch);
        }
    }
    out
}

pub fn escape_string_literal(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 || c == '\x7f' => {
                out.push_str(&format!("\\x{:02x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

pub fn format_float(v: f64) -> String {
    let s = format!("{}", v);
    if s.contains('.') || s.contains('e') || s.contains('E') {
        s
    } else {
        format!("{}.0", s)
    }
}

/// Flattens nested `CheckedPattern::Or` patterns into a list of `Or`-free patterns so all three
/// codegen backends can emit simple linear nested checks without duplicating `Or` handling.
pub fn expand_or_patterns(pat: &CheckedPattern) -> Vec<CheckedPattern> {
    match pat {
        CheckedPattern::Or(alts) => alts.iter().flat_map(expand_or_patterns).collect(),
        CheckedPattern::Ok(inner) => expand_or_patterns(inner)
            .into_iter()
            .map(|p| CheckedPattern::Ok(Box::new(p)))
            .collect(),
        CheckedPattern::Error(inner) => expand_or_patterns(inner)
            .into_iter()
            .map(|p| CheckedPattern::Error(Box::new(p)))
            .collect(),
        CheckedPattern::Some(inner) => expand_or_patterns(inner)
            .into_iter()
            .map(|p| CheckedPattern::Some(Box::new(p)))
            .collect(),
        CheckedPattern::Variant {
            module_id,
            choice_name,
            variant_name,
            fields,
        } => {
            let mut acc: Vec<Vec<(String, crate::types::Type, CheckedPattern)>> = vec![vec![]];
            for (fname, fty, fpat) in fields {
                let expanded = expand_or_patterns(fpat);
                let mut next = Vec::new();
                for prefix in &acc {
                    for ep in &expanded {
                        let mut row = prefix.clone();
                        row.push((fname.clone(), fty.clone(), ep.clone()));
                        next.push(row);
                    }
                }
                acc = next;
            }
            acc.into_iter()
                .map(|fs| CheckedPattern::Variant {
                    module_id: *module_id,
                    choice_name: choice_name.clone(),
                    variant_name: variant_name.clone(),
                    fields: fs,
                })
                .collect()
        }
        CheckedPattern::Record {
            module_id,
            record_name,
            fields,
        } => {
            let mut acc: Vec<Vec<(String, crate::types::Type, CheckedPattern)>> = vec![vec![]];
            for (fname, fty, fpat) in fields {
                let expanded = expand_or_patterns(fpat);
                let mut next = Vec::new();
                for prefix in &acc {
                    for ep in &expanded {
                        let mut row = prefix.clone();
                        row.push((fname.clone(), fty.clone(), ep.clone()));
                        next.push(row);
                    }
                }
                acc = next;
            }
            acc.into_iter()
                .map(|fs| CheckedPattern::Record {
                    module_id: *module_id,
                    record_name: record_name.clone(),
                    fields: fs,
                })
                .collect()
        }
        CheckedPattern::List {
            elem_ty,
            elements,
            rest,
        } => {
            let mut acc: Vec<Vec<CheckedPattern>> = vec![vec![]];
            for el in elements {
                let expanded = expand_or_patterns(el);
                let mut next = Vec::new();
                for prefix in &acc {
                    for ep in &expanded {
                        let mut row = prefix.clone();
                        row.push(ep.clone());
                        next.push(row);
                    }
                }
                acc = next;
            }
            acc.into_iter()
                .map(|els| CheckedPattern::List {
                    elem_ty: elem_ty.clone(),
                    elements: els,
                    rest: rest.clone(),
                })
                .collect()
        }
        other => vec![other.clone()],
    }
}

pub fn stmts_always_return(stmts: &[CheckedStmt]) -> bool {
    stmts.iter().any(|s| match &s.kind {
        CheckedStmtKind::Return(_) | CheckedStmtKind::Throw(_) => true,
        CheckedStmtKind::If {
            then_stmts,
            else_stmts: Some(es),
            ..
        } => stmts_always_return(then_stmts) && stmts_always_return(es),
        CheckedStmtKind::Match { arms, .. } => {
            !arms.is_empty() && arms.iter().all(|a| stmts_always_return(&a.body))
        }
        CheckedStmtKind::LetMatch { match_stmt, .. } => {
            stmts_always_return(std::slice::from_ref(match_stmt.as_ref()))
        }
        _ => false,
    })
}

/// Collects all capability names handled by at least one `handle { ... } { ... }`
/// expression anywhere in the checked program.
pub fn program_handled_caps(program: &CheckedProgram) -> std::collections::BTreeSet<String> {
    let mut out = std::collections::BTreeSet::new();
    for m in &program.modules {
        for f in &m.functions {
            match &f.body {
                crate::types::CheckedFunctionBody::Portable(stmts) => {
                    collect_handled_caps_in_stmts(stmts, &mut out);
                }
                crate::types::CheckedFunctionBody::TargetSpecific(map) => {
                    for stmts in map.values() {
                        collect_handled_caps_in_stmts(stmts, &mut out);
                    }
                }
            }
        }
    }
    out
}

fn collect_handled_caps_in_stmts(
    stmts: &[CheckedStmt],
    out: &mut std::collections::BTreeSet<String>,
) {
    for s in stmts {
        match &s.kind {
            CheckedStmtKind::Let { value, .. }
            | CheckedStmtKind::Set { value, .. }
            | CheckedStmtKind::Discard(value)
            | CheckedStmtKind::Consume(value)
            | CheckedStmtKind::Expr(value)
            | CheckedStmtKind::Throw(value)
            | CheckedStmtKind::Always(value)
            | CheckedStmtKind::Prove(value) => collect_handled_caps_in_expr(value, out),
            CheckedStmtKind::Return(Some(e)) => collect_handled_caps_in_expr(e, out),
            CheckedStmtKind::If {
                condition,
                then_stmts,
                else_stmts,
            } => {
                collect_handled_caps_in_expr(condition, out);
                collect_handled_caps_in_stmts(then_stmts, out);
                if let Some(es) = else_stmts {
                    collect_handled_caps_in_stmts(es, out);
                }
            }
            CheckedStmtKind::While {
                condition, body, ..
            } => {
                collect_handled_caps_in_expr(condition, out);
                collect_handled_caps_in_stmts(body, out);
            }
            CheckedStmtKind::ForEachList { list, body, .. } => {
                collect_handled_caps_in_expr(list, out);
                collect_handled_caps_in_stmts(body, out);
            }
            CheckedStmtKind::ForRange {
                start, end, body, ..
            } => {
                collect_handled_caps_in_expr(start, out);
                collect_handled_caps_in_expr(end, out);
                collect_handled_caps_in_stmts(body, out);
            }
            CheckedStmtKind::Match { subject, arms } => {
                collect_handled_caps_in_expr(subject, out);
                for a in arms {
                    collect_handled_caps_in_stmts(&a.body, out);
                }
            }
            CheckedStmtKind::Provide { bindings, body, .. } => {
                for b in bindings {
                    for h in &b.handlers {
                        collect_handled_caps_in_stmts(&h.body, out);
                    }
                }
                collect_handled_caps_in_stmts(body, out);
            }
            _ => {}
        }
    }
}

fn collect_handled_caps_in_expr(
    expr: &crate::types::CheckedExpr,
    out: &mut std::collections::BTreeSet<String>,
) {
    use crate::types::CheckedExprKind;
    match &expr.kind {
        CheckedExprKind::Handle {
            capabilities,
            bindings,
            body,
        } => {
            for c in capabilities {
                out.insert(c.clone());
            }
            for b in bindings {
                for h in &b.handlers {
                    collect_handled_caps_in_stmts(&h.body, out);
                }
            }
            collect_handled_caps_in_stmts(body, out);
        }
        CheckedExprKind::Resume(arg)
        | CheckedExprKind::Unary { expr: arg, .. }
        | CheckedExprKind::LengthOf(arg)
        | CheckedExprKind::Await(arg) => collect_handled_caps_in_expr(arg, out),
        CheckedExprKind::Binary { left, right, .. } => {
            collect_handled_caps_in_expr(left, out);
            collect_handled_caps_in_expr(right, out);
        }
        CheckedExprKind::Call { args, .. } | CheckedExprKind::CapabilityCall { args, .. } => {
            for a in args {
                collect_handled_caps_in_expr(a, out);
            }
        }
        CheckedExprKind::IfExpr {
            condition,
            then_expr,
            else_expr,
        } => {
            collect_handled_caps_in_expr(condition, out);
            collect_handled_caps_in_expr(then_expr, out);
            collect_handled_caps_in_expr(else_expr, out);
        }
        CheckedExprKind::InterpolatedString(parts) => {
            for p in parts {
                if let crate::types::CheckedStringPart::Expr(e) = p {
                    collect_handled_caps_in_expr(e, out);
                }
            }
        }
        _ => {}
    }
}

/// Returns true if `expr` invokes a capability operation in `handled_caps` or
/// calls a module function that uses any capability in `handled_caps`.
pub fn expr_needs_cps(
    program: &CheckedProgram,
    expr: &crate::types::CheckedExpr,
    handled_caps: &std::collections::BTreeSet<String>,
) -> bool {
    use crate::types::{CallTarget, CheckedExprKind};
    match &expr.kind {
        CheckedExprKind::CapabilityCall {
            capability, args, ..
        } => {
            handled_caps.contains(capability)
                || args.iter().any(|a| expr_needs_cps(program, a, handled_caps))
        }
        CheckedExprKind::Call { callee, args } => {
            let callee_cps = match callee {
                CallTarget::ModuleFunc { module_id, name } => program.modules[*module_id]
                    .functions
                    .iter()
                    .find(|f| f.name == *name)
                    .map(|f| f.runtime_caps.iter().any(|(c, _)| handled_caps.contains(c)))
                    .unwrap_or(false),
                _ => false,
            };
            callee_cps || args.iter().any(|a| expr_needs_cps(program, a, handled_caps))
        }
        CheckedExprKind::Binary { left, right, .. } => {
            expr_needs_cps(program, left, handled_caps)
                || expr_needs_cps(program, right, handled_caps)
        }
        CheckedExprKind::Unary { expr: e, .. }
        | CheckedExprKind::LengthOf(e)
        | CheckedExprKind::FieldAccess { target: e, .. } => {
            expr_needs_cps(program, e, handled_caps)
        }
        CheckedExprKind::IfExpr {
            condition,
            then_expr,
            else_expr,
        } => {
            expr_needs_cps(program, condition, handled_caps)
                || expr_needs_cps(program, then_expr, handled_caps)
                || expr_needs_cps(program, else_expr, handled_caps)
        }
        CheckedExprKind::InterpolatedString(parts) => parts.iter().any(|p| match p {
            crate::types::CheckedStringPart::Expr(e) => expr_needs_cps(program, e, handled_caps),
            crate::types::CheckedStringPart::Literal(_) => false,
        }),
        _ => false,
    }
}
