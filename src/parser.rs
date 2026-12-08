use crate::ast::*;
use crate::diagnostics::{Diagnostic, FileId, Span};
use crate::lexer::{Token, TokenKind};

pub fn parse(
    file: FileId,
    default_module_name: &str,
    tokens: Vec<Token>,
) -> Result<Module, Vec<Diagnostic>> {
    let mut parser = Parser {
        file,
        tokens,
        pos: 0,
        allow_struct_lit: true,
        expr_stop_words: Vec::new(),
        diagnostics: Vec::new(),
    };
    let module = parser.parse_module(default_module_name);
    if parser.diagnostics.is_empty() {
        Ok(module)
    } else {
        Err(parser.diagnostics)
    }
}

type FieldInit = (String, Expr, Span);
type PatternFieldInit = (String, Pattern, Span);
type PhraseSlots = Vec<Vec<String>>;
type MethodPhraseCall = (String, Option<PhraseSlots>, Vec<CallArg>);

struct Parser {
    file: FileId,
    tokens: Vec<Token>,
    pos: usize,
    allow_struct_lit: bool,
    /// Contextual statement delimiter words that terminate a spaced identifier/expression
    /// unless immediately followed by `(` (for a phrase call like `parse whole from (raw)`).
    expr_stop_words: Vec<&'static str>,
    diagnostics: Vec<Diagnostic>,
}

const TRAILING_PREPOSITIONS: &[&str] = &[
    "of", "for", "from", "to", "by", "at", "with", "in", "on", "into",
];

fn canonicalize_words(words: &[String]) -> String {
    if words.len() == 1 {
        words[0].clone()
    } else {
        words.join("_")
    }
}

fn canonicalize_phrase_head(words: &[String], has_params: bool) -> String {
    if has_params
        && words.len() > 1
        && let Some(last) = words.last()
        && TRAILING_PREPOSITIONS.contains(&last.as_str())
    {
        return canonicalize_words(&words[..words.len() - 1]);
    }
    canonicalize_words(words)
}

impl Parser {
    fn peek(&self) -> &Token {
        self.tokens
            .get(self.pos)
            .unwrap_or_else(|| self.tokens.last().expect("token stream has EOF"))
    }

    fn peek_n(&self, n: usize) -> &Token {
        self.tokens
            .get(self.pos + n)
            .unwrap_or_else(|| self.tokens.last().expect("token stream has EOF"))
    }

    fn prev_span(&self) -> Span {
        if self.pos > 0 {
            self.tokens[self.pos - 1].span
        } else {
            Span::new(self.file, 0, 0)
        }
    }

    fn advance(&mut self) -> Token {
        let tok = self.peek().clone();
        if !matches!(tok.kind, TokenKind::Eof) {
            self.pos += 1;
        }
        tok
    }

    fn check(&self, kind: &TokenKind) -> bool {
        &self.peek().kind == kind
    }

    fn check_ident(&self, word: &str) -> bool {
        matches!(&self.peek().kind, TokenKind::Ident(s) if s == word)
    }

    fn check_ident_at(&self, offset: usize, word: &str) -> bool {
        matches!(&self.peek_n(offset).kind, TokenKind::Ident(s) if s == word)
    }

    fn eat(&mut self, kind: &TokenKind) -> bool {
        if self.check(kind) {
            self.advance();
            true
        } else {
            false
        }
    }

    fn eat_ident(&mut self, word: &str) -> bool {
        if self.check_ident(word) {
            self.advance();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, kind: &TokenKind, expected: &str) -> Option<Token> {
        if self.check(kind) {
            Some(self.advance())
        } else {
            let found = self.peek().clone();
            self.diagnostics.push(Diagnostic::error(
                "E110",
                format!("Expected {}, found {:?}", expected, found.kind),
                found.span,
            ));
            None
        }
    }

    fn expect_ident_word(&mut self, word: &str) -> Option<Span> {
        if self.check_ident(word) {
            Some(self.advance().span)
        } else {
            let found = self.peek().clone();
            self.diagnostics.push(Diagnostic::error(
                "E110",
                format!("Expected '{}', found {:?}", word, found.kind),
                found.span,
            ));
            None
        }
    }

    fn expect_ident(&mut self, what: &str) -> Option<(String, Span)> {
        match &self.peek().kind {
            TokenKind::Ident(name) => {
                let name = name.clone();
                let span = self.advance().span;
                Some((name, span))
            }
            other => {
                let found = self.peek().clone();
                let mut diag = Diagnostic::error(
                    "E111",
                    format!("Expected {}, found {:?}", what, found.kind),
                    found.span,
                );
                if let Some(kw) = Self::token_as_word(other) {
                    diag = diag.with_hint(format!(
                        "'{}' is a reserved Clarity keyword and cannot be used as a {}",
                        kw, what
                    ));
                }
                self.diagnostics.push(diag);
                None
            }
        }
    }

    /// Member/method/field word after `.`: accepts any Tier-1 keyword too so host package APIs
    /// (e.g. `std.env.var`, `app.set`, `req.is`) and Clarity variants (`Discount.none`) never collide.
    fn token_as_word(kind: &TokenKind) -> Option<&str> {
        match kind {
            TokenKind::Ident(s) => Some(s.as_str()),
            TokenKind::Public => Some("public"),
            TokenKind::Record => Some("record"),
            TokenKind::Choice => Some("choice"),
            TokenKind::Class => Some("class"),
            TokenKind::Async => Some("async"),
            TokenKind::Mutable => Some("mutable"),
            TokenKind::Set => Some("set"),
            TokenKind::If => Some("if"),
            TokenKind::Else => Some("else"),
            TokenKind::Check => Some("check"),
            TokenKind::When => Some("when"),
            TokenKind::While => Some("while"),
            TokenKind::Break => Some("break"),
            TokenKind::Continue => Some("continue"),
            TokenKind::Return => Some("return"),
            TokenKind::Succeed => Some("succeed"),
            TokenKind::Fail => Some("fail"),
            TokenKind::Emit => Some("emit"),
            TokenKind::Wait => Some("wait"),
            TokenKind::Ignore => Some("ignore"),
            TokenKind::Is => Some("is"),
            TokenKind::And => Some("and"),
            TokenKind::Or => Some("or"),
            TokenKind::Contains => Some("contains"),
            TokenKind::Then => Some("then"),
            TokenKind::Do => Some("do"),
            TokenKind::Ask => Some("ask"),
            TokenKind::Tell => Some("tell"),
            TokenKind::True => Some("true"),
            TokenKind::False => Some("false"),
            TokenKind::None => Some("none"),
            _ => None,
        }
    }

    fn expect_member_word(&mut self, what: &str) -> Option<(String, Span)> {
        if let Some(word) = Self::token_as_word(&self.peek().kind) {
            let word = word.to_string();
            let span = self.advance().span;
            Some((word, span))
        } else {
            let found = self.peek().clone();
            self.diagnostics.push(Diagnostic::error(
                "E111",
                format!("Expected {}, found {:?}", what, found.kind),
                found.span,
            ));
            None
        }
    }

    fn expect_string(&mut self, what: &str) -> Option<(String, Span)> {
        match &self.peek().kind {
            TokenKind::StringLit(s) => {
                let s = s.clone();
                let span = self.advance().span;
                Some((s, span))
            }
            _ => {
                let found = self.peek().clone();
                self.diagnostics.push(Diagnostic::error(
                    "E112",
                    format!("Expected {}, found {:?}", what, found.kind),
                    found.span,
                ));
                None
            }
        }
    }

    fn with_expr_stops<T>(&mut self, stops: &[&'static str], f: impl FnOnce(&mut Self) -> T) -> T {
        let prev = std::mem::replace(&mut self.expr_stop_words, stops.to_vec());
        let out = f(self);
        self.expr_stop_words = prev;
        out
    }

    fn is_active_stop_word_at(&self, offset: usize) -> bool {
        let tok = self.peek_n(offset);
        let TokenKind::Ident(word) = &tok.kind else {
            return false;
        };
        if !self.expr_stop_words.contains(&word.as_str()) {
            return false;
        }
        // If immediately followed by `(` on the same line, it belongs to a phrase call
        // (e.g. `parse whole from (raw)` or `apply discount (d) to (amount)`), NOT a statement stopper!
        let next = self.peek_n(offset + 1);
        !(next.kind == TokenKind::LParen && !next.newline_before)
    }

    /// Reads 1 or more same-line `Ident` words stopping before any word in `stop_words`,
    /// any non-`Ident` token, or a newline.
    fn parse_spaced_words(&mut self, what: &str, stop_words: &[&str]) -> Option<(Vec<String>, Span)> {
        let (first, first_span) = self.expect_ident(what)?;
        let mut words = vec![first];
        let mut span = first_span;
        while !self.peek().newline_before {
            let TokenKind::Ident(next) = &self.peek().kind else {
                break;
            };
            if stop_words.contains(&next.as_str()) {
                break;
            }
            if next == "for" && self.check_ident_at(1, "any") {
                break;
            }
            let tok = self.advance();
            span = span.merge(tok.span);
            if let TokenKind::Ident(w) = tok.kind {
                words.push(w);
            }
        }
        Some((words, span))
    }

    fn parse_spaced_name(&mut self, what: &str, stop_words: &[&str]) -> Option<(String, Span)> {
        let (words, span) = self.parse_spaced_words(what, stop_words)?;
        Some((canonicalize_words(&words), span))
    }

    /// Reads a spaced member/field/variant name right after `.`.
    /// First token may be any keyword (so `Discount.none`, `std.env.var` work).
    /// Additional same-line `Ident` words attach unless stopped by expression delimiters.
    fn parse_spaced_member_name(&mut self, what: &str) -> Option<(String, Span)> {
        let (first, first_span) = self.expect_member_word(what)?;
        let mut words = vec![first];
        let mut span = first_span;
        while !self.peek().newline_before {
            if self.is_expr_word_stopper(0) {
                break;
            }
            let TokenKind::Ident(_) = &self.peek().kind else {
                break;
            };
            let tok = self.advance();
            span = span.merge(tok.span);
            if let TokenKind::Ident(w) = tok.kind {
                words.push(w);
            }
        }
        Some((canonicalize_words(&words), span))
    }

    /// Returns true if the token at `offset` starts a trailing callback: `with (...) {`
    fn is_trailing_with_callback_at(&self, offset: usize) -> bool {
        if !self.check_ident_at(offset, "with") {
            return false;
        }
        if self.peek_n(offset + 1).kind != TokenKind::LParen {
            return false;
        }
        let mut i = offset + 2;
        let mut depth = 1usize;
        while depth > 0 {
            match self.peek_n(i).kind {
                TokenKind::Eof => return false,
                TokenKind::LParen => depth += 1,
                TokenKind::RParen => depth -= 1,
                _ => {}
            }
            i += 1;
        }
        self.peek_n(i).kind == TokenKind::LBrace
    }

    /// Returns true if the `Ident` at `offset` should STOP a spaced name in expression position.
    fn is_expr_word_stopper(&self, offset: usize) -> bool {
        let tok = self.peek_n(offset);
        let TokenKind::Ident(word) = &tok.kind else {
            return true;
        };
        if self.is_active_stop_word_at(offset) {
            return true;
        }
        match word.as_str() {
            // Record copy-update `base with { ... }` or trailing callback `call(...) with (...) {`
            "with"
                if self.peek_n(offset + 1).kind == TokenKind::LBrace
                    || self.is_trailing_with_callback_at(offset) =>
            {
                true
            }
            // Target cast `x as "u16"`
            "as" if matches!(self.peek_n(offset + 1).kind, TokenKind::StringLit(_)) => true,
            // Declaration/clause keywords that never continue an expression name
            "returning" | "emitting" | "fails" | "otherwise" => true,
            _ => false,
        }
    }

    fn is_top_level_start(&self) -> bool {
        matches!(
            self.peek().kind,
            TokenKind::Eof
                | TokenKind::Public
                | TokenKind::Record
                | TokenKind::Choice
                | TokenKind::Class
                | TokenKind::Async
        ) || self.check_ident("from")
            || self.check_ident("type")
            || self.check_ident("to")
            || (self.check_ident("stream") && self.check_ident_at(1, "to"))
            || (self.check_ident("marked") && self.check_ident_at(1, "with"))
    }

    fn synchronize_top_level(&mut self) {
        while !self.is_top_level_start() {
            self.advance();
        }
    }

    // --- Top-level module ---

    fn parse_module(&mut self, default_name: &str) -> Module {
        let mut name = default_name.to_string();
        let mut name_span = Span::new(self.file, 0, 0);

        if self.eat_ident("module")
            && let Some((mod_name, span)) = self.parse_spaced_name("module name", &[])
        {
            name = mod_name;
            name_span = span;
        }

        let mut imports = Vec::new();
        let mut externals = Vec::new();
        let mut aliases = Vec::new();
        let mut records = Vec::new();
        let mut choices = Vec::new();
        let mut classes = Vec::new();
        let mut functions = Vec::new();

        while !matches!(self.peek().kind, TokenKind::Eof) {
            self.eat(&TokenKind::Semicolon);
            if matches!(self.peek().kind, TokenKind::Eof) {
                break;
            }

            // Helpful transfer diagnostics for legacy keywords at top level
            if self.check_ident("pub") || self.check_ident("fn") {
                let tok = self.advance();
                self.diagnostics.push(
                    Diagnostic::error(
                        "E110",
                        format!("Unexpected '{:?}' at top level", tok.kind),
                        tok.span,
                    )
                    .with_hint(
                        "Use plain English: 'public to <action> ... { ... }', 'public record Name { ... }', or 'public choice Name { ... }'",
                    ),
                );
                self.synchronize_top_level();
                continue;
            }
            if self.check_ident("use") || self.check_ident("import") {
                let tok = self.advance();
                self.diagnostics.push(
                    Diagnostic::error("E110", "Use 'from ... use { ... }' for imports", tok.span)
                        .with_hint(
                            "Example: 'from \"./pricing\" use { Line Item }' or 'from typescript \"hono\" use { Hono }'",
                        ),
                );
                self.synchronize_top_level();
                continue;
            }

            if self.check_ident("from") {
                self.parse_from_decl(&mut imports, &mut externals);
                continue;
            }

            let mut decorators = Vec::new();
            while self.check_ident("marked") && self.check_ident_at(1, "with") {
                self.advance(); // marked
                self.advance(); // with
                if let Some(dec) = self.parse_decorator_call() {
                    decorators.push(dec);
                }
            }

            let public = self.eat(&TokenKind::Public);

            if self.check(&TokenKind::Class) {
                if let Some(cls) = self.parse_class_decl(public, decorators) {
                    classes.push(cls);
                } else {
                    self.synchronize_top_level();
                }
            } else if !decorators.is_empty() {
                let span = decorators[0].span;
                self.diagnostics.push(
                    Diagnostic::error(
                        "E110",
                        "'marked with' can only be placed on a class declaration",
                        span,
                    )
                    .with_hint("Use 'marked with Decorator(...)' directly above 'class ...'"),
                );
                self.synchronize_top_level();
            } else if self.check(&TokenKind::Record) {
                if let Some(rec) = self.parse_record_decl(public) {
                    records.push(rec);
                } else {
                    self.synchronize_top_level();
                }
            } else if self.check_ident("type") {
                if let Some(alias) = self.parse_type_alias_decl(public) {
                    aliases.push(alias);
                } else {
                    self.synchronize_top_level();
                }
            } else if self.check(&TokenKind::Choice) {
                if let Some(ch) = self.parse_choice_decl(public) {
                    choices.push(ch);
                } else {
                    self.synchronize_top_level();
                }
            } else if self.check(&TokenKind::Async)
                || self.check_ident("stream")
                || self.check_ident("to")
            {
                if let Some(func) = self.parse_action_decl(public) {
                    functions.push(func);
                } else {
                    self.synchronize_top_level();
                }
            } else {
                let tok = self.peek().clone();
                self.diagnostics.push(
                    Diagnostic::error(
                        "E110",
                        format!("Unexpected token at top level: {:?}", tok.kind),
                        tok.span,
                    )
                    .with_hint(
                        "Top-level items start with 'from', 'public', 'record', 'choice', 'type', 'class', 'marked with', 'to', 'async to', or 'stream to'",
                    ),
                );
                self.advance();
                self.synchronize_top_level();
            }
        }

        Module {
            file: self.file,
            name,
            name_span,
            imports,
            externals,
            aliases,
            records,
            choices,
            classes,
            functions,
        }
    }

    // --- Imports & Host Packages (`from ...`) ---

    fn parse_from_decl(
        &mut self,
        imports: &mut Vec<ImportDecl>,
        externals: &mut Vec<ExternalPackageDecl>,
    ) {
        let start = self.advance().span; // `from`
        if matches!(self.peek().kind, TokenKind::StringLit(_)) {
            if let Some(imp) = self.parse_local_import_rest(start) {
                imports.push(imp);
            }
        } else if let Some(ext) = self.parse_external_package_rest(start) {
            externals.push(ext);
        }
    }

    fn parse_local_import_rest(&mut self, start: Span) -> Option<ImportDecl> {
        let (path, _) = self.expect_string("module path")?;
        self.expect_ident_word("use")?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut items = Vec::new();
        while !self.check(&TokenKind::RBrace) && !matches!(self.peek().kind, TokenKind::Eof) {
            let (name, span) = self.parse_spaced_name("imported item name", &["as"])?;
            let alias = if self.eat_ident("as") {
                Some(self.parse_spaced_name("import alias", &[])?.0)
            } else {
                None
            };
            items.push(ImportedItem { name, alias, span });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
        Some(ImportDecl {
            path,
            items,
            span: start.merge(end),
        })
    }

    fn parse_external_package_rest(&mut self, start: Span) -> Option<ExternalPackageDecl> {
        let (target_word, target_span) = self.expect_ident("target name (typescript, go, or rust)")?;
        let Some(target) = Target::parse_name(&target_word) else {
            self.diagnostics.push(
                Diagnostic::error(
                    "E113",
                    format!("Unknown target '{}'", target_word),
                    target_span,
                )
                .with_hint("Supported targets are 'typescript', 'go', and 'rust'"),
            );
            return None;
        };

        let (package, mut end) = self.expect_string("package name")?;
        let mut go_module = None;
        let mut version = None;
        let mut ts_types_package = None;
        let mut features = Vec::new();
        let mut rust_traits = Vec::new();

        // Optional metadata clauses before `use` / `as` / `{`
        loop {
            if self.eat_ident("module") {
                let (m, sp) = self.expect_string("Go module path")?;
                go_module = Some(m);
                end = sp;
            } else if self.eat_ident("version") {
                let (v, sp) = self.expect_string("package version")?;
                version = Some(v);
                end = sp;
            } else if self.eat_ident("types") {
                let (tp, _) = self.expect_string("TypeScript @types package")?;
                let tv = if self.eat_ident("version") {
                    self.expect_string("TypeScript @types version")?.0
                } else {
                    "*".to_string()
                };
                end = self.prev_span();
                ts_types_package = Some((tp, tv));
            } else if self.eat_ident("features") {
                self.expect(&TokenKind::LBracket, "'['")?;
                while !self.check(&TokenKind::RBracket) && !matches!(self.peek().kind, TokenKind::Eof) {
                    let (f, _) = self.expect_string("feature name")?;
                    features.push(f);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                end = self.expect(&TokenKind::RBracket, "']'")?.span;
            } else if self.eat_ident("traits") {
                self.expect(&TokenKind::LBracket, "'['")?;
                while !self.check(&TokenKind::RBracket) && !matches!(self.peek().kind, TokenKind::Eof) {
                    let (t, _) = self.expect_string("Rust trait path")?;
                    rust_traits.push(t);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                end = self.expect(&TokenKind::RBracket, "']'")?.span;
            } else {
                break;
            }
        }

        // Form 1: `from ts "express" use default as express`
        if self.check_ident("use") && self.check_ident_at(1, "default") {
            self.advance(); // use
            self.advance(); // default
            self.expect_ident_word("as")?;
            let (alias, sp) = self.parse_spaced_name("package alias", &[])?;
            return Some(ExternalPackageDecl {
                target,
                package,
                go_module,
                version,
                ts_types_package,
                side_effect: false,
                import_kind: ExternalImportKind::Namespace {
                    alias,
                    is_default: true,
                },
                features,
                ts_namespace: None,
                rust_traits,
                items: Vec::new(),
                span: start.merge(sp),
            });
        }

        // Form 2: `from go "net/http" as http` or `from rust "tiny_http" as tiny http`
        if self.eat_ident("as") {
            let (alias, sp) = self.parse_spaced_name("namespace alias", &[])?;
            return Some(ExternalPackageDecl {
                target,
                package,
                go_module,
                version,
                ts_types_package,
                side_effect: false,
                import_kind: ExternalImportKind::Namespace {
                    alias,
                    is_default: false,
                },
                features,
                ts_namespace: None,
                rust_traits,
                items: Vec::new(),
                span: start.merge(sp),
            });
        }

        // Form 3: `from ts "hono" use { Hono }` or `from ts "express" use { type Response }`
        if self.eat_ident("use") {
            self.expect(&TokenKind::LBrace, "'{'")?;
            let mut inferred_items = Vec::new();
            while !self.check(&TokenKind::RBrace) && !matches!(self.peek().kind, TokenKind::Eof) {
                let item_start = self.peek().span;
                let type_only = self.eat_ident("type");
                let (name, name_span) = self.expect_ident("imported symbol name")?;
                let alias = if self.eat_ident("as") {
                    Some(self.parse_spaced_name("import alias", &[])?.0)
                } else {
                    None
                };
                inferred_items.push(InferredImportItem {
                    name,
                    alias,
                    type_only,
                    span: item_start.merge(name_span),
                });
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            end = self.expect(&TokenKind::RBrace, "'}'")?.span;
            return Some(ExternalPackageDecl {
                target,
                package,
                go_module,
                version,
                ts_types_package,
                side_effect: false,
                import_kind: ExternalImportKind::InferredNamed(inferred_items),
                features,
                ts_namespace: None,
                rust_traits,
                items: Vec::new(),
                span: start.merge(end),
            });
        }

        // Form 4: Explicit typed FFI block `from rust "url" { ... }`
        if self.eat(&TokenKind::LBrace) {
            let mut items = Vec::new();
            while !self.check(&TokenKind::RBrace) && !matches!(self.peek().kind, TokenKind::Eof) {
                self.eat(&TokenKind::Semicolon);
                if self.check(&TokenKind::RBrace) {
                    break;
                }
                if let Some(item) = self.parse_external_item() {
                    items.push(item);
                } else {
                    while !self.check(&TokenKind::RBrace)
                        && !matches!(self.peek().kind, TokenKind::Eof)
                        && !self.peek().newline_before
                    {
                        self.advance();
                    }
                }
            }
            end = self.expect(&TokenKind::RBrace, "'}'")?.span;
            return Some(ExternalPackageDecl {
                target,
                package,
                go_module,
                version,
                ts_types_package,
                side_effect: false,
                import_kind: ExternalImportKind::Explicit,
                features,
                ts_namespace: None,
                rust_traits,
                items,
                span: start.merge(end),
            });
        }

        // Form 5: Side-effect import (`from typescript "reflect-metadata"`)
        Some(ExternalPackageDecl {
            target,
            package,
            go_module,
            version,
            ts_types_package,
            side_effect: true,
            import_kind: ExternalImportKind::DependencyOnly,
            features,
            ts_namespace: None,
            rust_traits,
            items: Vec::new(),
            span: start.merge(end),
        })
    }

    fn parse_external_item(&mut self) -> Option<ExternalItem> {
        let start = self.peek().span;
        let global = self.eat_ident("global");

        if self.eat_ident("type") {
            let (name, _) = self.parse_spaced_name("external type name", &["as"])?;
            self.expect_ident_word("as")?;
            let (target_type, end) = self.expect_string("target type name")?;
            return Some(ExternalItem::Type {
                name,
                target_type,
                global,
                span: start.merge(end),
            });
        }

        let is_async = self.eat(&TokenKind::Async);
        let kind = if self.eat_ident("to") {
            ExternalCallableKind::Function
        } else if self.eat_ident("new") {
            ExternalCallableKind::Constructor
        } else if self.eat_ident("method") {
            ExternalCallableKind::Method
        } else if self.eat_ident("property") {
            ExternalCallableKind::Property
        } else {
            let found = self.peek().clone();
            self.diagnostics.push(
                Diagnostic::error(
                    "E110",
                    format!("Expected external binding ('type', 'to', 'new', 'method', or 'property'), found {:?}", found.kind),
                    found.span,
                ),
            );
            return None;
        };

        let (name, phrase_slots, params) = self.parse_external_phrase_signature()?;
        let (return_type, fallible_text) = if self.eat_ident("returning") {
            let ty = self.parse_type_expr()?;
            match ty.kind {
                TypeExprKind::Result(ok, err)
                    if matches!(&err.kind, TypeExprKind::Named(n) if n == "Text") =>
                {
                    (*ok, true)
                }
                _ => (ty, false),
            }
        } else {
            (
                TypeExpr {
                    kind: TypeExprKind::Named("Nothing".to_string()),
                    span: self.prev_span(),
                },
                false,
            )
        };

        self.expect_ident_word("as")?;
        let (target_symbol, ts_import_style, end) = if self.eat_ident("default") {
            ("default".to_string(), TsImportStyle::Default, self.prev_span())
        } else {
            let (sym, sp) = self.expect_string("target symbol name")?;
            (sym, TsImportStyle::Named, sp)
        };

        Some(ExternalItem::Callable {
            kind,
            is_async,
            name,
            phrase_slots,
            params,
            return_type,
            fallible_text,
            target_symbol,
            ts_import_style,
            span: start.merge(end),
        })
    }

    fn parse_external_phrase_signature(
        &mut self,
    ) -> Option<(String, Vec<Vec<String>>, Vec<ExternalParam>)> {
        let stop = &["returning", "as"];
        let (first_words, _) = self.parse_spaced_words("external action name", stop)?;
        let mut phrase_slots = vec![first_words];
        let mut params = Vec::new();

        if self.check(&TokenKind::LParen) && !self.peek().newline_before {
            loop {
                self.expect(&TokenKind::LParen, "'('")?;
                while !self.check(&TokenKind::RParen) && !matches!(self.peek().kind, TokenKind::Eof) {
                    let p_start = self.peek().span;
                    let borrowed = self.eat_ident("borrowed");
                    let (pname, _) = self.parse_spaced_name("parameter name", &["as"])?;
                    self.expect(&TokenKind::Colon, "':'")?;
                    let ty = self.parse_type_expr()?;
                    let target_cast = if self.eat_ident("as") {
                        Some(self.expect_string("target cast type")?.0)
                    } else {
                        None
                    };
                    params.push(ExternalParam {
                        name: pname,
                        ty,
                        borrowed,
                        target_cast,
                        span: p_start.merge(self.prev_span()),
                    });
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(&TokenKind::RParen, "')'")?;

                if !self.peek().newline_before && self.has_following_phrase_slot(stop) {
                    let (slot_words, _) = self.parse_spaced_words("phrase connector", stop)?;
                    phrase_slots.push(slot_words);
                } else {
                    break;
                }
            }
        }

        let name = canonicalize_phrase_head(&phrase_slots[0], !params.is_empty());
        Some((name, phrase_slots, params))
    }

    /// Checks whether the upcoming same-line `Ident` words (excluding `stop`) end directly at `(`.
    fn has_following_phrase_slot(&self, stop: &[&str]) -> bool {
        let mut i = 0usize;
        let mut count = 0usize;
        loop {
            let tok = self.peek_n(i);
            if tok.newline_before {
                return false;
            }
            match &tok.kind {
                TokenKind::Ident(w) if !stop.contains(&w.as_str()) => {
                    count += 1;
                    i += 1;
                }
                TokenKind::LParen => return count > 0,
                _ => return false,
            }
        }
    }

    // --- Records, Type Aliases, Choices, Classes ---

    fn parse_optional_decl_type_params(&mut self) -> Vec<String> {
        let mut params = Vec::new();
        if !self.peek().newline_before && self.eat_ident("of") {
            if self.eat(&TokenKind::LParen) {
                while !self.check(&TokenKind::RParen) && !matches!(self.peek().kind, TokenKind::Eof) {
                    if let Some((tp, _)) = self.expect_ident("type parameter") {
                        params.push(tp);
                    }
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                let _ = self.expect(&TokenKind::RParen, "')'");
            } else if let Some((tp, _)) = self.expect_ident("type parameter") {
                params.push(tp);
            }
        }
        params
    }

    fn parse_optional_for_any_type_params(&mut self) -> Vec<String> {
        let mut params = Vec::new();
        if !self.peek().newline_before && self.check_ident("for") && self.check_ident_at(1, "any") {
            self.advance(); // for
            self.advance(); // any
            if self.eat(&TokenKind::LParen) {
                while !self.check(&TokenKind::RParen) && !matches!(self.peek().kind, TokenKind::Eof) {
                    if let Some((tp, _)) = self.expect_ident("type parameter") {
                        params.push(tp);
                    }
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                let _ = self.expect(&TokenKind::RParen, "')'");
            } else if let Some((tp, _)) = self.expect_ident("type parameter") {
                params.push(tp);
            }
        }
        params
    }

    fn parse_record_decl(&mut self, public: bool) -> Option<RecordDecl> {
        let start = self.expect(&TokenKind::Record, "'record'")?.span;
        let (name, _) = self.parse_spaced_name("record name", &["of"])?;
        let type_params = self.parse_optional_decl_type_params();
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut fields = Vec::new();
        while !self.check(&TokenKind::RBrace) && !matches!(self.peek().kind, TokenKind::Eof) {
            let (fname, fspan) = self.parse_spaced_name("field name", &[])?;
            self.expect(&TokenKind::Colon, "':'")?;
            let ty = self.parse_type_expr()?;
            fields.push(FieldDecl {
                name: fname,
                ty,
                span: fspan.merge(self.prev_span()),
            });
            self.eat(&TokenKind::Comma);
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
        Some(RecordDecl {
            public,
            name,
            type_params,
            fields,
            span: start.merge(end),
        })
    }

    fn parse_type_alias_decl(&mut self, public: bool) -> Option<TypeAliasDecl> {
        let start = self.expect_ident_word("type")?;
        let (name, _) = self.parse_spaced_name("type alias name", &["of"])?;
        let type_params = self.parse_optional_decl_type_params();
        self.expect(&TokenKind::Assign, "'='")?;
        let target = self.parse_type_expr()?;
        Some(TypeAliasDecl {
            public,
            name,
            type_params,
            span: start.merge(target.span),
            target,
        })
    }

    fn parse_choice_decl(&mut self, public: bool) -> Option<ChoiceDecl> {
        let start = self.expect(&TokenKind::Choice, "'choice'")?.span;
        let (name, _) = self.parse_spaced_name("choice name", &["of"])?;
        let type_params = self.parse_optional_decl_type_params();
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut variants = Vec::new();
        while !self.check(&TokenKind::RBrace) && !matches!(self.peek().kind, TokenKind::Eof) {
            let (vname, vspan) = self.parse_variant_name()?;
            let mut fields = Vec::new();
            if self.eat(&TokenKind::LParen) {
                while !self.check(&TokenKind::RParen) && !matches!(self.peek().kind, TokenKind::Eof) {
                    let (fname, fspan) = self.parse_spaced_name("variant field name", &[])?;
                    self.expect(&TokenKind::Colon, "':'")?;
                    let ty = self.parse_type_expr()?;
                    fields.push(FieldDecl {
                        name: fname,
                        ty,
                        span: fspan.merge(self.prev_span()),
                    });
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(&TokenKind::RParen, "')'")?;
            }
            variants.push(VariantDecl {
                name: vname,
                fields,
                span: vspan.merge(self.prev_span()),
            });
            self.eat(&TokenKind::Comma);
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
        Some(ChoiceDecl {
            public,
            name,
            type_params,
            variants,
            span: start.merge(end),
        })
    }

    fn parse_variant_name(&mut self) -> Option<(String, Span)> {
        if self.check(&TokenKind::None) {
            let tok = self.advance();
            return Some(("none".to_string(), tok.span));
        }
        self.parse_spaced_name("variant name", &[])
    }

    fn parse_decorator_call(&mut self) -> Option<DecoratorCall> {
        let (name, start) = self.parse_spaced_name("decorator name", &[])?;
        let mut args = Vec::new();
        if self.eat(&TokenKind::LParen) {
            while !self.check(&TokenKind::RParen) && !matches!(self.peek().kind, TokenKind::Eof) {
                args.push(self.parse_call_arg()?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RParen, "')'")?;
        }
        Some(DecoratorCall {
            name,
            args,
            span: start.merge(self.prev_span()),
        })
    }

    fn parse_class_decl(
        &mut self,
        public: bool,
        decorators: Vec<DecoratorCall>,
    ) -> Option<ClassDecl> {
        let start = self.expect(&TokenKind::Class, "'class'")?.span;
        let (name, _) = self.parse_spaced_name("class name", &["of"])?;
        let type_params = self.parse_optional_decl_type_params();
        self.expect(&TokenKind::LBrace, "'{'")?;

        let mut injected_fields = Vec::new();
        let mut methods = Vec::new();

        while !self.check(&TokenKind::RBrace) && !matches!(self.peek().kind, TokenKind::Eof) {
            self.eat(&TokenKind::Semicolon);
            if self.check(&TokenKind::RBrace) {
                break;
            }

            if self.eat_ident("needs") {
                let fstart = self.prev_span();
                let (fname, _) = self.parse_spaced_name("injected field name", &[])?;
                self.expect(&TokenKind::Colon, "':'")?;
                let ty = self.parse_type_expr()?;
                let mut fdecs = Vec::new();
                while self.eat_ident("using") {
                    if let Some(d) = self.parse_decorator_call() {
                        fdecs.push(d);
                    }
                }
                injected_fields.push(ClassInjectedField {
                    name: fname,
                    ty,
                    decorators: fdecs,
                    span: fstart.merge(self.prev_span()),
                });
                continue;
            }

            let mut mdecs = Vec::new();
            while self.eat_ident("handling")
                || (self.check_ident("marked") && self.check_ident_at(1, "with"))
            {
                if self.check_ident("with") {
                    self.advance();
                }
                if let Some(d) = self.parse_decorator_call() {
                    mdecs.push(d);
                }
            }

            let m_pub = self.eat(&TokenKind::Public);
            let m_async = self.eat(&TokenKind::Async);
            let m_gen = self.eat_ident("stream");
            let m_start = self.expect_ident_word("to")?;
            let (m_name, phrase_slots, params) = self.parse_action_phrase_signature()?;
            let return_type = if m_gen {
                self.expect_ident_word("emitting")?;
                let item_ty = self.parse_type_expr()?;
                let sp = item_ty.span;
                TypeExpr {
                    kind: TypeExprKind::Stream(Box::new(item_ty)),
                    span: sp,
                }
            } else if self.eat_ident("returning") {
                self.parse_type_expr()?
            } else {
                TypeExpr {
                    kind: TypeExprKind::Named("Nothing".to_string()),
                    span: self.prev_span(),
                }
            };
            let body = self.parse_block()?;
            methods.push(ClassMethodDecl {
                public: m_pub,
                is_async: m_async || m_gen,
                is_generator: m_gen,
                name: m_name,
                phrase_slots,
                params,
                return_type,
                decorators: mdecs,
                span: m_start.merge(body.span),
                body,
            });
        }

        let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
        Some(ClassDecl {
            public,
            name,
            type_params,
            decorators,
            injected_fields,
            methods,
            span: start.merge(end),
        })
    }

    // --- Actions (Functions & Streams) ---

    fn parse_action_decl(&mut self, public: bool) -> Option<FunctionDecl> {
        let start = self.peek().span;
        let is_async_kw = self.eat(&TokenKind::Async);
        let is_generator = self.eat_ident("stream");
        if is_async_kw && is_generator {
            self.diagnostics.push(
                Diagnostic::error(
                    "E110",
                    "Use 'stream to' without 'async' — streams are already async",
                    start.merge(self.prev_span()),
                )
                .with_hint("Example: 'stream to order steps for (order id: Whole) emitting Text { ... }'"),
            );
        }
        self.expect_ident_word("to")?;

        let (name, type_params, phrase_slots, params) = self.parse_action_phrase_signature_with_generics()?;
        let return_type = if is_generator {
            self.expect_ident_word("emitting")?;
            let item_ty = self.parse_type_expr()?;
            let sp = item_ty.span;
            Some(TypeExpr {
                kind: TypeExprKind::Stream(Box::new(item_ty)),
                span: sp,
            })
        } else if self.eat_ident("returning") {
            Some(self.parse_type_expr()?)
        } else {
            None
        };

        let body = self.parse_block()?;
        Some(FunctionDecl {
            public,
            is_async: is_async_kw || is_generator,
            is_generator,
            name,
            type_params,
            phrase_slots,
            params,
            return_type,
            span: start.merge(body.span),
            body: FunctionBody::Portable(body),
        })
    }

    fn parse_action_phrase_signature(&mut self) -> Option<(String, Vec<Vec<String>>, Vec<ParamDecl>)> {
        let (name, _, phrase_slots, params) = self.parse_action_phrase_signature_with_generics()?;
        Some((name, phrase_slots, params))
    }

    fn parse_action_phrase_signature_with_generics(
        &mut self,
    ) -> Option<(String, Vec<String>, Vec<Vec<String>>, Vec<ParamDecl>)> {
        let stop = &["returning", "emitting"];
        let (first_words, _) = self.parse_spaced_words("action name", stop)?;
        let type_params = self.parse_optional_for_any_type_params();
        let mut phrase_slots = vec![first_words];
        let mut params = Vec::new();

        if self.check(&TokenKind::LParen) && !self.peek().newline_before {
            loop {
                self.expect(&TokenKind::LParen, "'('")?;
                while !self.check(&TokenKind::RParen) && !matches!(self.peek().kind, TokenKind::Eof) {
                    let p_start = self.peek().span;
                    let (pname, _) = self.parse_spaced_name("parameter name", &[])?;
                    self.expect(&TokenKind::Colon, "':'")?;
                    let ty = self.parse_type_expr()?;
                    let mut pdecs = Vec::new();
                    while self.eat_ident("from") {
                        if let Some(d) = self.parse_decorator_call() {
                            pdecs.push(d);
                        }
                    }
                    params.push(ParamDecl {
                        name: pname,
                        ty,
                        decorators: pdecs,
                        span: p_start.merge(self.prev_span()),
                    });
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(&TokenKind::RParen, "')'")?;

                if !self.peek().newline_before && self.has_following_phrase_slot(stop) {
                    let (slot_words, _) = self.parse_spaced_words("phrase connector", stop)?;
                    phrase_slots.push(slot_words);
                } else {
                    break;
                }
            }
        }

        let name = canonicalize_phrase_head(&phrase_slots[0], !params.is_empty());
        Some((name, type_params, phrase_slots, params))
    }

    // --- Plain-English Types ---

    fn parse_type_expr(&mut self) -> Option<TypeExpr> {
        let base = self.parse_base_type_expr()?;
        if self.check(&TokenKind::Or)
            && self.check_ident_at(1, "fails")
            && self.check_ident_at(2, "with")
        {
            self.advance(); // or
            self.advance(); // fails
            self.advance(); // with
            let err = self.parse_base_type_expr()?;
            let span = base.span.merge(err.span);
            return Some(TypeExpr {
                kind: TypeExprKind::Result(Box::new(base), Box::new(err)),
                span,
            });
        }
        Some(base)
    }

    fn parse_base_type_expr(&mut self) -> Option<TypeExpr> {
        let start = self.peek().span;

        if self.check_ident("List") && self.check_ident_at(1, "of") {
            self.advance();
            self.advance();
            let elem = self.parse_type_expr()?;
            return Some(TypeExpr {
                span: start.merge(elem.span),
                kind: TypeExprKind::List(Box::new(elem)),
            });
        }

        if self.check_ident("Map") && self.check_ident_at(1, "of") {
            self.advance();
            self.advance();
            let key = self.parse_base_type_expr()?;
            self.expect_ident_word("to")?;
            let val = self.parse_type_expr()?;
            return Some(TypeExpr {
                span: start.merge(val.span),
                kind: TypeExprKind::Map(Box::new(key), Box::new(val)),
            });
        }

        if self.eat_ident("optional") {
            let inner = self.parse_base_type_expr()?;
            return Some(TypeExpr {
                span: start.merge(inner.span),
                kind: TypeExprKind::Optional(Box::new(inner)),
            });
        }

        if self.check_ident("Stream") && self.check_ident_at(1, "of") {
            self.advance();
            self.advance();
            let elem = self.parse_type_expr()?;
            return Some(TypeExpr {
                span: start.merge(elem.span),
                kind: TypeExprKind::Stream(Box::new(elem)),
            });
        }

        if self.eat_ident("action") {
            self.expect(&TokenKind::LParen, "'('")?;
            let mut params = Vec::new();
            while !self.check(&TokenKind::RParen) && !matches!(self.peek().kind, TokenKind::Eof) {
                params.push(self.parse_type_expr()?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RParen, "')'")?;
            let ret = if self.eat_ident("returning") {
                self.parse_type_expr()?
            } else {
                TypeExpr {
                    kind: TypeExprKind::Named("Nothing".to_string()),
                    span: self.prev_span(),
                }
            };
            return Some(TypeExpr {
                span: start.merge(ret.span),
                kind: TypeExprKind::Function {
                    params,
                    ret: Box::new(ret),
                },
            });
        }

        // Template literal type: `text like "/api/{Version}/{Whole}"`
        if self.check_ident("text") && self.check_ident_at(1, "like") {
            self.advance(); // text
            self.advance(); // like
            match self.peek().kind.clone() {
                TokenKind::StringLit(lit) => {
                    let end = self.advance().span;
                    return Some(TypeExpr {
                        span: start.merge(end),
                        kind: TypeExprKind::TemplateLiteral(vec![TemplateTypePart::Literal(lit)]),
                    });
                }
                TokenKind::StringStart(first) => {
                    self.advance();
                    let mut parts = Vec::new();
                    if !first.is_empty() {
                        parts.push(TemplateTypePart::Literal(first));
                    }
                    loop {
                        let inner_ty = self.parse_type_expr()?;
                        parts.push(TemplateTypePart::Type(inner_ty));
                        match self.peek().kind.clone() {
                            TokenKind::StringMid(mid) => {
                                self.advance();
                                if !mid.is_empty() {
                                    parts.push(TemplateTypePart::Literal(mid));
                                }
                            }
                            TokenKind::StringEnd(end_s) => {
                                let end_span = self.advance().span;
                                if !end_s.is_empty() {
                                    parts.push(TemplateTypePart::Literal(end_s));
                                }
                                return Some(TypeExpr {
                                    span: start.merge(end_span),
                                    kind: TypeExprKind::TemplateLiteral(parts),
                                });
                            }
                            other => {
                                self.diagnostics.push(Diagnostic::error(
                                    "E110",
                                    format!(
                                        "Expected closing '}}' in template literal type, found {:?}",
                                        other
                                    ),
                                    self.peek().span,
                                ));
                                return None;
                            }
                        }
                    }
                }
                other => {
                    self.diagnostics.push(Diagnostic::error(
                        "E110",
                        format!(
                            "Expected string template after 'text like', found {:?}",
                            other
                        ),
                        self.peek().span,
                    ));
                    return None;
                }
            }
        }

        // Spaced named type (`Whole`, `Decimal`, `Boolean`, `Text`, `Nothing`, `Line Item`, `Order Error`)
        // Optionally followed by generic type arguments: `Page of Invoice` or `Pair of (Text, Whole)`.
        let (name, span) = self.parse_spaced_name(
            "type name",
            &[
                "to",
                "from",
                "using",
                "as",
                "returning",
                "emitting",
                "fails",
                "with",
                "of",
            ],
        )?;
        if !self.peek().newline_before && self.eat_ident("of") {
            let mut args = Vec::new();
            if self.eat(&TokenKind::LParen) {
                while !self.check(&TokenKind::RParen) && !matches!(self.peek().kind, TokenKind::Eof) {
                    args.push(self.parse_type_expr()?);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                return Some(TypeExpr {
                    span: span.merge(end),
                    kind: TypeExprKind::Generic { name, args },
                });
            } else {
                let single = self.parse_base_type_expr()?;
                let end = single.span;
                args.push(single);
                return Some(TypeExpr {
                    span: span.merge(end),
                    kind: TypeExprKind::Generic { name, args },
                });
            }
        }
        Some(TypeExpr {
            kind: TypeExprKind::Named(name),
            span,
        })
    }

    // --- Blocks & Statements ---

    fn parse_block(&mut self) -> Option<Block> {
        let start = self.expect(&TokenKind::LBrace, "'{'")?.span;
        let mut stmts = Vec::new();
        while !self.check(&TokenKind::RBrace) && !matches!(self.peek().kind, TokenKind::Eof) {
            self.eat(&TokenKind::Semicolon);
            if self.check(&TokenKind::RBrace) {
                break;
            }
            if let Some(stmt) = self.parse_stmt() {
                stmts.push(stmt);
            } else {
                self.synchronize_stmt();
            }
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
        Some(Block {
            stmts,
            span: start.merge(end),
        })
    }

    fn synchronize_stmt(&mut self) {
        while !self.check(&TokenKind::RBrace) && !matches!(self.peek().kind, TokenKind::Eof) {
            self.advance();
            if self.peek().newline_before {
                break;
            }
        }
    }

    fn parse_stmt(&mut self) -> Option<Stmt> {
        let start = self.peek().span;

        // Transfer diagnostics for non-plain-English keywords
        if self.check_ident("let") || self.check_ident("var") || self.check_ident("const") {
            let tok = self.advance();
            self.diagnostics.push(
                Diagnostic::error(
                    "E110",
                    format!("Unexpected '{:?}' in statement", tok.kind),
                    tok.span,
                )
                .with_hint(
                    "Use 'name = value' for fixed values and 'mutable name = value' for changing values",
                ),
            );
            return None;
        }
        if self.check_ident("match") {
            let tok = self.advance();
            self.diagnostics.push(
                Diagnostic::error("E110", "Use 'check' instead of 'match'", tok.span)
                    .with_hint("Example: 'check summary { when ok(body) { ... } when error(err) { ... } }'"),
            );
            return None;
        }
        if self.check_ident("yield") {
            let tok = self.advance();
            self.diagnostics.push(
                Diagnostic::error("E110", "Use 'emit' instead of 'yield'", tok.span)
                    .with_hint("Example: 'emit value' or 'emit all (other stream)'"),
            );
            return None;
        }
        if self.check_ident("await") {
            let tok = self.advance();
            self.diagnostics.push(
                Diagnostic::error("E110", "Use 'wait for' instead of 'await'", tok.span)
                    .with_hint("Example: 'app = wait for create app()'"),
            );
            return None;
        }

        // 1. `mutable name [: Type] = ...`
        if self.eat(&TokenKind::Mutable) {
            return self.parse_binding_stmt(start, true);
        }

        // 2. `set name to expr` OR `set map at key to expr`
        if self.eat(&TokenKind::Set) {
            return self.parse_set_stmt(start);
        }

        // 3. `if ...`
        if self.check(&TokenKind::If) {
            return self.parse_if_stmt();
        }

        // 4. `check ...`
        if self.check(&TokenKind::Check) {
            return self.parse_check_stmt(false);
        }

        // 5. `while ...`
        if self.check(&TokenKind::While) {
            return self.parse_while_stmt();
        }

        // 6. `break` / `continue`
        if self.eat(&TokenKind::Break) {
            return Some(Stmt {
                kind: StmtKind::Stop,
                span: start,
            });
        }
        if self.eat(&TokenKind::Continue) {
            return Some(Stmt {
                kind: StmtKind::Skip,
                span: start,
            });
        }

        // 7. `return [expr]` / `succeed with expr` / `fail with expr`
        if self.eat(&TokenKind::Return) {
            if self.check(&TokenKind::RBrace)
                || self.check(&TokenKind::Semicolon)
                || matches!(self.peek().kind, TokenKind::Eof)
                || self.peek().newline_before
            {
                return Some(Stmt {
                    kind: StmtKind::Return(None),
                    span: start,
                });
            }
            if self.check(&TokenKind::Check) {
                return self.parse_check_stmt(true);
            }
            let expr = self.parse_expr()?;
            return Some(Stmt {
                span: start.merge(expr.span),
                kind: StmtKind::Return(Some(expr)),
            });
        }

        // 7b. `throw expr` (backwards-compatibility escape hatch for exceptions)
        if self.check_ident("throw") {
            let throw_tok = self.advance();
            let expr = self.parse_expr()?;
            return Some(Stmt {
                span: throw_tok.span.merge(expr.span),
                kind: StmtKind::Throw(expr),
            });
        }

        if self.eat(&TokenKind::Succeed) {
            self.expect_ident_word("with")?;
            let val = self.parse_expr()?;
            let sp = start.merge(val.span);
            let ok_call = Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident("ok".to_string()),
                        span: start,
                    }),
                    args: vec![CallArg::positional(val)],
                    phrase_slots: None,
                },
                span: sp,
            };
            return Some(Stmt {
                kind: StmtKind::Return(Some(ok_call)),
                span: sp,
            });
        }

        if self.eat(&TokenKind::Fail) {
            self.expect_ident_word("with")?;
            let err = self.parse_expr()?;
            let sp = start.merge(err.span);
            let err_call = Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident("error".to_string()),
                        span: start,
                    }),
                    args: vec![CallArg::positional(err)],
                    phrase_slots: None,
                },
                span: sp,
            };
            return Some(Stmt {
                kind: StmtKind::Return(Some(err_call)),
                span: sp,
            });
        }

        // 8. `emit expr` / `emit all (stream)`
        if self.eat(&TokenKind::Emit) {
            if self.eat_ident("all") {
                let expr = if self.eat(&TokenKind::LParen) {
                    let e = self.parse_expr()?;
                    self.expect(&TokenKind::RParen, "')'")?;
                    e
                } else {
                    self.parse_expr()?
                };
                return Some(Stmt {
                    span: start.merge(expr.span),
                    kind: StmtKind::YieldAll(expr),
                });
            }
            let expr = self.parse_expr()?;
            return Some(Stmt {
                span: start.merge(expr.span),
                kind: StmtKind::Yield(expr),
            });
        }

        // 9. `ignore expr`
        if self.eat(&TokenKind::Ignore) {
            let expr = self.parse_expr()?;
            return Some(Stmt {
                span: start.merge(expr.span),
                kind: StmtKind::Discard(expr),
            });
        }

        // 10. `wait for each step in stream { ... }`
        if self.check(&TokenKind::Wait)
            && self.check_ident_at(1, "for")
            && self.check_ident_at(2, "each")
        {
            return self.parse_wait_for_each_stmt();
        }

        // 11. `for target { ... }` / `for each ...`
        if self.check_ident("for") && self.check_ident_at(1, "target") {
            return self.parse_for_target_stmt();
        }
        if self.check_ident("for") && self.check_ident_at(1, "each") {
            return self.parse_for_each_stmt();
        }

        // 12. Explicit mutation verbs (`add`, `subtract`, `increase`, `decrease`, `append`, `remove`)
        if self.is_mutation_verb_stmt("add") {
            self.advance();
            let amount = self.with_expr_stops(&["to"], |p| p.parse_expr())?;
            self.expect_ident_word("to")?;
            let (target, tspan) = self.parse_spaced_name("variable name", &[])?;
            let value = Expr {
                kind: ExprKind::Binary {
                    op: BinaryOp::Add,
                    left: Box::new(Expr {
                        kind: ExprKind::Ident(target.clone()),
                        span: tspan,
                    }),
                    right: Box::new(amount),
                },
                span: start.merge(tspan),
            };
            return Some(Stmt {
                kind: StmtKind::Set {
                    name: target,
                    value,
                },
                span: start.merge(tspan),
            });
        }
        if self.is_mutation_verb_stmt("subtract") {
            self.advance();
            let amount = self.with_expr_stops(&["from"], |p| p.parse_expr())?;
            self.expect_ident_word("from")?;
            let (target, tspan) = self.parse_spaced_name("variable name", &[])?;
            let value = Expr {
                kind: ExprKind::Binary {
                    op: BinaryOp::Sub,
                    left: Box::new(Expr {
                        kind: ExprKind::Ident(target.clone()),
                        span: tspan,
                    }),
                    right: Box::new(amount),
                },
                span: start.merge(tspan),
            };
            return Some(Stmt {
                kind: StmtKind::Set {
                    name: target,
                    value,
                },
                span: start.merge(tspan),
            });
        }
        if self.is_mutation_verb_stmt("increase") {
            self.advance();
            let (target, tspan) = self.parse_spaced_name("variable name", &["by"])?;
            self.expect_ident_word("by")?;
            let amount = self.parse_expr()?;
            let sp = start.merge(amount.span);
            let value = Expr {
                kind: ExprKind::Binary {
                    op: BinaryOp::Add,
                    left: Box::new(Expr {
                        kind: ExprKind::Ident(target.clone()),
                        span: tspan,
                    }),
                    right: Box::new(amount),
                },
                span: sp,
            };
            return Some(Stmt {
                kind: StmtKind::Set {
                    name: target,
                    value,
                },
                span: sp,
            });
        }
        if self.is_mutation_verb_stmt("decrease") {
            self.advance();
            let (target, tspan) = self.parse_spaced_name("variable name", &["by"])?;
            self.expect_ident_word("by")?;
            let amount = self.parse_expr()?;
            let sp = start.merge(amount.span);
            let value = Expr {
                kind: ExprKind::Binary {
                    op: BinaryOp::Sub,
                    left: Box::new(Expr {
                        kind: ExprKind::Ident(target.clone()),
                        span: tspan,
                    }),
                    right: Box::new(amount),
                },
                span: sp,
            };
            return Some(Stmt {
                kind: StmtKind::Set {
                    name: target,
                    value,
                },
                span: sp,
            });
        }
        if self.is_mutation_verb_stmt("append") {
            self.advance();
            let value = self.with_expr_stops(&["to"], |p| p.parse_expr())?;
            self.expect_ident_word("to")?;
            let (target, tspan) = self.parse_spaced_name("list variable name", &[])?;
            return Some(Stmt {
                kind: StmtKind::Append { value, target },
                span: start.merge(tspan),
            });
        }
        if self.is_mutation_verb_stmt("remove") {
            self.advance();
            let key = self.with_expr_stops(&["from"], |p| p.parse_expr())?;
            self.expect_ident_word("from")?;
            let (target, tspan) = self.parse_spaced_name("map variable name", &[])?;
            return Some(Stmt {
                kind: StmtKind::Remove { key, target },
                span: start.merge(tspan),
            });
        }

        // 13. Bare immutable binding: `name [: Type] = ...`
        if self.is_bare_binding_start() {
            return self.parse_binding_stmt(start, false);
        }

        // 14. Expression statement (including `tell ... to ...`, calls, arm value expressions)
        let expr = self.parse_expr()?;
        Some(Stmt {
            span: expr.span,
            kind: StmtKind::Expr(expr),
        })
    }

    fn is_mutation_verb_stmt(&self, verb: &str) -> bool {
        if !self.check_ident(verb) || self.is_bare_binding_start() {
            return false;
        }
        let next = self.peek_n(1);
        if next.newline_before {
            return false;
        }
        !matches!(
            next.kind,
            TokenKind::Assign | TokenKind::Colon | TokenKind::LParen | TokenKind::Dot | TokenKind::Eof
        )
    }

    fn is_bare_binding_start(&self) -> bool {
        let mut i = 0usize;
        let mut seen_word = false;
        loop {
            let tok = self.peek_n(i);
            if i > 0 && tok.newline_before {
                return false;
            }
            match &tok.kind {
                TokenKind::Ident(_) => {
                    seen_word = true;
                    i += 1;
                }
                TokenKind::Assign | TokenKind::Colon => return seen_word,
                _ => return false,
            }
        }
    }

    fn parse_binding_stmt(&mut self, start: Span, mutable: bool) -> Option<Stmt> {
        let (name, _) = self.parse_spaced_name("variable name", &[])?;
        let ty = if self.eat(&TokenKind::Colon) {
            Some(self.parse_type_expr()?)
        } else {
            None
        };
        self.expect(&TokenKind::Assign, "'='")?;

        if self.check(&TokenKind::Check) {
            let (subject, arms, end) = self.parse_check_parts()?;
            return Some(Stmt {
                kind: StmtKind::LetMatch {
                    name,
                    mutable,
                    ty,
                    subject,
                    arms,
                },
                span: start.merge(end),
            });
        }

        let value = self.parse_expr()?;
        if self.check(&TokenKind::Or) && self.peek_n(1).kind == TokenKind::Return {
            self.advance(); // or
            self.advance(); // return
            let fallback = self.parse_expr()?;
            let sp = start.merge(fallback.span);
            return Some(Stmt {
                kind: StmtKind::LetOrReturn {
                    name,
                    mutable,
                    ty,
                    value,
                    fallback,
                },
                span: sp,
            });
        }

        let sp = start.merge(value.span);
        Some(Stmt {
            kind: StmtKind::Let {
                name,
                mutable,
                ty,
                value,
            },
            span: sp,
        })
    }

    fn parse_set_stmt(&mut self, start: Span) -> Option<Stmt> {
        let (first, _) = self.expect_ident("variable name")?;
        let mut words = vec![first];
        while !self.peek().newline_before {
            let TokenKind::Ident(next) = &self.peek().kind else {
                break;
            };
            if next == "to" {
                break;
            }
            // Allow `at` as the final word of a spaced variable name (`set expires at to 10`),
            // while still splitting `set map at key to value`.
            if next == "at" && !self.check_ident_at(1, "to") {
                break;
            }
            if let TokenKind::Ident(w) = self.advance().kind {
                words.push(w);
            }
        }
        let target = canonicalize_words(&words);
        if self.eat_ident("at") {
            let key = self.with_expr_stops(&["to"], |p| p.parse_expr())?;
            self.expect_ident_word("to")?;
            let value = self.parse_expr()?;
            let sp = start.merge(value.span);
            return Some(Stmt {
                kind: StmtKind::Put { value, key, target },
                span: sp,
            });
        }
        self.expect_ident_word("to")?;
        let value = self.parse_expr()?;
        let sp = start.merge(value.span);
        Some(Stmt {
            kind: StmtKind::Set {
                name: target,
                value,
            },
            span: sp,
        })
    }

    fn parse_if_stmt(&mut self) -> Option<Stmt> {
        let start = self.expect(&TokenKind::If, "'if'")?.span;
        let condition = self.parse_expr_no_struct_lit()?;
        let then_block = self.parse_block()?;
        let mut end = then_block.span;
        let else_branch = if self.eat(&TokenKind::Else) {
            if self.check(&TokenKind::If) {
                let nested = self.parse_if_stmt()?;
                end = nested.span;
                Some(ElseBranch::ElseIf(Box::new(nested)))
            } else {
                let eb = self.parse_block()?;
                end = eb.span;
                Some(ElseBranch::Else(eb))
            }
        } else {
            None
        };
        Some(Stmt {
            kind: StmtKind::If {
                condition,
                then_block,
                else_branch,
            },
            span: start.merge(end),
        })
    }

    fn parse_while_stmt(&mut self) -> Option<Stmt> {
        let start = self.expect(&TokenKind::While, "'while'")?.span;
        let condition = self.parse_expr_no_struct_lit()?;
        let body = self.parse_block()?;
        Some(Stmt {
            span: start.merge(body.span),
            kind: StmtKind::While { condition, body },
        })
    }

    fn parse_for_each_stmt(&mut self) -> Option<Stmt> {
        let start = self.expect_ident_word("for")?;
        self.expect_ident_word("each")?;
        let (var, _) = self.parse_spaced_name("loop variable name", &["in", "from"])?;

        if self.eat(&TokenKind::Comma) {
            let (val_var, _) = self.parse_spaced_name("value variable name", &["in"])?;
            self.expect_ident_word("in")?;
            let map_expr = self.parse_expr_no_struct_lit()?;
            let body = self.parse_block()?;
            return Some(Stmt {
                span: start.merge(body.span),
                kind: StmtKind::ForEach {
                    var,
                    value_var: Some(val_var),
                    iterable: Iterable::Expr(map_expr),
                    body,
                },
            });
        }

        if self.eat_ident("from") {
            let range_start =
                self.with_expr_stops(&["to", "through"], |p| p.parse_expr_no_struct_lit())?;
            let inclusive = if self.eat_ident("through") {
                true
            } else {
                self.expect_ident_word("to")?;
                false
            };
            let range_end = self.parse_expr_no_struct_lit()?;
            let body = self.parse_block()?;
            return Some(Stmt {
                span: start.merge(body.span),
                kind: StmtKind::ForEach {
                    var,
                    value_var: None,
                    iterable: Iterable::Range {
                        start: range_start,
                        end: range_end,
                        inclusive,
                    },
                    body,
                },
            });
        }

        self.expect_ident_word("in")?;
        let iterable = self.parse_expr_no_struct_lit()?;
        let body = self.parse_block()?;
        Some(Stmt {
            span: start.merge(body.span),
            kind: StmtKind::ForEach {
                var,
                value_var: None,
                iterable: Iterable::Expr(iterable),
                body,
            },
        })
    }

    fn parse_wait_for_each_stmt(&mut self) -> Option<Stmt> {
        let start = self.expect(&TokenKind::Wait, "'wait'")?.span;
        self.expect_ident_word("for")?;
        self.expect_ident_word("each")?;
        let (var, _) = self.parse_spaced_name("stream item variable", &["in"])?;
        self.expect_ident_word("in")?;
        let stream = self.parse_expr_no_struct_lit()?;
        let body = self.parse_block()?;
        Some(Stmt {
            span: start.merge(body.span),
            kind: StmtKind::ForEachAwait { var, stream, body },
        })
    }

    fn parse_for_target_stmt(&mut self) -> Option<Stmt> {
        let start = self.expect_ident_word("for")?;
        self.expect_ident_word("target")?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut arms = Vec::new();
        while !self.check(&TokenKind::RBrace) && !matches!(self.peek().kind, TokenKind::Eof) {
            let arm_start = self.expect_ident_word("on")?;
            let mut targets = Vec::new();
            loop {
                let (tname, tspan) = self.expect_ident("target name (typescript, go, rust)")?;
                match Target::parse_name(&tname) {
                    Some(t) => targets.push(t),
                    None => {
                        self.diagnostics.push(
                            Diagnostic::error("E113", format!("Unknown target '{}'", tname), tspan)
                                .with_hint("Use 'typescript', 'go', or 'rust'"),
                        );
                    }
                }
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            let body = self.parse_block()?;
            arms.push(TargetMatchArm {
                targets,
                span: arm_start.merge(body.span),
                body,
            });
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
        Some(Stmt {
            kind: StmtKind::MatchTarget { arms },
            span: start.merge(end),
        })
    }

    fn parse_check_stmt(&mut self, wrap_return: bool) -> Option<Stmt> {
        let start = self.peek().span;
        let (subject, mut arms, end) = self.parse_check_parts()?;
        if wrap_return {
            for arm in &mut arms {
                if arm.body.stmts.len() == 1
                    && let StmtKind::Expr(expr) = &arm.body.stmts[0].kind
                {
                    let sp = arm.body.stmts[0].span;
                    arm.body.stmts[0] = Stmt {
                        kind: StmtKind::Return(Some(expr.clone())),
                        span: sp,
                    };
                }
            }
        }
        Some(Stmt {
            kind: StmtKind::Match { subject, arms },
            span: start.merge(end),
        })
    }

    fn parse_check_parts(&mut self) -> Option<(Expr, Vec<MatchArm>, Span)> {
        self.expect(&TokenKind::Check, "'check'")?;
        let subject = self.parse_expr_no_struct_lit()?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut arms = Vec::new();
        while !self.check(&TokenKind::RBrace) && !matches!(self.peek().kind, TokenKind::Eof) {
            let arm_start = self.expect(&TokenKind::When, "'when'")?.span;
            let pattern = self.parse_pattern()?;
            let guard = if self.eat_ident("where") {
                Some(self.parse_expr_no_struct_lit()?)
            } else {
                None
            };
            let body = self.parse_block()?;
            arms.push(MatchArm {
                pattern,
                guard,
                span: arm_start.merge(body.span),
                body,
            });
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
        Some((subject, arms, end))
    }

    fn parse_pattern(&mut self) -> Option<Pattern> {
        let first = self.parse_single_pattern()?;
        if !self.check(&TokenKind::Or) {
            return Some(first);
        }
        let start = first.span;
        let mut alts = vec![first];
        while self.eat(&TokenKind::Or) {
            alts.push(self.parse_single_pattern()?);
        }
        let end = alts.last().map(|p| p.span).unwrap_or(start);
        Some(Pattern {
            kind: PatternKind::Or(alts),
            span: start.merge(end),
        })
    }

    fn parse_single_pattern(&mut self) -> Option<Pattern> {
        let start = self.peek().span;

        // `when anything else` / `_` / `otherwise`
        if self.check_ident("anything") && self.peek_n(1).kind == TokenKind::Else {
            self.advance();
            let end = self.advance().span;
            return Some(Pattern {
                kind: PatternKind::Wildcard,
                span: start.merge(end),
            });
        }
        if self.check_ident("_") || self.check_ident("otherwise") {
            let tok = self.advance();
            return Some(Pattern {
                kind: PatternKind::Wildcard,
                span: tok.span,
            });
        }

        // Literal patterns & `none`
        match self.peek().kind.clone() {
            TokenKind::None => {
                self.advance();
                return Some(Pattern {
                    kind: PatternKind::None,
                    span: start,
                });
            }
            TokenKind::True => {
                self.advance();
                return Some(Pattern {
                    kind: PatternKind::BoolLit(true),
                    span: start,
                });
            }
            TokenKind::False => {
                self.advance();
                return Some(Pattern {
                    kind: PatternKind::BoolLit(false),
                    span: start,
                });
            }
            TokenKind::IntLit(v) => {
                self.advance();
                return Some(Pattern {
                    kind: PatternKind::IntLit(v),
                    span: start,
                });
            }
            TokenKind::DecimalLit(v) => {
                self.advance();
                return Some(Pattern {
                    kind: PatternKind::DecimalLit(v),
                    span: start,
                });
            }
            TokenKind::Minus => {
                self.advance();
                match self.peek().kind.clone() {
                    TokenKind::IntLit(v) => {
                        let end = self.advance().span;
                        return Some(Pattern {
                            kind: PatternKind::IntLit(-v),
                            span: start.merge(end),
                        });
                    }
                    TokenKind::DecimalLit(v) => {
                        let end = self.advance().span;
                        return Some(Pattern {
                            kind: PatternKind::DecimalLit(-v),
                            span: start.merge(end),
                        });
                    }
                    other => {
                        self.diagnostics.push(Diagnostic::error(
                            "E110",
                            format!("Expected number after '-' in pattern, found {:?}", other),
                            self.peek().span,
                        ));
                        return None;
                    }
                }
            }
            TokenKind::StringLit(s) => {
                self.advance();
                return Some(Pattern {
                    kind: PatternKind::StringLit(s),
                    span: start,
                });
            }
            TokenKind::LBracket => {
                return self.parse_list_pattern();
            }
            TokenKind::LParen => {
                self.advance();
                let inner = self.parse_pattern()?;
                self.expect(&TokenKind::RParen, "')'")?;
                return Some(inner);
            }
            _ => {}
        }

        // `ok(...)` / `ok`, `error(...)` / `error`, `some(...)` / `some`
        if (self.check_ident("ok") || self.check_ident("error") || self.check_ident("some"))
            && self.is_pattern_ctor_boundary(1)
        {
            let kw = match self.advance().kind {
                TokenKind::Ident(s) => s,
                _ => unreachable!(),
            };
            let inner = if self.eat(&TokenKind::LParen) {
                let p = self.parse_pattern()?;
                self.expect(&TokenKind::RParen, "')'")?;
                Some(Box::new(p))
            } else {
                None
            };
            let kind = match kw.as_str() {
                "ok" => PatternKind::Ok(inner),
                "error" => PatternKind::Error(inner),
                _ => PatternKind::Some(inner),
            };
            return Some(Pattern {
                kind,
                span: start.merge(self.prev_span()),
            });
        }

        // Spaced name: Choice.variant(...), variant(...), Record { ... }, or bare name/variant
        let (words, nspan) = self.parse_spaced_words("pattern", &["where"])?;
        let name = canonicalize_words(&words);

        // Qualified variant: `Billing Error.empty order` or `Order Error.invalid id(raw)`
        if self.eat(&TokenKind::Dot) {
            let (vname, _) = self.parse_variant_name()?;
            let args = if self.check(&TokenKind::LParen) {
                self.parse_pattern_arg_list()?
            } else {
                Vec::new()
            };
            return Some(Pattern {
                kind: PatternKind::Variant {
                    choice_name: Some(name),
                    name: vname,
                    args,
                },
                span: nspan.merge(self.prev_span()),
            });
        }

        // Unqualified variant with sub-patterns: `invalid id(raw)` / `percentage(0)`
        if self.check(&TokenKind::LParen) {
            let args = self.parse_pattern_arg_list()?;
            return Some(Pattern {
                kind: PatternKind::Variant {
                    choice_name: None,
                    name,
                    args,
                },
                span: nspan.merge(self.prev_span()),
            });
        }

        // Record destructuring pattern: `Order Summary { tier: "priority", slug, total cents }`
        if self.check(&TokenKind::LBrace) && self.looks_like_record_pattern() {
            let (fields, end) = self.parse_record_pattern_fields()?;
            return Some(Pattern {
                kind: PatternKind::Record { name, fields },
                span: nspan.merge(end),
            });
        }

        Some(Pattern {
            kind: PatternKind::NameOrVariant(name),
            span: nspan,
        })
    }

    fn is_pattern_ctor_boundary(&self, offset: usize) -> bool {
        let tok = self.peek_n(offset);
        matches!(
            tok.kind,
            TokenKind::LParen
                | TokenKind::LBrace
                | TokenKind::RParen
                | TokenKind::RBrace
                | TokenKind::RBracket
                | TokenKind::Comma
                | TokenKind::Or
        ) || matches!(&tok.kind, TokenKind::Ident(w) if w == "where")
    }

    fn parse_pattern_arg_list(&mut self) -> Option<Vec<Pattern>> {
        self.expect(&TokenKind::LParen, "'('")?;
        let mut args = Vec::new();
        while !self.check(&TokenKind::RParen) && !matches!(self.peek().kind, TokenKind::Eof) {
            args.push(self.parse_pattern()?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(&TokenKind::RParen, "')'")?;
        Some(args)
    }

    /// Distinguishes `Record Name { field: pat } { arm body }` from `unit_variant { arm body }`.
    /// After skipping the balanced `{ ... }`, a record pattern is followed by `{`, `where`, `or`,
    /// `)`, `,`, or `]`.
    fn looks_like_record_pattern(&self) -> bool {
        if self.peek().kind != TokenKind::LBrace {
            return false;
        }
        let mut i = 1usize;
        let mut depth = 1usize;
        while depth > 0 {
            match self.peek_n(i).kind {
                TokenKind::Eof => return false,
                TokenKind::LBrace => depth += 1,
                TokenKind::RBrace => depth -= 1,
                _ => {}
            }
            i += 1;
        }
        let after = self.peek_n(i);
        matches!(
            after.kind,
            TokenKind::LBrace
                | TokenKind::Or
                | TokenKind::RParen
                | TokenKind::RBracket
                | TokenKind::Comma
        ) || matches!(&after.kind, TokenKind::Ident(w) if w == "where")
    }

    fn parse_record_pattern_fields(&mut self) -> Option<(Vec<PatternFieldInit>, Span)> {
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut fields = Vec::new();
        while !self.check(&TokenKind::RBrace) && !matches!(self.peek().kind, TokenKind::Eof) {
            let (fname, fspan) = self.parse_spaced_name("field name", &[])?;
            let pat = if self.eat(&TokenKind::Colon) {
                self.parse_pattern()?
            } else {
                Pattern {
                    kind: PatternKind::NameOrVariant(fname.clone()),
                    span: fspan,
                }
            };
            fields.push((fname, pat, fspan));
            self.eat(&TokenKind::Comma);
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
        Some((fields, end))
    }

    fn parse_list_pattern(&mut self) -> Option<Pattern> {
        let start = self.expect(&TokenKind::LBracket, "'['")?.span;
        let mut elements = Vec::new();
        let mut rest = None;
        while !self.check(&TokenKind::RBracket) && !matches!(self.peek().kind, TokenKind::Eof) {
            if self.eat(&TokenKind::Then) {
                let (rname, _) = self.parse_spaced_name("rest list binding", &[])?;
                rest = Some(rname);
                self.eat(&TokenKind::Comma);
                break;
            }
            elements.push(self.parse_pattern()?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let end = self.expect(&TokenKind::RBracket, "']'")?.span;
        Some(Pattern {
            kind: PatternKind::List { elements, rest },
            span: start.merge(end),
        })
    }

    // --- Expressions (precedence climbing) ---

    fn parse_expr_no_struct_lit(&mut self) -> Option<Expr> {
        let prev = self.allow_struct_lit;
        self.allow_struct_lit = false;
        let out = self.parse_expr();
        self.allow_struct_lit = prev;
        out
    }

    fn parse_expr(&mut self) -> Option<Expr> {
        self.parse_or()
    }

    fn parse_or(&mut self) -> Option<Expr> {
        let mut left = self.parse_and()?;
        while self.check(&TokenKind::Or) && !self.is_error_clause_after_or() {
            self.advance();
            let right = self.parse_and()?;
            let span = left.span.merge(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op: BinaryOp::Or,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Some(left)
    }

    /// True if `or` starts `or fail`, `or default`, `or error (`, or `or return` (NOT boolean `or`).
    fn is_error_clause_after_or(&self) -> bool {
        matches!(
            self.peek_n(1).kind,
            TokenKind::Fail | TokenKind::Return
        ) || self.check_ident_at(1, "default")
            || (self.check_ident_at(1, "error") && self.peek_n(2).kind == TokenKind::LParen)
    }

    fn parse_and(&mut self) -> Option<Expr> {
        let mut left = self.parse_comparison()?;
        while self.eat(&TokenKind::And) {
            let right = self.parse_comparison()?;
            let span = left.span.merge(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op: BinaryOp::And,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Some(left)
    }

    fn parse_comparison(&mut self) -> Option<Expr> {
        let mut expr = self.parse_error_flow()?;

        if self.eat(&TokenKind::Contains) {
            let needle = self.parse_error_flow()?;
            let span = expr.span.merge(needle.span);
            return Some(Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident("contains".to_string()),
                        span,
                    }),
                    args: vec![CallArg::positional(expr), CallArg::positional(needle)],
                    phrase_slots: None,
                },
                span,
            });
        }

        if self.eat(&TokenKind::Is) {
            // `is empty`
            if self.eat_ident("empty") {
                let span = expr.span.merge(self.prev_span());
                return Some(Expr {
                    kind: ExprKind::IsEmpty {
                        expr: Box::new(expr),
                        negated: false,
                    },
                    span,
                });
            }
            // `is ok`, `is error`, `is some`, `is none`
            if self.eat_ident("ok") {
                let span = expr.span.merge(self.prev_span());
                return Some(Expr {
                    kind: ExprKind::StateCheck {
                        expr: Box::new(expr),
                        check: StateCheckKind::IsOk,
                    },
                    span,
                });
            }
            if self.eat_ident("error") {
                let span = expr.span.merge(self.prev_span());
                return Some(Expr {
                    kind: ExprKind::StateCheck {
                        expr: Box::new(expr),
                        check: StateCheckKind::IsError,
                    },
                    span,
                });
            }
            if self.eat_ident("some") {
                let span = expr.span.merge(self.prev_span());
                return Some(Expr {
                    kind: ExprKind::StateCheck {
                        expr: Box::new(expr),
                        check: StateCheckKind::IsSome,
                    },
                    span,
                });
            }
            if self.eat(&TokenKind::None) {
                let span = expr.span.merge(self.prev_span());
                return Some(Expr {
                    kind: ExprKind::StateCheck {
                        expr: Box::new(expr),
                        check: StateCheckKind::IsNone,
                    },
                    span,
                });
            }
            // `is above`, `is below`, `is at least`, `is at most`
            if self.eat_ident("above") {
                let right = self.parse_error_flow()?;
                let span = expr.span.merge(right.span);
                return Some(Expr {
                    kind: ExprKind::Binary {
                        op: BinaryOp::Gt,
                        left: Box::new(expr),
                        right: Box::new(right),
                    },
                    span,
                });
            }
            if self.eat_ident("below") {
                let right = self.parse_error_flow()?;
                let span = expr.span.merge(right.span);
                return Some(Expr {
                    kind: ExprKind::Binary {
                        op: BinaryOp::Lt,
                        left: Box::new(expr),
                        right: Box::new(right),
                    },
                    span,
                });
            }
            if self.check_ident("at") && self.check_ident_at(1, "least") {
                self.advance();
                self.advance();
                let right = self.parse_error_flow()?;
                let span = expr.span.merge(right.span);
                return Some(Expr {
                    kind: ExprKind::Binary {
                        op: BinaryOp::Gte,
                        left: Box::new(expr),
                        right: Box::new(right),
                    },
                    span,
                });
            }
            if self.check_ident("at") && self.check_ident_at(1, "most") {
                self.advance();
                self.advance();
                let right = self.parse_error_flow()?;
                let span = expr.span.merge(right.span);
                return Some(Expr {
                    kind: ExprKind::Binary {
                        op: BinaryOp::Lte,
                        left: Box::new(expr),
                        right: Box::new(right),
                    },
                    span,
                });
            }
            // `is not empty` or `is not <expr>`
            if self.eat_ident("not") {
                if self.eat_ident("empty") {
                    let span = expr.span.merge(self.prev_span());
                    return Some(Expr {
                        kind: ExprKind::IsEmpty {
                            expr: Box::new(expr),
                            negated: true,
                        },
                        span,
                    });
                }
                let right = self.parse_error_flow()?;
                let span = expr.span.merge(right.span);
                return Some(Expr {
                    kind: ExprKind::Binary {
                        op: BinaryOp::Neq,
                        left: Box::new(expr),
                        right: Box::new(right),
                    },
                    span,
                });
            }
            // Plain `is <expr>` -> equality
            let right = self.parse_error_flow()?;
            let span = expr.span.merge(right.span);
            expr = Expr {
                kind: ExprKind::Binary {
                    op: BinaryOp::Eq,
                    left: Box::new(expr),
                    right: Box::new(right),
                },
                span,
            };
        }

        Some(expr)
    }

    /// Plain-English chains & error flows:
    /// - `expr then transform with (x) { ... }` / `then transform via fn`
    /// - `expr then try with (x) { ... }` / `then try via fn`
    /// - `expr then recover with (e) { ... }` / `then recover via fn`
    /// - `expr then change error with (e) { ... }` / `then change error via fn`
    /// - `expr or error (err)`
    /// - `expr or fail` / `or fail with err` / `or fail via fn`
    /// - `expr or default fallback`
    fn parse_error_flow(&mut self) -> Option<Expr> {
        let mut expr = self.parse_additive()?;

        loop {
            if self.check(&TokenKind::Then)
                && (self.check_ident_at(1, "transform")
                    || self.check_ident_at(1, "try")
                    || self.check_ident_at(1, "recover")
                    || (self.check_ident_at(1, "change") && self.check_ident_at(2, "error")))
            {
                self.advance(); // then
                if self.eat_ident("transform") {
                    let mapper = self.parse_via_or_with_lambda()?;
                    let span = expr.span.merge(mapper.span);
                    expr = Expr {
                        kind: ExprKind::Transform {
                            expr: Box::new(expr),
                            mapper: Box::new(mapper),
                        },
                        span,
                    };
                } else if self.eat_ident("try") {
                    let mapper = self.parse_via_or_with_lambda()?;
                    let span = expr.span.merge(mapper.span);
                    expr = Expr {
                        kind: ExprKind::TryChain {
                            expr: Box::new(expr),
                            mapper: Box::new(mapper),
                        },
                        span,
                    };
                } else if self.eat_ident("recover") {
                    let handler = self.parse_via_or_with_lambda()?;
                    let span = expr.span.merge(handler.span);
                    expr = Expr {
                        kind: ExprKind::Recover {
                            expr: Box::new(expr),
                            handler: Box::new(handler),
                        },
                        span,
                    };
                } else {
                    self.advance(); // change
                    self.advance(); // error
                    let mapper = self.parse_via_or_with_lambda()?;
                    let span = expr.span.merge(mapper.span);
                    expr = Expr {
                        kind: ExprKind::ChangeError {
                            expr: Box::new(expr),
                            mapper: Box::new(mapper),
                        },
                        span,
                    };
                }
                continue;
            }

            if self.check(&TokenKind::Or) && self.peek_n(1).kind == TokenKind::Fail {
                self.advance(); // or
                let fail_span = self.advance().span; // fail
                if self.eat_ident("with") {
                    let error_expr = self.parse_additive()?;
                    let span = expr.span.merge(error_expr.span);
                    expr = Expr {
                        kind: ExprKind::OrFailWith {
                            expr: Box::new(expr),
                            error_expr: Box::new(error_expr),
                        },
                        span,
                    };
                } else if self.eat_ident("via") {
                    let mapper = self.parse_unary()?;
                    let span = expr.span.merge(mapper.span);
                    expr = Expr {
                        kind: ExprKind::OrFailVia {
                            expr: Box::new(expr),
                            mapper: Box::new(mapper),
                        },
                        span,
                    };
                } else {
                    let span = expr.span.merge(fail_span);
                    expr = Expr {
                        kind: ExprKind::OrFail(Box::new(expr)),
                        span,
                    };
                }
                continue;
            }

            if self.check(&TokenKind::Or) && self.check_ident_at(1, "default") {
                self.advance(); // or
                self.advance(); // default
                let fallback = self.parse_additive()?;
                let span = expr.span.merge(fallback.span);
                expr = Expr {
                    kind: ExprKind::OrDefault {
                        expr: Box::new(expr),
                        fallback: Box::new(fallback),
                    },
                    span,
                };
                continue;
            }

            if self.check(&TokenKind::Or)
                && self.check_ident_at(1, "error")
                && self.peek_n(2).kind == TokenKind::LParen
            {
                self.advance(); // or
                self.advance(); // error
                self.expect(&TokenKind::LParen, "'('")?;
                let error_expr = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                let span = expr.span.merge(end);
                expr = Expr {
                    kind: ExprKind::OrError {
                        expr: Box::new(expr),
                        error_expr: Box::new(error_expr),
                    },
                    span,
                };
                continue;
            }

            break;
        }

        Some(expr)
    }

    fn parse_via_or_with_lambda(&mut self) -> Option<Expr> {
        if self.eat_ident("via") {
            return self.parse_unary();
        }
        if self.check_ident("with") {
            return self.parse_inline_with_lambda();
        }
        let found = self.peek().clone();
        self.diagnostics.push(
            Diagnostic::error(
                "E110",
                format!("Expected 'with (...) {{ ... }}' or 'via <action>', found {:?}", found.kind),
                found.span,
            ),
        );
        None
    }

    fn parse_additive(&mut self) -> Option<Expr> {
        let mut left = self.parse_multiplicative()?;
        loop {
            let op = if self.eat(&TokenKind::Plus) {
                BinaryOp::Add
            } else if self.eat(&TokenKind::Minus) {
                BinaryOp::Sub
            } else {
                break;
            };
            let right = self.parse_multiplicative()?;
            let span = left.span.merge(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Some(left)
    }

    fn parse_multiplicative(&mut self) -> Option<Expr> {
        let mut left = self.parse_unary()?;
        loop {
            let op = if self.eat(&TokenKind::Star) {
                BinaryOp::Mul
            } else if self.eat(&TokenKind::Slash) {
                BinaryOp::Div
            } else if self.eat(&TokenKind::Percent) {
                BinaryOp::Mod
            } else {
                break;
            };
            let right = self.parse_unary()?;
            let span = left.span.merge(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Some(left)
    }

    fn parse_unary(&mut self) -> Option<Expr> {
        let start = self.peek().span;
        if self.eat(&TokenKind::Minus) {
            let expr = self.parse_unary()?;
            return Some(Expr {
                span: start.merge(expr.span),
                kind: ExprKind::Unary {
                    op: UnaryOp::Neg,
                    expr: Box::new(expr),
                },
            });
        }
        if self.check_ident("not") && !matches!(self.peek_n(1).kind, TokenKind::Eof) {
            self.advance();
            let expr = self.parse_unary()?;
            return Some(Expr {
                span: start.merge(expr.span),
                kind: ExprKind::Unary {
                    op: UnaryOp::Not,
                    expr: Box::new(expr),
                },
            });
        }
        if self.check(&TokenKind::Wait) && self.check_ident_at(1, "for") {
            self.advance(); // wait
            self.advance(); // for
            let expr = self.parse_unary()?;
            return Some(Expr {
                span: start.merge(expr.span),
                kind: ExprKind::Await(Box::new(expr)),
            });
        }
        self.parse_postfix()
    }

    fn parse_postfix(&mut self) -> Option<Expr> {
        let mut expr = self.parse_primary()?;

        loop {
            if self.eat(&TokenKind::Dot) {
                let (member, mspan) = self.parse_spaced_member_name("member or method name")?;
                if self.check(&TokenKind::LParen) && !self.peek().newline_before {
                    let args = self.parse_paren_args()?;
                    let mut final_args = args;
                    if let Some(cb) = self.try_parse_trailing_callback()? {
                        final_args.push(CallArg::positional(cb));
                    }
                    let span = expr.span.merge(self.prev_span());
                    expr = Expr {
                        kind: ExprKind::MethodCall {
                            receiver: Box::new(expr),
                            method: member,
                            args: final_args,
                            phrase_slots: None,
                        },
                        span,
                    };
                } else {
                    let span = expr.span.merge(mspan);
                    expr = Expr {
                        kind: ExprKind::FieldAccess {
                            target: Box::new(expr),
                            field: member,
                        },
                        span,
                    };
                }
                continue;
            }

            if self.check_ident("with") && self.peek_n(1).kind == TokenKind::LBrace {
                self.advance(); // with
                let (updates, end) = self.parse_record_fields_block()?;
                expr = Expr {
                    span: expr.span.merge(end),
                    kind: ExprKind::RecordUpdate {
                        base: Box::new(expr),
                        updates,
                    },
                };
                continue;
            }

            if self.check_ident("as")
                && matches!(self.peek_n(1).kind, TokenKind::StringLit(_))
            {
                self.advance(); // as
                let (target_type, end) = self.expect_string("target cast type")?;
                expr = Expr {
                    span: expr.span.merge(end),
                    kind: ExprKind::TargetCast {
                        expr: Box::new(expr),
                        target_type,
                    },
                };
                continue;
            }

            break;
        }

        Some(expr)
    }

    fn parse_primary(&mut self) -> Option<Expr> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::IntLit(v) => {
                self.advance();
                Some(Expr {
                    kind: ExprKind::IntLit(v),
                    span: tok.span,
                })
            }
            TokenKind::DecimalLit(v) => {
                self.advance();
                Some(Expr {
                    kind: ExprKind::DecimalLit(v),
                    span: tok.span,
                })
            }
            TokenKind::True => {
                self.advance();
                Some(Expr {
                    kind: ExprKind::BoolLit(true),
                    span: tok.span,
                })
            }
            TokenKind::False => {
                self.advance();
                Some(Expr {
                    kind: ExprKind::BoolLit(false),
                    span: tok.span,
                })
            }
            TokenKind::None => {
                self.advance();
                Some(Expr {
                    kind: ExprKind::NoneLit,
                    span: tok.span,
                })
            }
            TokenKind::StringLit(s) => {
                self.advance();
                Some(Expr {
                    kind: ExprKind::StringLit(s),
                    span: tok.span,
                })
            }
            TokenKind::StringStart(first) => self.parse_interpolated_string(first, tok.span),
            TokenKind::LParen => {
                self.advance();
                let inner = self.with_expr_stops(&[], |p| p.parse_expr())?;
                self.expect(&TokenKind::RParen, "')'")?;
                Some(inner)
            }
            TokenKind::LBracket => self.parse_list_lit(),
            TokenKind::LBrace => self.parse_brace_lit(),
            TokenKind::If => self.parse_if_expr(),
            TokenKind::Ask | TokenKind::Tell => self.parse_receiver_call_expr(),
            TokenKind::Do if self.peek_n(1).kind == TokenKind::LBrace => {
                self.advance(); // do
                let block = self.parse_block()?;
                Some(Expr {
                    span: tok.span.merge(block.span),
                    kind: ExprKind::Lambda {
                        params: Vec::new(),
                        body: LambdaBody::Block(block),
                    },
                })
            }
            TokenKind::Ident(_) => self.parse_ident_or_phrase_expr(),
            _ => {
                self.diagnostics.push(Diagnostic::error(
                    "E110",
                    format!("Expected expression, found {:?}", tok.kind),
                    tok.span,
                ));
                None
            }
        }
    }

    fn parse_interpolated_string(&mut self, first: String, start: Span) -> Option<Expr> {
        self.advance(); // StringStart
        let mut parts = Vec::new();
        if !first.is_empty() {
            parts.push(StringPart::Literal(first));
        }
        loop {
            let expr = self.with_expr_stops(&[], |p| p.parse_expr())?;
            parts.push(StringPart::Expr(expr));
            match self.peek().kind.clone() {
                TokenKind::StringMid(mid) => {
                    self.advance();
                    if !mid.is_empty() {
                        parts.push(StringPart::Literal(mid));
                    }
                }
                TokenKind::StringEnd(end_s) => {
                    let end_span = self.advance().span;
                    if !end_s.is_empty() {
                        parts.push(StringPart::Literal(end_s));
                    }
                    return Some(Expr {
                        kind: ExprKind::InterpolatedString(parts),
                        span: start.merge(end_span),
                    });
                }
                other => {
                    self.diagnostics.push(Diagnostic::error(
                        "E110",
                        format!("Expected closing '}}' in interpolated text, found {:?}", other),
                        self.peek().span,
                    ));
                    return None;
                }
            }
        }
    }

    fn parse_list_lit(&mut self) -> Option<Expr> {
        let start = self.expect(&TokenKind::LBracket, "'['")?.span;
        let mut items = Vec::new();
        while !self.check(&TokenKind::RBracket) && !matches!(self.peek().kind, TokenKind::Eof) {
            items.push(self.with_expr_stops(&[], |p| p.parse_expr())?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let end = self.expect(&TokenKind::RBracket, "']'")?.span;
        Some(Expr {
            kind: ExprKind::ListLit(items),
            span: start.merge(end),
        })
    }

    /// Parses `{}` (empty map), `{ "k": v, ... }` (map literal), or `{ field: val, ... }` (JS object literal).
    fn parse_brace_lit(&mut self) -> Option<Expr> {
        let start = self.expect(&TokenKind::LBrace, "'{'")?.span;
        if self.eat(&TokenKind::RBrace) {
            return Some(Expr {
                kind: ExprKind::MapLit(Vec::new()),
                span: start.merge(self.prev_span()),
            });
        }

        // Object literal when key is a bare identifier (e.g. `{ controllers: [...], logger: false, port }`)
        let is_object = matches!(self.peek().kind, TokenKind::Ident(_))
            && matches!(
                self.peek_n(1).kind,
                TokenKind::Colon | TokenKind::Comma | TokenKind::RBrace
            );
        if is_object {
            let mut entries = Vec::new();
            while !self.check(&TokenKind::RBrace) && !matches!(self.peek().kind, TokenKind::Eof) {
                let (key, kspan) = self.expect_ident("property name")?;
                let val = if self.eat(&TokenKind::Colon) {
                    self.with_expr_stops(&[], |p| p.parse_expr())?
                } else {
                    Expr {
                        kind: ExprKind::Ident(key.clone()),
                        span: kspan,
                    }
                };
                entries.push((key, val));
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
            return Some(Expr {
                kind: ExprKind::ObjectLit(entries),
                span: start.merge(end),
            });
        }

        // Map literal `{ key: val, ... }`
        let mut entries = Vec::new();
        while !self.check(&TokenKind::RBrace) && !matches!(self.peek().kind, TokenKind::Eof) {
            let k = self.with_expr_stops(&[], |p| p.parse_expr())?;
            self.expect(&TokenKind::Colon, "':'")?;
            let v = self.with_expr_stops(&[], |p| p.parse_expr())?;
            entries.push((k, v));
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
        Some(Expr {
            kind: ExprKind::MapLit(entries),
            span: start.merge(end),
        })
    }

    fn parse_if_expr(&mut self) -> Option<Expr> {
        let start = self.expect(&TokenKind::If, "'if'")?.span;
        let condition = self.parse_expr_no_struct_lit()?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let then_expr = self.parse_expr()?;
        self.expect(&TokenKind::RBrace, "'}'")?;
        self.expect(&TokenKind::Else, "'else'")?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let else_expr = self.parse_expr()?;
        let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
        Some(Expr {
            kind: ExprKind::IfExpr {
                condition: Box::new(condition),
                then_expr: Box::new(then_expr),
                else_expr: Box::new(else_expr),
            },
            span: start.merge(end),
        })
    }

    /// `ask <receiver> to <method phrase> [then <method phrase>...] [with (...) { ... } | do { ... }]`
    /// `tell <receiver> to <method phrase> [then <method phrase>...] [with (...) { ... } | do { ... }]`
    fn parse_receiver_call_expr(&mut self) -> Option<Expr> {
        let start = self.advance().span; // ask | tell
        let mut current = self.with_expr_stops(&["to"], |p| p.parse_postfix())?;
        self.expect_ident_word("to")?;

        loop {
            let (method_name, phrase_slots, mut args) = self.parse_method_phrase_call()?;
            if let Some(cb) = self.try_parse_trailing_callback()? {
                args.push(CallArg::positional(cb));
            }
            let span = start.merge(self.prev_span());
            current = Expr {
                kind: ExprKind::MethodCall {
                    receiver: Box::new(current),
                    method: method_name,
                    args,
                    phrase_slots,
                },
                span,
            };

            // Chain with `then <method>(...)` (but NOT `then transform/try/recover/change error`)
            if self.check(&TokenKind::Then)
                && !self.check_ident_at(1, "transform")
                && !self.check_ident_at(1, "try")
                && !self.check_ident_at(1, "recover")
                && !(self.check_ident_at(1, "change") && self.check_ident_at(2, "error"))
            {
                self.advance(); // then
                continue;
            }
            break;
        }

        Some(current)
    }

    fn parse_method_phrase_call(&mut self) -> Option<MethodPhraseCall> {
        let (first_word, _) = self.expect_member_word("method name")?;
        let mut first_words = vec![first_word];
        while !self.peek().newline_before && !self.is_expr_word_stopper(0) {
            let TokenKind::Ident(_) = &self.peek().kind else {
                break;
            };
            if let TokenKind::Ident(w) = self.advance().kind {
                first_words.push(w);
            }
        }

        let mut args = self.parse_paren_args()?;
        let mut slots = vec![first_words];

        while !self.peek().newline_before && self.has_following_call_slot() {
            let slot_words = self.consume_call_slot_words();
            let slot_args = self.parse_paren_args()?;
            slots.push(slot_words);
            args.extend(slot_args);
        }

        let method_name = canonicalize_phrase_head(&slots[0], !args.is_empty());
        let phrase_slots = if slots.len() > 1 || slots[0].len() > 1 {
            Some(slots)
        } else {
            None
        };
        Some((method_name, phrase_slots, args))
    }

    fn parse_inline_with_lambda(&mut self) -> Option<Expr> {
        let start = self.expect_ident_word("with")?;
        let params = self.parse_lambda_params()?;
        let body = self.parse_lambda_body()?;
        Some(Expr {
            span: start.merge(self.prev_span()),
            kind: ExprKind::Lambda { params, body },
        })
    }

    fn try_parse_trailing_callback(&mut self) -> Option<Option<Expr>> {
        if self.is_trailing_with_callback_at(0) {
            let lam = self.parse_inline_with_lambda()?;
            return Ok::<_, ()>(Some(lam)).ok();
        }
        if self.check(&TokenKind::Do) && self.peek_n(1).kind == TokenKind::LBrace {
            let start = self.advance().span; // do
            let block = self.parse_block()?;
            return Some(Some(Expr {
                span: start.merge(block.span),
                kind: ExprKind::Lambda {
                    params: Vec::new(),
                    body: LambdaBody::Block(block),
                },
            }));
        }
        Some(None)
    }

    fn parse_lambda_params(&mut self) -> Option<Vec<LambdaParam>> {
        self.expect(&TokenKind::LParen, "'('")?;
        let mut params = Vec::new();
        while !self.check(&TokenKind::RParen) && !matches!(self.peek().kind, TokenKind::Eof) {
            let (name, span) = self.parse_spaced_name("parameter name", &[])?;
            let ty = if self.eat(&TokenKind::Colon) {
                Some(self.parse_type_expr()?)
            } else {
                None
            };
            params.push(LambdaParam { name, ty, span });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(&TokenKind::RParen, "')'")?;
        Some(params)
    }

    fn parse_lambda_body(&mut self) -> Option<LambdaBody> {
        let block = self.parse_block()?;
        if block.stmts.len() == 1
            && let StmtKind::Expr(expr) = &block.stmts[0].kind
        {
            return Some(LambdaBody::Expr(Box::new(expr.clone())));
        }
        Some(LambdaBody::Block(block))
    }

    fn parse_ident_or_phrase_expr(&mut self) -> Option<Expr> {
        let start = self.peek().span;

        // Inline lambda: `with (x) { ... }`
        if self.is_trailing_with_callback_at(0) {
            return self.parse_inline_with_lambda();
        }

        // `new Type(...)`
        if self.check_ident("new") && !matches!(self.peek_n(1).kind, TokenKind::LParen) {
            self.advance();
            let (tname, tspan) = self.parse_spaced_name("class name", &[])?;
            let mut callee = Expr {
                kind: ExprKind::Ident(tname),
                span: tspan,
            };
            while self.eat(&TokenKind::Dot) {
                let (m, msp) = self.expect_member_word("member name")?;
                callee = Expr {
                    span: callee.span.merge(msp),
                    kind: ExprKind::FieldAccess {
                        target: Box::new(callee),
                        field: m,
                    },
                };
            }
            let args = self.parse_paren_args()?;
            return Some(Expr {
                span: start.merge(self.prev_span()),
                kind: ExprKind::New {
                    callee: Box::new(callee),
                    args,
                },
            });
        }

        // Built-in plain-English collection/utility phrases:
        // `length of (x)`
        if self.check_ident("length")
            && self.check_ident_at(1, "of")
            && self.peek_n(2).kind == TokenKind::LParen
        {
            self.advance();
            self.advance();
            let arg = self.parse_single_paren_expr()?;
            return Some(Expr {
                span: start.merge(self.prev_span()),
                kind: ExprKind::LengthOf(Box::new(arg)),
            });
        }

        // `first of (items)` -> `ItemAt { index: 0, list: items }`
        if self.check_ident("first")
            && self.check_ident_at(1, "of")
            && self.peek_n(2).kind == TokenKind::LParen
        {
            self.advance();
            self.advance();
            let list = self.parse_single_paren_expr()?;
            let sp = start.merge(self.prev_span());
            return Some(Expr {
                kind: ExprKind::ItemAt {
                    index: Box::new(Expr {
                        kind: ExprKind::IntLit(0),
                        span: start,
                    }),
                    list: Box::new(list),
                },
                span: sp,
            });
        }

        // `item at (idx) in (list)`
        if self.check_ident("item")
            && self.check_ident_at(1, "at")
            && self.peek_n(2).kind == TokenKind::LParen
        {
            self.advance();
            self.advance();
            let index = self.parse_single_paren_expr()?;
            self.expect_ident_word("in")?;
            let list = self.parse_single_paren_expr()?;
            return Some(Expr {
                span: start.merge(self.prev_span()),
                kind: ExprKind::ItemAt {
                    index: Box::new(index),
                    list: Box::new(list),
                },
            });
        }

        // `value for (key) in (map)`
        if self.check_ident("value")
            && self.check_ident_at(1, "for")
            && self.peek_n(2).kind == TokenKind::LParen
        {
            self.advance();
            self.advance();
            let key = self.parse_single_paren_expr()?;
            self.expect_ident_word("in")?;
            let map = self.parse_single_paren_expr()?;
            return Some(Expr {
                span: start.merge(self.prev_span()),
                kind: ExprKind::ValueAt {
                    key: Box::new(key),
                    map: Box::new(map),
                },
            });
        }

        // `keys of (map)`
        if self.check_ident("keys")
            && self.check_ident_at(1, "of")
            && self.peek_n(2).kind == TokenKind::LParen
        {
            self.advance();
            self.advance();
            let map = self.parse_single_paren_expr()?;
            return Some(self.make_builtin_call("keys_of", vec![map], start));
        }

        // `text of (val)`
        if self.check_ident("text")
            && self.check_ident_at(1, "of")
            && self.peek_n(2).kind == TokenKind::LParen
        {
            self.advance();
            self.advance();
            let val = self.parse_single_paren_expr()?;
            return Some(self.make_builtin_call("to_text", vec![val], start));
        }

        // `parse whole from (raw)`
        if self.check_ident("parse")
            && self.check_ident_at(1, "whole")
            && self.check_ident_at(2, "from")
            && self.peek_n(3).kind == TokenKind::LParen
        {
            self.advance();
            self.advance();
            self.advance();
            let raw = self.parse_single_paren_expr()?;
            return Some(self.make_builtin_call("parse_int", vec![raw], start));
        }

        // `parse decimal from (raw)`
        if self.check_ident("parse")
            && self.check_ident_at(1, "decimal")
            && self.check_ident_at(2, "from")
            && self.peek_n(3).kind == TokenKind::LParen
        {
            self.advance();
            self.advance();
            self.advance();
            let raw = self.parse_single_paren_expr()?;
            return Some(self.make_builtin_call("parse_float", vec![raw], start));
        }

        // `divide (a) by (b)`
        if self.check_ident("divide") && self.peek_n(1).kind == TokenKind::LParen {
            self.advance();
            let a = self.parse_single_paren_expr()?;
            self.expect_ident_word("by")?;
            let b = self.parse_single_paren_expr()?;
            return Some(self.make_builtin_call("safe_divide", vec![a, b], start));
        }

        // `all ok from (list)`
        if self.check_ident("all")
            && self.check_ident_at(1, "ok")
            && self.check_ident_at(2, "from")
            && self.peek_n(3).kind == TokenKind::LParen
        {
            self.advance();
            self.advance();
            self.advance();
            let list = self.parse_single_paren_expr()?;
            return Some(self.make_builtin_call("all_ok", vec![list], start));
        }

        // Collect spaced identifier words on the same line
        let mut words = Vec::new();
        let mut span = start;
        while !self.is_expr_word_stopper(0) {
            if !words.is_empty() && self.peek().newline_before {
                break;
            }
            let TokenKind::Ident(_) = &self.peek().kind else {
                break;
            };
            let tok = self.advance();
            span = span.merge(tok.span);
            if let TokenKind::Ident(w) = tok.kind {
                words.push(w);
            }
        }
        if words.is_empty() {
            let tok = self.peek().clone();
            self.diagnostics.push(Diagnostic::error(
                "E110",
                format!("Expected expression, found {:?}", tok.kind),
                tok.span,
            ));
            return None;
        }

        // Case 1: Action / mixfix phrase call `...(...) [slot(...)]*`
        if self.check(&TokenKind::LParen) && !self.peek().newline_before {
            let mut args = self.parse_paren_args()?;
            let mut slots = vec![words];

            while !self.peek().newline_before && self.has_following_call_slot() {
                let slot_words = self.consume_call_slot_words();
                let slot_args = self.parse_paren_args()?;
                slots.push(slot_words);
                args.extend(slot_args);
            }

            if let Some(cb) = self.try_parse_trailing_callback()? {
                args.push(CallArg::positional(cb));
            }

            let callee_name = canonicalize_phrase_head(&slots[0], !args.is_empty());
            let phrase_slots = if slots.len() > 1 || slots[0].len() > 1 {
                Some(slots)
            } else {
                None
            };
            return Some(Expr {
                span: start.merge(self.prev_span()),
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident(callee_name),
                        span,
                    }),
                    args,
                    phrase_slots,
                },
            });
        }

        // Case 2: Record literal `Line Item { title: ..., cents: ..., quantity: ... }`
        if self.allow_struct_lit
            && self.check(&TokenKind::LBrace)
            && words[0].chars().next().is_some_and(|c| c.is_ascii_uppercase())
        {
            let (fields, end) = self.parse_record_fields_block()?;
            return Some(Expr {
                kind: ExprKind::RecordLit {
                    name: canonicalize_words(&words),
                    fields,
                },
                span: start.merge(end),
            });
        }

        // Case 3: Plain variable, type name, or function reference
        Some(Expr {
            kind: ExprKind::Ident(canonicalize_words(&words)),
            span,
        })
    }

    fn make_builtin_call(&self, name: &str, args: Vec<Expr>, start: Span) -> Expr {
        let sp = start.merge(self.prev_span());
        Expr {
            kind: ExprKind::Call {
                callee: Box::new(Expr {
                    kind: ExprKind::Ident(name.to_string()),
                    span: start,
                }),
                args: args.into_iter().map(CallArg::positional).collect(),
                phrase_slots: None,
            },
            span: sp,
        }
    }

    fn parse_single_paren_expr(&mut self) -> Option<Expr> {
        self.expect(&TokenKind::LParen, "'('")?;
        let e = self.with_expr_stops(&[], |p| p.parse_expr())?;
        self.expect(&TokenKind::RParen, "')'")?;
        Some(e)
    }

    fn parse_paren_args(&mut self) -> Option<Vec<CallArg>> {
        self.expect(&TokenKind::LParen, "'('")?;
        let mut args = Vec::new();
        while !self.check(&TokenKind::RParen) && !matches!(self.peek().kind, TokenKind::Eof) {
            args.push(self.with_expr_stops(&[], |p| p.parse_call_arg())?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(&TokenKind::RParen, "')'")?;
        Some(args)
    }

    fn parse_call_arg(&mut self) -> Option<CallArg> {
        let start = self.peek().span;
        // Support optional named arg `name: expr` when unambiguous (`Ident+ Colon`)
        if self.is_named_call_arg() {
            let (name, nspan) = self.parse_spaced_name("argument name", &[])?;
            self.expect(&TokenKind::Colon, "':'")?;
            let value = self.parse_expr()?;
            return Some(CallArg {
                name: Some((name, nspan)),
                span: start.merge(value.span),
                value,
            });
        }
        let value = self.parse_expr()?;
        Some(CallArg::positional(value))
    }

    fn is_named_call_arg(&self) -> bool {
        let mut i = 0usize;
        let mut seen = false;
        loop {
            let tok = self.peek_n(i);
            if i > 0 && tok.newline_before {
                return false;
            }
            match &tok.kind {
                TokenKind::Ident(_) => {
                    seen = true;
                    i += 1;
                }
                TokenKind::Colon => return seen,
                _ => return false,
            }
        }
    }

    /// True if the upcoming same-line `Ident` words start a mixfix call continuation slot
    /// (e.g. `to (subtotal)`, `with (items)`, `using (discount)`, `up to (max requests)`),
    /// excluding `with (...) {` trailing callbacks and `as "..."` casts.
    fn has_following_call_slot(&self) -> bool {
        if self.is_trailing_with_callback_at(0) {
            return false;
        }
        if self.check_ident("as") && matches!(self.peek_n(1).kind, TokenKind::StringLit(_)) {
            return false;
        }
        if self.check_ident("with") && self.peek_n(1).kind == TokenKind::LBrace {
            return false;
        }
        let mut i = 0usize;
        let mut count = 0usize;
        loop {
            let tok = self.peek_n(i);
            if tok.newline_before {
                return false;
            }
            match &tok.kind {
                TokenKind::Ident(w)
                    if !matches!(
                        w.as_str(),
                        "returning" | "emitting" | "fails" | "otherwise"
                    ) =>
                {
                    count += 1;
                    i += 1;
                }
                TokenKind::LParen => return count > 0,
                _ => return false,
            }
        }
    }

    fn consume_call_slot_words(&mut self) -> Vec<String> {
        let mut words = Vec::new();
        while !self.check(&TokenKind::LParen) && !matches!(self.peek().kind, TokenKind::Eof) {
            if let TokenKind::Ident(w) = self.advance().kind {
                words.push(w);
            } else {
                break;
            }
        }
        words
    }

    fn parse_record_fields_block(&mut self) -> Option<(Vec<FieldInit>, Span)> {
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut fields = Vec::new();
        while !self.check(&TokenKind::RBrace) && !matches!(self.peek().kind, TokenKind::Eof) {
            let (fname, fspan) = self.parse_spaced_name("field name", &[])?;
            let val = if self.eat(&TokenKind::Colon) {
                self.with_expr_stops(&[], |p| p.parse_expr())?
            } else {
                Expr {
                    kind: ExprKind::Ident(fname.clone()),
                    span: fspan,
                }
            };
            fields.push((fname, val, fspan));
            self.eat(&TokenKind::Comma);
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
        Some((fields, end))
    }
}
