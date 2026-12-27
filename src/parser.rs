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
        self.bump();
        tok
    }

    /// Moves past the current token without cloning its text and returns its span.
    fn bump(&mut self) -> Span {
        let tok = self.peek();
        let span = tok.span;
        if !matches!(tok.kind, TokenKind::Eof) {
            self.pos += 1;
        }
        span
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
            self.bump();
            true
        } else {
            false
        }
    }

    fn eat_ident(&mut self, word: &str) -> bool {
        if self.check_ident(word) {
            self.bump();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, kind: &TokenKind, expected: &str) -> Option<Span> {
        if self.check(kind) {
            Some(self.bump())
        } else {
            let found = self.peek().clone();
            let mut diag = Diagnostic::error(
                "E110",
                format!("Expected {}, found {:?}", expected, found.kind),
                found.span,
            );
            if matches!(found.kind, TokenKind::Ident(_)) && !found.newline_before {
                diag = diag.with_hint(
                    "Clarity identifiers cannot contain spaces — use camelCase (e.g. 'totalCents') or PascalCase (e.g. 'LineItem')",
                );
            }
            self.diagnostics.push(diag);
            None
        }
    }

    fn expect_ident_word(&mut self, word: &str) -> Option<Span> {
        if self.check_ident(word) {
            Some(self.bump())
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
                let span = self.bump();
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
            let span = self.bump();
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
                let span = self.bump();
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

    /// Reads a single `Ident` token (Clarity identifiers use `camelCase`/`PascalCase`
    /// and do not allow spaces).
    fn parse_spaced_words(&mut self, what: &str, _stop_words: &[&str]) -> Option<(Vec<String>, Span)> {
        let (first, span) = self.expect_ident(what)?;
        Some((vec![first], span))
    }

    fn parse_spaced_name(&mut self, what: &str, _stop_words: &[&str]) -> Option<(String, Span)> {
        self.expect_ident(what)
    }

    /// Reads a single member/field/variant token right after `.`.
    /// Accepts keywords too so `Discount.none` and host APIs (`std.env.var`, `app.set`) work.
    fn parse_spaced_member_name(&mut self, what: &str) -> Option<(String, Span)> {
        self.expect_member_word(what)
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
            || self.check_ident_at(i, "returning")
            || self.check_ident_at(i, "returns")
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
            "returning" | "returns" | "emitting" | "fails" | "otherwise" => true,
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
            || (self.check_ident("transpile")
                && (self.check_ident_at(1, "from")
                    || ((self.check_ident_at(1, "wasm") || self.check_ident_at(1, "native"))
                        && self.check_ident_at(2, "from"))))
            || self.check_ident("pub")
            || self.check_ident("retryable")
            || self.check_ident("pure")
            || self.check_ident("fn")
            || self.check_ident("function")
            || self.check_ident("type")
            || self.check_ident("model")
            || (self.check_ident("property")
                && matches!(self.peek_n(1).kind, TokenKind::StringLit(_)))
            || (self.check_ident("test")
                && matches!(self.peek_n(1).kind, TokenKind::StringLit(_)))
            || (self.check_ident("skip")
                && self.check_ident_at(1, "test")
                && matches!(self.peek_n(2).kind, TokenKind::StringLit(_)))
            || self.check_ident("to")
            || (self.check_ident("stream")
                && (self.check_ident_at(1, "to")
                    || self.check_ident_at(1, "fn")
                    || self.check_ident_at(1, "function")))
            || (self.check_ident("marked") && self.check_ident_at(1, "with"))
    }

    fn synchronize_top_level(&mut self) {
        while !self.is_top_level_start() {
            self.bump();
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
        let mut c_externs = Vec::new();
        let mut aliases = Vec::new();
        let mut records = Vec::new();
        let mut choices = Vec::new();
        let mut classes = Vec::new();
        let mut capabilities = Vec::new();
        let mut models = Vec::new();
        let mut properties = Vec::new();
        let mut tests = Vec::new();
        let mut functions = Vec::new();

        while !matches!(self.peek().kind, TokenKind::Eof) {
            self.eat(&TokenKind::Semicolon);
            if matches!(self.peek().kind, TokenKind::Eof) {
                break;
            }

            if self.check_ident("use") || self.check_ident("import") {
                let tok = self.advance();
                self.diagnostics.push(
                    Diagnostic::error("E110", "Use 'from ... use { ... }' for imports", tok.span)
                        .with_hint(
                            "Example: 'from \"./pricing\" use { LineItem }' or 'from typescript \"hono\" use { Hono }'",
                        ),
                );
                self.synchronize_top_level();
                continue;
            }

            if self.check_ident("transpile")
                && (self.check_ident_at(1, "from")
                    || ((self.check_ident_at(1, "wasm") || self.check_ident_at(1, "native"))
                        && self.check_ident_at(2, "from")))
            {
                if let Some(imp) = self.parse_transpile_from_decl() {
                    imports.push(imp);
                }
                continue;
            }

            if self.check_ident("from") {
                self.parse_from_decl(&mut imports, &mut externals, &mut c_externs, &mut records);
                continue;
            }

            let mut decorators = Vec::new();
            while self.check_ident("marked") && self.check_ident_at(1, "with") {
                self.bump(); // marked
                self.bump(); // with
                if let Some(dec) = self.parse_decorator_call() {
                    decorators.push(dec);
                }
            }

            let public = self.eat(&TokenKind::Public) || self.eat_ident("pub");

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
            } else if self.check_ident("linear")
                && (self.peek_n(1).kind == TokenKind::Record
                    || self.peek_n(1).kind == TokenKind::Choice)
            {
                self.bump();
                if self.check(&TokenKind::Record) {
                    if let Some(rec) = self.parse_record_decl(public, true) {
                        records.push(rec);
                    } else {
                        self.synchronize_top_level();
                    }
                } else if let Some(ch) = self.parse_choice_decl(public, true) {
                    choices.push(ch);
                } else {
                    self.synchronize_top_level();
                }
            } else if self.check(&TokenKind::Record) {
                if let Some(rec) = self.parse_record_decl(public, false) {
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
                if let Some(ch) = self.parse_choice_decl(public, false) {
                    choices.push(ch);
                } else {
                    self.synchronize_top_level();
                }
            } else if self.check_ident("capability") {
                if let Some(cap) = self.parse_capability_decl(public) {
                    capabilities.push(cap);
                } else {
                    self.synchronize_top_level();
                }
            } else if self.check_ident("model") {
                if let Some(m) = self.parse_model_decl(public) {
                    models.push(m);
                } else {
                    self.synchronize_top_level();
                }
            } else if self.check_ident("property")
                && matches!(self.peek_n(1).kind, TokenKind::StringLit(_))
            {
                if let Some(prop) = self.parse_property_decl() {
                    properties.push(prop);
                } else {
                    self.synchronize_top_level();
                }
            } else if (self.check_ident("test")
                && matches!(self.peek_n(1).kind, TokenKind::StringLit(_)))
                || (self.check_ident("skip")
                    && self.check_ident_at(1, "test")
                    && matches!(self.peek_n(2).kind, TokenKind::StringLit(_)))
            {
                if let Some(t) = self.parse_test_decl() {
                    tests.push(t);
                } else {
                    self.synchronize_top_level();
                }
            } else if self.check(&TokenKind::Async)
                || self.check_ident("retryable")
                || self.check_ident("pure")
                || self.check_ident("stream")
                || self.check_ident("fn")
                || self.check_ident("function")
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
                self.bump();
                self.synchronize_top_level();
            }
        }

        // Synthesize compile-time `derives Json, Eq, Show, SqlRow, Cli` helpers for records
        // and `derives HttpApi` helpers for capabilities.
        let mut derived_fns = synthesize_record_derives(&records, &functions);
        functions.append(&mut derived_fns);
        let mut cap_derived_fns = synthesize_capability_derives(&capabilities, &functions);
        functions.append(&mut cap_derived_fns);

        Module {
            file: self.file,
            name,
            name_span,
            imports,
            externals,
            c_externs,
            aliases,
            records,
            choices,
            classes,
            capabilities,
            models,
            properties,
            tests,
            functions,
        }
    }

    // --- Imports & Host Packages (`from ...`) ---

    fn parse_from_decl(
        &mut self,
        imports: &mut Vec<ImportDecl>,
        externals: &mut Vec<ExternalPackageDecl>,
        c_externs: &mut Vec<CExternDecl>,
        records: &mut Vec<RecordDecl>,
    ) {
        let start = self.bump(); // `from`
        if self.check_ident("c") || self.check_ident("C") {
            self.bump();
            if let Some(cdecl) = self.parse_c_extern_rest(start) {
                records.extend(cdecl.records.iter().cloned());
                c_externs.push(cdecl);
            }
        } else if let TokenKind::StringLit(ref path) = self.peek().kind {
            if is_local_native_path(path)
                && let Some(target) = infer_target_from_file_ext(path)
            {
                if let Some(ext) = self.parse_external_package_after_target(start, target) {
                    externals.push(ext);
                }
            } else if let Some(imp) = self.parse_local_import_rest(start) {
                imports.push(imp);
            }
        } else if let Some(ext) = self.parse_external_package_rest(start) {
            externals.push(ext);
        }
    }

    /// Parses a direct native C ABI shared-library declaration:
    /// ```clarity
    /// from c "libc.so.6" {
    ///     function abs(x: Integer) returns Integer
    ///     function strlen(s: Text) returns Integer
    ///     function getpid() returns Integer as currentPid
    /// }
    /// ```
    fn parse_c_extern_rest(&mut self, start: Span) -> Option<CExternDecl> {
        let (library, _) = self.expect_string("C library name (e.g. \"libc.so.6\" or \"libm.so.6\")")?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut c_records = Vec::new();
        let mut functions = Vec::new();
        while !self.check(&TokenKind::RBrace) && !matches!(self.peek().kind, TokenKind::Eof) {
            self.eat(&TokenKind::Semicolon);
            if self.check(&TokenKind::RBrace) {
                break;
            }
            let fn_start = self.peek().span;
            let rec_pub = self.eat(&TokenKind::Public) || self.eat_ident("pub");
            if self.check(&TokenKind::Record) {
                if let Some(rec) = self.parse_record_decl(rec_pub, false) {
                    c_records.push(rec);
                }
                continue;
            }
            if rec_pub {
                let found = self.peek().clone();
                self.diagnostics.push(Diagnostic::error(
                    "E110",
                    format!("Expected 'record' after 'public' in C FFI block, found {:?}", found.kind),
                    found.span,
                ));
                continue;
            }
            if !(self.eat_ident("function") || self.eat_ident("fn") || self.eat_ident("to")) {
                let found = self.peek().clone();
                self.diagnostics.push(Diagnostic::error(
                    "E110",
                    format!("Expected 'record', 'function', or 'fn' in C FFI block, found {:?}", found.kind),
                    found.span,
                ));
                while !self.check(&TokenKind::RBrace)
                    && !matches!(self.peek().kind, TokenKind::Eof)
                    && !self.peek().newline_before
                {
                    self.bump();
                }
                continue;
            }
            let (first_name, name_span) = self.expect_ident("C function name")?;
            self.expect(&TokenKind::LParen, "'('")?;
            let mut params = Vec::new();
            let mut is_variadic = false;
            while !self.check(&TokenKind::RParen) && !matches!(self.peek().kind, TokenKind::Eof) {
                if self.eat(&TokenKind::DotDotDot) {
                    is_variadic = true;
                    self.eat(&TokenKind::Comma);
                    break;
                }
                let (pname, pspan) = self.expect_ident("parameter name")?;
                self.expect(&TokenKind::Colon, "':'")?;
                let pty = self.parse_type_expr()?;
                let end_span = pty.span;
                params.push(ParamDecl {
                    name: pname,
                    ty: pty,
                    decorators: Vec::new(),
                    span: pspan.merge(end_span),
                });
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            let rparen = self.expect(&TokenKind::RParen, "')'")?;
            let (return_type, mut fn_end) = if self.eat(&TokenKind::Arrow)
                || self.eat_ident("returns")
                || self.eat_ident("returning")
            {
                let rt = self.parse_type_expr()?;
                let sp = rt.span;
                (rt, sp)
            } else {
                (
                    TypeExpr {
                        kind: TypeExprKind::Named("Nothing".to_string()),
                        span: rparen,
                    },
                    rparen,
                )
            };
            let (name, symbol) = if self.eat_ident("as") {
                if let TokenKind::StringLit(ref sym) = self.peek().kind {
                    let sym = sym.clone();
                    fn_end = self.bump();
                    (first_name, sym)
                } else {
                    let (alias, sp) = self.expect_ident("local alias name")?;
                    fn_end = sp;
                    (alias, first_name)
                }
            } else {
                (first_name.clone(), first_name)
            };
            let _ = name_span;
            functions.push(CExternFn {
                name,
                symbol,
                params,
                is_variadic,
                return_type,
                span: fn_start.merge(fn_end),
            });
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Some(CExternDecl {
            library,
            records: c_records,
            functions,
            span: start.merge(end),
        })
    }

    fn parse_transpile_from_decl(&mut self) -> Option<ImportDecl> {
        let start = self.bump(); // `transpile`
        let allow_wasm = self.eat_ident("wasm");
        let allow_native = !allow_wasm && self.eat_ident("native");
        self.expect_ident_word("from")?;
        let source_target = if !matches!(self.peek().kind, TokenKind::StringLit(_)) {
            let (target_word, target_span) =
                self.expect_ident("source language (typescript, go, or rust)")?;
            let Some(t) = Target::parse_name(&target_word) else {
                self.diagnostics.push(
                    Diagnostic::error(
                        "E113",
                        format!("Unknown source language '{}'", target_word),
                        target_span,
                    )
                    .with_hint("Supported source languages are 'typescript', 'go', and 'rust'"),
                );
                return None;
            };
            Some(t)
        } else {
            None
        };
        self.parse_local_import_rest_with_flags(start, true, allow_wasm, allow_native, source_target)
    }

    fn parse_local_import_rest(&mut self, start: Span) -> Option<ImportDecl> {
        self.parse_local_import_rest_with_flags(start, false, false, false, None)
    }

    fn parse_local_import_rest_with_flags(
        &mut self,
        start: Span,
        transpile: bool,
        allow_wasm: bool,
        allow_native: bool,
        source_target: Option<Target>,
    ) -> Option<ImportDecl> {
        let (path, _) = self.expect_string("module path")?;
        self.expect_ident_word("use")?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut items = Vec::new();
        while !self.check(&TokenKind::RBrace) && !matches!(self.peek().kind, TokenKind::Eof) {
            let item_start = self.peek().span;
            let type_only = self.check_ident("type")
                && matches!(self.peek_n(1).kind, TokenKind::Ident(_));
            if type_only {
                self.bump();
            }
            let (name, span) = if matches!(self.peek().kind, TokenKind::Set) {
                let sp = self.bump();
                ("set".to_string(), sp)
            } else {
                self.parse_spaced_name("imported item name", &["as"])?
            };
            let alias = if self.eat_ident("as") {
                Some(self.parse_spaced_name("import alias", &[])?.0)
            } else {
                None
            };
            items.push(ImportedItem {
                name,
                alias,
                type_only,
                span: item_start.merge(span),
            });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Some(ImportDecl {
            path,
            items,
            transpile,
            allow_wasm,
            allow_native,
            source_target,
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
        self.parse_external_package_after_target(start, target)
    }

    fn parse_external_package_after_target(
        &mut self,
        start: Span,
        target: Target,
    ) -> Option<ExternalPackageDecl> {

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
                end = self.expect(&TokenKind::RBracket, "']'")?;
            } else if self.eat_ident("traits") {
                self.expect(&TokenKind::LBracket, "'['")?;
                while !self.check(&TokenKind::RBracket) && !matches!(self.peek().kind, TokenKind::Eof) {
                    let (t, _) = self.expect_string("Rust trait path")?;
                    rust_traits.push(t);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                end = self.expect(&TokenKind::RBracket, "']'")?;
            } else {
                break;
            }
        }

        // Form 1: `from ts "express" use default as express`
        if self.check_ident("use") && self.check_ident_at(1, "default") {
            self.bump(); // use
            self.bump(); // default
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
            end = self.expect(&TokenKind::RBrace, "'}'")?;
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
                        self.bump();
                    }
                }
            }
            end = self.expect(&TokenKind::RBrace, "'}'")?;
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
        let kind = if self.eat_ident("fn") || self.eat_ident("function") || self.eat_ident("to") {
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
                    format!("Expected external binding ('type', 'fn', 'to', 'new', 'method', or 'property'), found {:?}", found.kind),
                    found.span,
                ),
            );
            return None;
        };

        let (name, phrase_slots, params) = self.parse_external_phrase_signature()?;
        let (return_type, fallible_text) = if self.eat(&TokenKind::Arrow)
            || self.eat_ident("returning")
            || self.eat_ident("returns")
        {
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
        let stop = &["returning", "returns", "as"];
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

    /// Checks whether a single same-line connector `Ident` (excluding `stop`) is followed directly by `(`.
    fn has_following_phrase_slot(&self, stop: &[&str]) -> bool {
        let tok0 = self.peek_n(0);
        let tok1 = self.peek_n(1);
        if tok0.newline_before || tok1.newline_before {
            return false;
        }
        matches!(&tok0.kind, TokenKind::Ident(w) if !stop.contains(&w.as_str()))
            && tok1.kind == TokenKind::LParen
    }

    // --- Records, Type Aliases, Choices, Classes ---

    fn parse_optional_decl_type_params(&mut self) -> Vec<String> {
        let mut params = Vec::new();
        if !self.peek().newline_before && self.eat(&TokenKind::Lt) {
            while !self.check(&TokenKind::Gt) && !matches!(self.peek().kind, TokenKind::Eof) {
                if let Some((tp, _)) = self.expect_ident("type parameter") {
                    params.push(tp);
                }
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            let _ = self.expect(&TokenKind::Gt, "'>'");
            return params;
        }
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
        if !self.peek().newline_before && self.eat(&TokenKind::Lt) {
            while !self.check(&TokenKind::Gt) && !matches!(self.peek().kind, TokenKind::Eof) {
                if let Some((tp, _)) = self.expect_ident("type parameter") {
                    params.push(tp);
                }
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            let _ = self.expect(&TokenKind::Gt, "'>'");
            return params;
        }
        if !self.peek().newline_before && self.check_ident("for") && self.check_ident_at(1, "any") {
            self.bump(); // for
            self.bump(); // any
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

    fn parse_record_decl(&mut self, public: bool, is_linear: bool) -> Option<RecordDecl> {
        let start = self.expect(&TokenKind::Record, "'record'")?;
        let (name, _) = self.parse_spaced_name("record name", &["of", "derives", "deriving"])?;
        let type_params = self.parse_optional_decl_type_params();
        let mut derives = Vec::new();
        if self.eat_ident("derives") || self.eat_ident("deriving") {
            let mut expect_more = true;
            while expect_more {
                let Some((trait_name, tspan)) =
                    self.expect_ident("derive trait (Json, Eq, Show, SqlRow, Cli)")
                else {
                    break;
                };
                match trait_name.as_str() {
                    "Json" | "Eq" | "Show" | "SqlRow" | "Cli" => {
                        if !derives.contains(&trait_name) {
                            derives.push(trait_name);
                        }
                    }
                    _ => {
                        self.diagnostics.push(
                            Diagnostic::error(
                                "E114",
                                format!(
                                    "Unknown derive trait '{trait_name}'. Supported traits: Json, Eq, Show, SqlRow, Cli"
                                ),
                                tspan,
                            ),
                        );
                    }
                }
                expect_more = self.eat(&TokenKind::Comma);
            }
        }
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut fields = Vec::new();
        let mut invariants = Vec::new();
        while !self.check(&TokenKind::RBrace) && !matches!(self.peek().kind, TokenKind::Eof) {
            if self.check_ident("invariant") && self.peek_n(1).kind != TokenKind::Colon {
                let istart = self.bump();
                let label = if matches!(self.peek().kind, TokenKind::StringLit(_))
                    && self.peek_n(1).kind == TokenKind::Colon
                {
                    let (lbl, _) = self.expect_string("invariant label")?;
                    self.bump(); // ':'
                    Some(lbl)
                } else {
                    None
                };
                let expr = self.parse_expr_no_struct_lit()?;
                let span = istart.merge(expr.span);
                invariants.push(ContractClause { label, expr, span });
                self.eat(&TokenKind::Comma);
                self.eat(&TokenKind::Semicolon);
                continue;
            }
            let (fname, fspan) = self.expect_member_word("field name")?;
            self.expect(&TokenKind::Colon, "':'")?;
            let ty = self.parse_type_expr()?;
            fields.push(FieldDecl {
                name: fname,
                ty,
                span: fspan.merge(self.prev_span()),
            });
            self.eat(&TokenKind::Comma);
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Some(RecordDecl {
            public,
            is_linear,
            name,
            type_params,
            derives,
            fields,
            invariants,
            span: start.merge(end),
        })
    }

    fn parse_type_alias_decl(&mut self, public: bool) -> Option<TypeAliasDecl> {
        let start = self.expect_ident_word("type")?;
        let (name, _) = self.parse_spaced_name("type alias name", &["of"])?;
        let type_params = self.parse_optional_decl_type_params();
        self.expect(&TokenKind::Assign, "'='")?;
        let target = self.parse_type_expr()?;
        let mut end = target.span;
        let refinement = if self.eat_ident("where") {
            let wstart = self.prev_span();
            let predicate = self.parse_expr_no_struct_lit()?;
            end = predicate.span;
            let binder = if expr_mentions_ident(&predicate, "self")
                && !expr_mentions_ident(&predicate, "value")
            {
                "self".to_string()
            } else {
                "value".to_string()
            };
            Some(RefinementClause {
                binder,
                predicate,
                span: wstart.merge(end),
            })
        } else {
            None
        };
        Some(TypeAliasDecl {
            public,
            name,
            type_params,
            target,
            refinement,
            span: start.merge(end),
        })
    }

    fn parse_choice_decl(&mut self, public: bool, is_linear: bool) -> Option<ChoiceDecl> {
        let start = self.expect(&TokenKind::Choice, "'choice'")?;
        let (name, _) = self.parse_spaced_name("choice name", &["of"])?;
        let type_params = self.parse_optional_decl_type_params();

        // Compact inline form: `pub choice Status = draft | open | paid | void`
        if self.eat(&TokenKind::Assign) {
            let mut variants = Vec::new();
            loop {
                let (vname, vspan) = self.parse_variant_name()?;
                let mut fields = Vec::new();
                if self.eat(&TokenKind::LParen) {
                    while !self.check(&TokenKind::RParen)
                        && !matches!(self.peek().kind, TokenKind::Eof)
                    {
                        let (fname, fspan) = self.expect_member_word("variant field name")?;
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
                if !self.eat(&TokenKind::Pipe) && !self.eat(&TokenKind::Or) {
                    break;
                }
            }
            let end = self.prev_span();
            return Some(ChoiceDecl {
                public,
                is_linear,
                name,
                type_params,
                variants,
                span: start.merge(end),
            });
        }

        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut variants = Vec::new();
        while !self.check(&TokenKind::RBrace) && !matches!(self.peek().kind, TokenKind::Eof) {
            let (vname, vspan) = self.parse_variant_name()?;
            let mut fields = Vec::new();
            if self.eat(&TokenKind::LParen) {
                while !self.check(&TokenKind::RParen) && !matches!(self.peek().kind, TokenKind::Eof) {
                    let (fname, fspan) = self.expect_member_word("variant field name")?;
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
        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Some(ChoiceDecl {
            public,
            is_linear,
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
        self.expect_member_word("variant name")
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
        let start = self.expect(&TokenKind::Class, "'class'")?;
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
                    self.bump();
                }
                if let Some(d) = self.parse_decorator_call() {
                    mdecs.push(d);
                }
            }

            let m_pub = if self.eat_ident("private") || self.eat_ident("protected") {
                false
            } else {
                let _ = self.eat(&TokenKind::Public) || self.eat_ident("pub");
                true
            };
            let m_async = self.eat(&TokenKind::Async);
            let m_gen = self.eat_ident("stream");
            let m_start = if self.check_ident("fn") || self.check_ident("function") {
                self.bump()
            } else {
                self.expect_ident_word("to")?
            };
            let (m_name, phrase_slots, params) = self.parse_action_phrase_signature()?;
            let return_type = if m_gen {
                if !self.eat(&TokenKind::Arrow) {
                    self.expect_ident_word("emitting")?;
                }
                let item_ty = self.parse_type_expr()?;
                let sp = item_ty.span;
                match item_ty.kind {
                    TypeExprKind::Stream(_) => item_ty,
                    _ => TypeExpr {
                        kind: TypeExprKind::Stream(Box::new(item_ty)),
                        span: sp,
                    },
                }
            } else if self.eat(&TokenKind::Arrow)
            || self.eat_ident("returning")
            || self.eat_ident("returns")
        {
                self.parse_type_expr()?
            } else {
                TypeExpr {
                    kind: TypeExprKind::Named("Nothing".to_string()),
                    span: self.prev_span(),
                }
            };
            // Optional trailing method decorators (`handling Post("/preview"), HttpCode(200)`)
            while self.eat_ident("handling")
                || (self.check_ident("marked") && self.check_ident_at(1, "with"))
            {
                if self.check_ident("with") {
                    self.bump();
                }
                loop {
                    if let Some(d) = self.parse_decorator_call() {
                        mdecs.push(d);
                    }
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
            }
            let expects_value = !matches!(
                &return_type.kind,
                TypeExprKind::Named(n) if n == "Nothing" || n == "Void"
            );
            let body = if self.eat(&TokenKind::FatArrow) {
                self.parse_arrow_fn_body(expects_value)?
            } else {
                self.parse_block()?
            };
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

        let end = self.expect(&TokenKind::RBrace, "'}'")?;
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
        let mut retryable = false;
        let mut is_pure = false;
        loop {
            if self.eat_ident("retryable") {
                retryable = true;
            } else if self.eat_ident("pure") {
                is_pure = true;
            } else {
                break;
            }
        }
        let is_async_kw = self.eat(&TokenKind::Async);
        let is_generator = self.eat_ident("stream");
        if is_async_kw && is_generator {
            self.diagnostics.push(
                Diagnostic::error(
                    "E110",
                    "Use 'stream fn' without 'async' — streams are already async",
                    start.merge(self.prev_span()),
                )
                .with_hint("Example: 'stream fn orderSteps(orderId: Int) -> Text { ... }'"),
            );
        }
        if !self.eat_ident("fn") && !self.eat_ident("function") {
            self.expect_ident_word("to")?;
        }

        let (name, type_params, phrase_slots, params) = self.parse_action_phrase_signature_with_generics()?;
        let mut uses = Vec::new();
        if self.check_ident("uses") {
            self.parse_uses_clause(&mut uses)?;
        }

        let return_type = if is_generator {
            if !self.eat(&TokenKind::Arrow) {
                self.expect_ident_word("emitting")?;
            }
            let item_ty = self.parse_type_expr()?;
            let sp = item_ty.span;
            Some(match item_ty.kind {
                TypeExprKind::Stream(_) => item_ty,
                _ => TypeExpr {
                    kind: TypeExprKind::Stream(Box::new(item_ty)),
                    span: sp,
                },
            })
        } else if self.eat(&TokenKind::Arrow)
            || self.eat_ident("returning")
            || self.eat_ident("returns")
        {
            Some(self.parse_type_expr()?)
        } else {
            None
        };

        if self.check_ident("uses") {
            self.parse_uses_clause(&mut uses)?;
        }

        let mut requires = Vec::new();
        let mut ensures = Vec::new();
        let mut decreases = None;
        let mut budget = None;
        while self.check_ident("require")
            || self.check_ident("ensure")
            || self.check_ident("decreases")
            || self.check_ident("budget")
        {
            if self.check_ident("require") || self.check_ident("ensure") {
                let is_req = self.check_ident("require");
                let cstart = self.bump();
                let label = if matches!(self.peek().kind, TokenKind::StringLit(_))
                    && self.peek_n(1).kind == TokenKind::Colon
                {
                    let (lbl, _) = self.expect_string("contract label")?;
                    self.bump(); // ':'
                    Some(lbl)
                } else {
                    None
                };
                let expr = self.with_expr_stops(
                    &["require", "ensure", "decreases", "budget"],
                    |p| p.parse_expr_no_struct_lit(),
                )?;
                let span = cstart.merge(expr.span);
                let clause = ContractClause { label, expr, span };
                if is_req {
                    requires.push(clause);
                } else {
                    ensures.push(clause);
                }
            } else if self.eat_ident("decreases") {
                let expr = self.with_expr_stops(
                    &["require", "ensure", "decreases", "budget"],
                    |p| p.parse_expr_no_struct_lit(),
                )?;
                decreases = Some(expr);
            } else if self.check_ident("budget") {
                budget = Some(self.parse_budget_clause()?);
            }
            self.eat(&TokenKind::Semicolon);
        }

        let expects_value = return_type.as_ref().is_some_and(|rt| {
            !matches!(&rt.kind, TypeExprKind::Named(n) if n == "Nothing" || n == "Void")
        });
        let body = if self.eat(&TokenKind::FatArrow) {
            self.parse_arrow_fn_body(expects_value)?
        } else {
            self.parse_block()?
        };
        Some(FunctionDecl {
            public,
            retryable,
            is_pure,
            is_async: is_async_kw || is_generator,
            is_generator,
            name,
            type_params,
            phrase_slots,
            params,
            return_type,
            uses,
            requires,
            ensures,
            decreases,
            budget,
            span: start.merge(body.span),
            body: FunctionBody::Portable(body),
        })
    }

    fn parse_budget_clause(&mut self) -> Option<BudgetClause> {
        let start = self.expect_ident_word("budget")?;
        let mut max_allocs = None;
        let mut max_steps = None;
        let mut max_stack = None;
        let mut end = start;
        let braced = self.eat(&TokenKind::LBrace);
        loop {
            if braced && self.check(&TokenKind::RBrace) {
                end = self.bump();
                break;
            }
            if matches!(self.peek().kind, TokenKind::Eof) {
                break;
            }
            let key = if self.eat_ident("max") {
                let (word, _) = self.expect_ident("budget metric ('allocs', 'steps', 'stack')")?;
                format!("max_{}", word.to_ascii_lowercase())
            } else if let TokenKind::Ident(s) = &self.peek().kind {
                let lower = s.to_ascii_lowercase();
                if matches!(
                    lower.as_str(),
                    "max_allocs"
                        | "maxallocs"
                        | "allocs"
                        | "max_steps"
                        | "maxsteps"
                        | "steps"
                        | "max_stack"
                        | "maxstack"
                        | "stack"
                ) {
                    self.bump();
                    lower
                } else {
                    break;
                }
            } else {
                break;
            };
            self.eat(&TokenKind::Colon);
            let val = if let TokenKind::IntLit(n) = self.peek().kind {
                end = self.bump();
                if n < 0 {
                    self.diagnostics.push(Diagnostic::error(
                        "E110",
                        "Budget limit must be a non-negative integer",
                        end,
                    ));
                    0u64
                } else {
                    n as u64
                }
            } else {
                let tok = self.peek().clone();
                self.diagnostics.push(Diagnostic::error(
                    "E110",
                    format!("Expected non-negative integer budget limit, found {:?}", tok.kind),
                    tok.span,
                ));
                return None;
            };
            match key.as_str() {
                "max_allocs" | "maxallocs" | "allocs" => max_allocs = Some(val),
                "max_steps" | "maxsteps" | "steps" => max_steps = Some(val),
                "max_stack" | "maxstack" | "stack" => max_stack = Some(val),
                other => {
                    self.diagnostics.push(Diagnostic::error(
                        "E110",
                        format!(
                            "Unknown budget metric '{}'; expected 'max allocs', 'max steps', or 'max stack'",
                            other
                        ),
                        end,
                    ));
                }
            }
            let had_sep = self.eat(&TokenKind::Comma) || self.eat(&TokenKind::Semicolon);
            if !braced && !had_sep && !self.check_ident("max") {
                break;
            }
        }
        Some(BudgetClause {
            max_allocs,
            max_steps,
            max_stack,
            span: start.merge(end),
        })
    }

    fn parse_uses_clause(&mut self, uses: &mut Vec<(String, Span)>) -> Option<()> {
        self.expect_ident_word("uses")?;
        if self.eat(&TokenKind::LBrace) {
            while !self.check(&TokenKind::RBrace) && !matches!(self.peek().kind, TokenKind::Eof) {
                let (cap, span) = self.expect_ident("capability name")?;
                uses.push((cap, span));
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RBrace, "'}'")?;
        } else {
            let (cap, span) = self.expect_ident("capability name")?;
            uses.push((cap, span));
            while self.eat(&TokenKind::Comma) {
                let (cap, span) = self.expect_ident("capability name")?;
                uses.push((cap, span));
            }
        }
        Some(())
    }

    fn parse_capability_decl(&mut self, public: bool) -> Option<CapabilityDecl> {
        let start = self.expect_ident_word("capability")?;
        let (name, _) = self.parse_spaced_name("capability name", &["derives", "deriving"])?;
        let mut derives = Vec::new();
        if self.eat_ident("derives") || self.eat_ident("deriving") {
            let mut expect_more = true;
            while expect_more {
                let Some((trait_name, tspan)) =
                    self.expect_ident("capability derive trait (HttpApi)")
                else {
                    break;
                };
                match trait_name.as_str() {
                    "HttpApi" => {
                        if !derives.contains(&trait_name) {
                            derives.push(trait_name);
                        }
                    }
                    _ => {
                        self.diagnostics.push(Diagnostic::error(
                            "E114",
                            format!(
                                "Unknown capability derive trait '{trait_name}'. Supported traits: HttpApi"
                            ),
                            tspan,
                        ));
                    }
                }
                expect_more = self.eat(&TokenKind::Comma);
            }
        }
        self.expect(&TokenKind::LBrace, "'{'")?;

        let mut methods = Vec::new();
        while !self.check(&TokenKind::RBrace) && !matches!(self.peek().kind, TokenKind::Eof) {
            self.eat(&TokenKind::Semicolon);
            if self.check(&TokenKind::RBrace) {
                break;
            }
            let mstart = if self.eat_ident("function") || self.eat_ident("fn") {
                self.prev_span()
            } else {
                self.peek().span
            };
            let (mname, _) = self.expect_ident("capability method name")?;
            self.expect(&TokenKind::LParen, "'('")?;
            let mut params = Vec::new();
            while !self.check(&TokenKind::RParen) && !matches!(self.peek().kind, TokenKind::Eof) {
                let (pname, pspan) = self.expect_ident("parameter name")?;
                self.expect(&TokenKind::Colon, "':'")?;
                let pty = self.parse_type_expr()?;
                params.push(ParamDecl {
                    name: pname,
                    ty: pty,
                    decorators: Vec::new(),
                    span: pspan,
                });
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RParen, "')'")?;
            let return_type = if self.eat_ident("returns") || self.eat(&TokenKind::Arrow) {
                self.parse_type_expr()?
            } else {
                TypeExpr {
                    kind: TypeExprKind::Named("Nothing".to_string()),
                    span: self.prev_span(),
                }
            };
            let mend = return_type.span;
            methods.push(CapabilityMethodDecl {
                name: mname,
                params,
                return_type,
                span: mstart.merge(mend),
            });
            self.eat(&TokenKind::Semicolon);
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Some(CapabilityDecl {
            public,
            name,
            derives,
            methods,
            span: start.merge(end),
        })
    }

    fn parse_model_decl(&mut self, public: bool) -> Option<ModelDecl> {
        let start = self.expect_ident_word("model")?;
        let (name, _) = self.parse_spaced_name("model name", &[])?;
        self.expect(&TokenKind::LBrace, "'{'")?;

        let mut state_fields = Vec::new();
        let mut symmetry_groups = Vec::new();
        let mut properties = Vec::new();
        let mut transitions = Vec::new();
        let mut fairness = ModelFairness::Weak;
        let mut max_states = None;

        while !self.check(&TokenKind::RBrace) && !matches!(self.peek().kind, TokenKind::Eof) {
            self.eat(&TokenKind::Semicolon);
            if self.check(&TokenKind::RBrace) {
                break;
            }
            if self.eat_ident("state") {
                self.expect(&TokenKind::LBrace, "'{'")?;
                while !self.check(&TokenKind::RBrace) && !matches!(self.peek().kind, TokenKind::Eof) {
                    let (fname, fspan) = self.expect_member_word("state field name")?;
                    self.expect(&TokenKind::Colon, "':'")?;
                    let ty = self.parse_type_expr()?;
                    self.expect(&TokenKind::Assign, "'='")?;
                    let initial = self.parse_expr()?;
                    let span = fspan.merge(initial.span);
                    state_fields.push(ModelStateField {
                        name: fname,
                        ty,
                        initial,
                        span,
                    });
                    self.eat(&TokenKind::Comma);
                    self.eat(&TokenKind::Semicolon);
                }
                self.expect(&TokenKind::RBrace, "'}'")?;
            } else if self.eat_ident("always") {
                let pstart = self.prev_span();
                let is_always_eventually = self.eat_ident("eventually");
                let prop_name = if matches!(self.peek().kind, TokenKind::StringLit(_))
                    && self.peek_n(1).kind == TokenKind::Colon
                {
                    let (lbl, _) = self.expect_string("property name")?;
                    self.bump();
                    Some(lbl)
                } else {
                    None
                };
                let expr = self.parse_expr_no_struct_lit()?;
                let span = pstart.merge(expr.span);
                let kind = if is_always_eventually {
                    ModelPropertyKind::AlwaysEventually(expr)
                } else {
                    ModelPropertyKind::Always(expr)
                };
                properties.push(ModelPropertyDecl {
                    name: prop_name,
                    kind,
                    span,
                });
            } else if self.eat_ident("eventually") {
                let pstart = self.prev_span();
                let prop_name = if matches!(self.peek().kind, TokenKind::StringLit(_))
                    && self.peek_n(1).kind == TokenKind::Colon
                {
                    let (lbl, _) = self.expect_string("property name")?;
                    self.bump();
                    Some(lbl)
                } else {
                    None
                };
                let expr = self.parse_expr_no_struct_lit()?;
                let span = pstart.merge(expr.span);
                properties.push(ModelPropertyDecl {
                    name: prop_name,
                    kind: ModelPropertyKind::Eventually(expr),
                    span,
                });
            } else if self.check(&TokenKind::When) {
                let pstart = self.bump();
                let prop_name = if matches!(self.peek().kind, TokenKind::StringLit(_))
                    && self.peek_n(1).kind == TokenKind::Colon
                {
                    let (lbl, _) = self.expect_string("property name")?;
                    self.bump();
                    Some(lbl)
                } else {
                    None
                };
                let trigger = self.with_expr_stops(&["leads"], |p| p.parse_expr_no_struct_lit())?;
                self.expect_ident_word("leads")?;
                self.expect_ident_word("to")?;
                let target = self.parse_expr_no_struct_lit()?;
                let span = pstart.merge(target.span);
                properties.push(ModelPropertyDecl {
                    name: prop_name,
                    kind: ModelPropertyKind::LeadsTo { trigger, target },
                    span,
                });
            } else if self.check_ident("no") && self.check_ident_at(1, "deadlock") {
                let pstart = self.bump();
                let pend = self.bump();
                properties.push(ModelPropertyDecl {
                    name: Some("no deadlock".to_string()),
                    kind: ModelPropertyKind::NoDeadlock,
                    span: pstart.merge(pend),
                });
            } else if self.eat_ident("symmetry") {
                self.expect(&TokenKind::LBrace, "'{'")?;
                let mut group = Vec::new();
                while !self.check(&TokenKind::RBrace) && !matches!(self.peek().kind, TokenKind::Eof)
                {
                    let (fname, fspan) = self.expect_member_word("symmetric state field name")?;
                    group.push((fname, fspan));
                    self.eat(&TokenKind::Comma);
                    self.eat(&TokenKind::Semicolon);
                }
                self.expect(&TokenKind::RBrace, "'}'")?;
                symmetry_groups.push(group);
            } else if self.eat_ident("fairness") {
                if self.eat(&TokenKind::None) || self.eat_ident("none") {
                    fairness = ModelFairness::None;
                } else if self.eat_ident("weak") {
                    fairness = ModelFairness::Weak;
                } else if self.eat_ident("strong") {
                    fairness = ModelFairness::Strong;
                } else {
                    let tok = self.peek().clone();
                    self.diagnostics.push(Diagnostic::error(
                        "E110",
                        format!("Expected fairness mode 'none', 'weak', or 'strong', found {:?}", tok.kind),
                        tok.span,
                    ));
                    self.bump();
                }
            } else if self.eat_ident("bounds") {
                self.expect(&TokenKind::LBrace, "'{'")?;
                while !self.check(&TokenKind::RBrace) && !matches!(self.peek().kind, TokenKind::Eof) {
                    let (k, _) = self.expect_ident("bound name")?;
                    self.expect(&TokenKind::Colon, "':'")?;
                    if let TokenKind::IntLit(n) = self.peek().kind {
                        self.bump();
                        if (k == "maxStates" || k == "max_states") && n > 0 {
                            max_states = Some(n as usize);
                        }
                    } else {
                        let tok = self.peek().clone();
                        self.diagnostics.push(Diagnostic::error(
                            "E110",
                            format!("Expected positive integer bound, found {:?}", tok.kind),
                            tok.span,
                        ));
                        self.bump();
                    }
                    self.eat(&TokenKind::Comma);
                }
                self.expect(&TokenKind::RBrace, "'}'")?;
            } else if self.eat_ident("maxStates") {
                if let TokenKind::IntLit(n) = self.peek().kind {
                    self.bump();
                    if n > 0 {
                        max_states = Some(n as usize);
                    }
                } else {
                    let tok = self.peek().clone();
                    self.diagnostics.push(Diagnostic::error(
                        "E110",
                        format!("Expected positive integer after 'maxStates', found {:?}", tok.kind),
                        tok.span,
                    ));
                    self.bump();
                }
            } else if self.eat_ident("transition") {
                let tstart = self.prev_span();
                let (tname, _) = self.expect_ident("transition name")?;
                let guard = if self.eat(&TokenKind::When) {
                    Some(self.parse_expr_no_struct_lit()?)
                } else {
                    None
                };
                let body = self.parse_block()?;
                let span = tstart.merge(body.span);
                transitions.push(ModelTransitionDecl {
                    name: tname,
                    guard,
                    body,
                    span,
                });
            } else {
                let tok = self.peek().clone();
                self.diagnostics.push(Diagnostic::error(
                    "E110",
                    format!("Unexpected token inside model declaration: {:?}", tok.kind),
                    tok.span,
                ).with_hint("Model clauses start with 'state', 'always', 'eventually', 'when ... leads to ...', 'no deadlock', 'fairness', 'bounds', or 'transition'"));
                self.bump();
            }
        }

        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Some(ModelDecl {
            public,
            name,
            state_fields,
            symmetry_groups,
            properties,
            transitions,
            fairness,
            max_states,
            span: start.merge(end),
        })
    }

    fn parse_test_decl(&mut self) -> Option<TestDecl> {
        let mut skip = false;
        let start = if self.check_ident("skip") {
            skip = true;
            let s = self.advance().span;
            self.expect_ident_word("test")?;
            s
        } else {
            self.expect_ident_word("test")?
        };
        let (name, _) = self.expect_string("test name")?;
        let mut tags = Vec::new();
        loop {
            if self.eat_ident("tag") {
                let (tag, _) = self.expect_string("test tag")?;
                tags.push(tag);
            } else if self.eat_ident("skip") {
                skip = true;
            } else {
                break;
            }
        }
        let body = self.parse_block()?;
        let span = start.merge(body.span);
        Some(TestDecl {
            name,
            skip,
            tags,
            body,
            span,
        })
    }

    fn parse_property_decl(&mut self) -> Option<PropertyDecl> {
        let start = self.expect_ident_word("property")?;
        let (name, _) = self.expect_string("property name")?;
        let mut trials = None;
        let mut seed = None;

        loop {
            if self.eat_ident("trials") {
                if let TokenKind::IntLit(n) = self.peek().kind {
                    self.bump();
                    if n > 0 {
                        trials = Some(n as usize);
                    }
                } else {
                    let tok = self.peek().clone();
                    self.diagnostics.push(Diagnostic::error(
                        "E110",
                        format!("Expected integer after 'trials', found {:?}", tok.kind),
                        tok.span,
                    ));
                    return None;
                }
            } else if self.eat_ident("seed") {
                if let TokenKind::IntLit(n) = self.peek().kind {
                    self.bump();
                    if n >= 0 {
                        seed = Some(n as u64);
                    }
                } else {
                    let tok = self.peek().clone();
                    self.diagnostics.push(Diagnostic::error(
                        "E110",
                        format!("Expected integer after 'seed', found {:?}", tok.kind),
                        tok.span,
                    ));
                    return None;
                }
            } else {
                break;
            }
        }

        let mut params = Vec::new();
        if self.eat_ident("for") {
            self.expect(&TokenKind::LParen, "'('")?;
            while !self.check(&TokenKind::RParen) && !matches!(self.peek().kind, TokenKind::Eof) {
                let (pname, pspan) = self.expect_ident("property parameter name")?;
                self.expect(&TokenKind::Colon, "':'")?;
                let ty = self.parse_type_expr()?;
                let range = if self.eat_ident("in") {
                    let lo = self.parse_expr_no_struct_lit()?;
                    let inclusive = if self.eat(&TokenKind::DotDotEq) || self.eat_ident("through") {
                        true
                    } else if self.eat(&TokenKind::DotDot) {
                        false
                    } else if self.check_ident("up") && self.check_ident_at(1, "to") {
                        self.bump();
                        self.bump();
                        false
                    } else {
                        let tok = self.peek().clone();
                        self.diagnostics.push(Diagnostic::error(
                            "E110",
                            format!("Expected '..', '..=', 'through', or 'up to' in property range, found {:?}", tok.kind),
                            tok.span,
                        ));
                        return None;
                    };
                    let hi = self.parse_expr_no_struct_lit()?;
                    Some((lo, hi, inclusive))
                } else {
                    None
                };
                params.push(PropertyParamDecl {
                    name: pname,
                    ty,
                    range,
                    span: pspan.merge(self.prev_span()),
                });
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RParen, "')'")?;
        }

        loop {
            if self.eat_ident("trials") {
                if let TokenKind::IntLit(n) = self.peek().kind {
                    self.bump();
                    if n > 0 {
                        trials = Some(n as usize);
                    }
                } else {
                    let tok = self.peek().clone();
                    self.diagnostics.push(Diagnostic::error(
                        "E110",
                        format!("Expected integer after 'trials', found {:?}", tok.kind),
                        tok.span,
                    ));
                    return None;
                }
            } else if self.eat_ident("seed") {
                if let TokenKind::IntLit(n) = self.peek().kind {
                    self.bump();
                    if n >= 0 {
                        seed = Some(n as u64);
                    }
                } else {
                    let tok = self.peek().clone();
                    self.diagnostics.push(Diagnostic::error(
                        "E110",
                        format!("Expected integer after 'seed', found {:?}", tok.kind),
                        tok.span,
                    ));
                    return None;
                }
            } else {
                break;
            }
        }

        let body = self.parse_block()?;
        Some(PropertyDecl {
            name,
            params,
            trials,
            seed,
            span: start.merge(body.span),
            body,
        })
    }

    fn parse_arrow_fn_body(&mut self, expects_value: bool) -> Option<Block> {
        if self.check(&TokenKind::LBrace) {
            return self.parse_block();
        }
        let is_explicit_stmt = matches!(
            self.peek().kind,
            TokenKind::Return
                | TokenKind::Succeed
                | TokenKind::Fail
                | TokenKind::Emit
                | TokenKind::Break
                | TokenKind::Continue
                | TokenKind::While
                | TokenKind::Set
                | TokenKind::Mutable
                | TokenKind::Check
        ) || self.check_ident("match")
            || self.check_ident("for")
            || self.check_ident("var")
            || self.check_ident("variable")
            || self.check_ident("require")
            || self.check_ident("repeat")
            || self.check_ident("throw");

        if expects_value && !is_explicit_stmt {
            let expr = self.parse_expr()?;
            let sp = expr.span;
            return Some(Block {
                stmts: vec![Stmt {
                    kind: StmtKind::Return(Some(expr)),
                    span: sp,
                }],
                span: sp,
            });
        }
        let stmt = self.parse_stmt()?;
        let sp = stmt.span;
        let final_stmt = match stmt.kind {
            StmtKind::Expr(expr) if expects_value => Stmt {
                kind: StmtKind::Return(Some(expr)),
                span: sp,
            },
            _ => stmt,
        };
        Some(Block {
            stmts: vec![final_stmt],
            span: sp,
        })
    }

    fn parse_action_phrase_signature(&mut self) -> Option<(String, Vec<Vec<String>>, Vec<ParamDecl>)> {
        let (name, _, phrase_slots, params) = self.parse_action_phrase_signature_with_generics()?;
        Some((name, phrase_slots, params))
    }

    fn parse_action_phrase_signature_with_generics(
        &mut self,
    ) -> Option<(String, Vec<String>, Vec<Vec<String>>, Vec<ParamDecl>)> {
        let stop = &["returning", "returns", "emitting"];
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

    // --- Types (Compact Balanced Clarity + Plain-English Aliases) ---

    fn parse_type_expr(&mut self) -> Option<TypeExpr> {
        let base = self.parse_base_type_expr()?;
        if self.eat(&TokenKind::Bang) {
            let err = self.parse_base_type_expr()?;
            let span = base.span.merge(err.span);
            return Some(TypeExpr {
                kind: TypeExprKind::Result(Box::new(base), Box::new(err)),
                span,
            });
        }
        if self.check(&TokenKind::Or) && self.check_ident_at(1, "error") {
            self.bump(); // or
            self.bump(); // error
            let err = self.parse_base_type_expr()?;
            let span = base.span.merge(err.span);
            return Some(TypeExpr {
                kind: TypeExprKind::Result(Box::new(base), Box::new(err)),
                span,
            });
        }
        if self.check(&TokenKind::Or)
            && self.check_ident_at(1, "fails")
            && self.check_ident_at(2, "with")
        {
            self.bump(); // or
            self.bump(); // fails
            self.bump(); // with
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
        let mut ty = self.parse_atom_type_expr()?;
        // Postfix type modifiers: `T?` (optional) and `T[]` (List)
        while !self.peek().newline_before {
            if self.eat(&TokenKind::Question) {
                let sp = ty.span.merge(self.prev_span());
                ty = TypeExpr {
                    kind: TypeExprKind::Optional(Box::new(ty)),
                    span: sp,
                };
                continue;
            }
            if self.check(&TokenKind::LBracket) && self.peek_n(1).kind == TokenKind::RBracket {
                self.bump(); // [
                let end = self.bump(); // ]
                let sp = ty.span.merge(end);
                ty = TypeExpr {
                    kind: TypeExprKind::List(Box::new(ty)),
                    span: sp,
                };
                continue;
            }
            break;
        }
        Some(ty)
    }

    fn parse_atom_type_expr(&mut self) -> Option<TypeExpr> {
        let start = self.peek().span;

        if self.eat(&TokenKind::LParen) {
            let inner = self.parse_type_expr()?;
            let end = self.expect(&TokenKind::RParen, "')'")?;
            return Some(TypeExpr {
                kind: inner.kind,
                span: start.merge(end),
            });
        }

        if (self.check_ident("List") || self.check_ident("list")) && self.check_ident_at(1, "of") {
            self.bump();
            self.bump();
            let elem = self.parse_base_type_expr()?;
            return Some(TypeExpr {
                span: start.merge(elem.span),
                kind: TypeExprKind::List(Box::new(elem)),
            });
        }

        if (self.check_ident("Map") || self.check_ident("map"))
            && (self.check_ident_at(1, "of") || self.check_ident_at(1, "from"))
        {
            self.bump();
            self.bump();
            let key = self.parse_base_type_expr()?;
            self.expect_ident_word("to")?;
            let val = self.parse_base_type_expr()?;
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

        if (self.check_ident("Stream") || self.check_ident("stream")) && self.check_ident_at(1, "of") {
            self.bump();
            self.bump();
            let elem = self.parse_type_expr()?;
            return Some(TypeExpr {
                span: start.merge(elem.span),
                kind: TypeExprKind::Stream(Box::new(elem)),
            });
        }

        if self.eat_ident("fn") || self.eat_ident("function") || self.eat_ident("action") {
            self.expect(&TokenKind::LParen, "'('")?;
            let mut params = Vec::new();
            while !self.check(&TokenKind::RParen) && !matches!(self.peek().kind, TokenKind::Eof) {
                params.push(self.parse_type_expr()?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RParen, "')'")?;
            let ret = if self.eat(&TokenKind::Arrow)
                || self.eat_ident("returning")
                || self.eat_ident("returns")
            {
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
            self.bump(); // text
            self.bump(); // like
            match self.peek().kind.clone() {
                TokenKind::StringLit(lit) => {
                    let end = self.bump();
                    return Some(TypeExpr {
                        span: start.merge(end),
                        kind: TypeExprKind::TemplateLiteral(vec![TemplateTypePart::Literal(lit)]),
                    });
                }
                TokenKind::StringStart(first) => {
                    self.bump();
                    let mut parts = Vec::new();
                    if !first.is_empty() {
                        parts.push(TemplateTypePart::Literal(first));
                    }
                    loop {
                        let inner_ty = self.parse_type_expr()?;
                        parts.push(TemplateTypePart::Type(inner_ty));
                        match self.peek().kind.clone() {
                            TokenKind::StringMid(mid) => {
                                self.bump();
                                if !mid.is_empty() {
                                    parts.push(TemplateTypePart::Literal(mid));
                                }
                            }
                            TokenKind::StringEnd(end_s) => {
                                let end_span = self.bump();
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

        // Named type (`Int`, `Float`, `Bool`, `Text`, `Void`, `LineItem`, `OrderError`)
        // Optionally followed by `<Args>` or `of Arg` / `of (Args)`.
        let (name, span) = self.parse_spaced_name("type name", &[])?;
        if !self.peek().newline_before && self.eat(&TokenKind::Lt) {
            let mut args = Vec::new();
            while !self.check(&TokenKind::Gt) && !matches!(self.peek().kind, TokenKind::Eof) {
                args.push(self.parse_type_expr()?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            let end = self.expect(&TokenKind::Gt, "'>'")?;
            let sp = span.merge(end);
            return Some(match (name.as_str(), args.len()) {
                ("List", 1) => TypeExpr {
                    span: sp,
                    kind: TypeExprKind::List(Box::new(args.into_iter().next().unwrap())),
                },
                ("Stream", 1) => TypeExpr {
                    span: sp,
                    kind: TypeExprKind::Stream(Box::new(args.into_iter().next().unwrap())),
                },
                ("Map", 2) => {
                    let mut it = args.into_iter();
                    let k = it.next().unwrap();
                    let v = it.next().unwrap();
                    TypeExpr {
                        span: sp,
                        kind: TypeExprKind::Map(Box::new(k), Box::new(v)),
                    }
                }
                _ => TypeExpr {
                    span: sp,
                    kind: TypeExprKind::Generic { name, args },
                },
            });
        }
        if !self.peek().newline_before && self.eat_ident("of") {
            let mut args = Vec::new();
            if self.eat(&TokenKind::LParen) {
                while !self.check(&TokenKind::RParen) && !matches!(self.peek().kind, TokenKind::Eof) {
                    args.push(self.parse_type_expr()?);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                let end = self.expect(&TokenKind::RParen, "')'")?;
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
        let start = self.expect(&TokenKind::LBrace, "'{'")?;
        let mut stmts = Vec::new();
        while !self.check(&TokenKind::RBrace) && !matches!(self.peek().kind, TokenKind::Eof) {
            self.eat(&TokenKind::Semicolon);
            if self.check(&TokenKind::RBrace) {
                break;
            }
            if let Some(stmt) = self.parse_stmt() {
                stmts.push(stmt);
                let next = self.peek().clone();
                if !matches!(
                    next.kind,
                    TokenKind::RBrace | TokenKind::Semicolon | TokenKind::Eof
                ) && !next.newline_before
                {
                    let mut diag = Diagnostic::error(
                        "E110",
                        format!("Unexpected token {:?} on the same line", next.kind),
                        next.span,
                    );
                    if matches!(next.kind, TokenKind::Ident(_)) {
                        diag = diag.with_hint(
                            "Clarity identifiers cannot contain spaces — use camelCase (e.g. 'totalCents') or PascalCase (e.g. 'LineItem')",
                        );
                    }
                    self.diagnostics.push(diag);
                    self.synchronize_stmt();
                }
            } else {
                self.synchronize_stmt();
            }
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Some(Block {
            stmts,
            span: start.merge(end),
        })
    }

    fn synchronize_stmt(&mut self) {
        while !self.check(&TokenKind::RBrace) && !matches!(self.peek().kind, TokenKind::Eof) {
            self.bump();
            if self.peek().newline_before {
                break;
            }
        }
    }

    fn parse_stmt(&mut self) -> Option<Stmt> {
        let start = self.peek().span;

        // Transfer diagnostics for unsupported JS/Rust declaration keywords
        if self.check_ident("const") {
            let tok = self.advance();
            self.diagnostics.push(
                Diagnostic::error(
                    "E110",
                    format!("Unexpected '{:?}' in statement", tok.kind),
                    tok.span,
                )
                .with_hint(
                    "Use 'let name = value' (or 'name = value') for immutable values and 'variable name = value' for mutable values",
                ),
            );
            return None;
        }
        if self.check_ident("yield") {
            let tok = self.advance();
            self.diagnostics.push(
                Diagnostic::error("E110", "Use 'emit' instead of 'yield'", tok.span)
                    .with_hint("Example: 'emit value' or 'emit all (otherStream)'"),
            );
            return None;
        }

        if self.is_mutation_verb_stmt("always") {
            self.bump();
            let call = self.parse_expr()?;
            return Some(Stmt {
                span: start.merge(call.span),
                kind: StmtKind::Always(call),
            });
        }
        if self.check_ident("let") && self.peek_n(2).kind == TokenKind::Comma {
            self.bump();
            let mut names = vec![self.expect_ident("binding")?.0];
            while self.eat(&TokenKind::Comma) {
                names.push(self.expect_ident("binding")?.0);
            }
            self.expect(&TokenKind::Assign, "'='")?;
            self.expect_ident_word("together")?;
            self.expect(&TokenKind::LBrace, "'{'")?;
            let mut tasks = Vec::new();
            for name in names {
                tasks.push((name, self.parse_expr()?));
                self.eat(&TokenKind::Comma);
            }
            let end = self.expect(&TokenKind::RBrace, "'}'")?;
            return Some(Stmt {
                span: start.merge(end),
                kind: StmtKind::Together(tasks),
            });
        }
        // 1a. `let name [: Type] = ...` (explicit immutable local binding)
        if self.check_ident("let") && matches!(self.peek_n(1).kind, TokenKind::Ident(_)) {
            self.bump();
            return self.parse_binding_stmt(start, false);
        }

        // 1b. `var name [: Type] = ...` / `variable name [: Type] = ...` / `mutable name [: Type] = ...`
        if self.eat(&TokenKind::Mutable)
            || ((self.check_ident("var") || self.check_ident("variable"))
                && matches!(self.peek_n(1).kind, TokenKind::Ident(_)))
        {
            if self.check_ident("var") || self.check_ident("variable") {
                self.bump();
            }
            return self.parse_binding_stmt(start, true);
        }

        // 1c-bis. Formal proof assertion: `prove <expr>` or `ensure <expr>`
        if (self.check_ident("prove") || self.check_ident("ensure"))
            && !self.peek_n(1).newline_before
            && !matches!(
                self.peek_n(1).kind,
                TokenKind::LParen | TokenKind::Assign | TokenKind::Dot | TokenKind::Colon | TokenKind::Eof
            )
        {
            self.bump();
            let expr = self.parse_expr()?;
            return Some(Stmt {
                span: start.merge(expr.span),
                kind: StmtKind::Prove(expr),
            });
        }

        // 1c-ter. Capability provision block:
        //   `provide { Cap1, Cap2 } { ... }`
        //   or runtime handlers:
        //   `provide { Audit: { function record(entry: Text) returns Boolean { ... } } } { ... }`
        if self.check_ident("provide") && self.peek_n(1).kind == TokenKind::LBrace {
            self.bump();
            let bindings = self.parse_provide_bindings()?;
            let body = self.parse_block()?;
            return Some(Stmt {
                span: start.merge(body.span),
                kind: StmtKind::Provide { bindings, body },
            });
        }

        // 1c. Plain-English guard: `require <cond> [,] otherwise <stmt>`
        if self.check_ident("require")
            && !self.peek_n(1).newline_before
            && !matches!(
                self.peek_n(1).kind,
                TokenKind::LParen | TokenKind::Assign | TokenKind::Dot | TokenKind::Colon | TokenKind::Eof
            )
        {
            self.bump(); // require
            let cond = self.with_expr_stops(&["otherwise"], |p| p.parse_expr_no_struct_lit())?;
            let _ = self.eat(&TokenKind::Comma);
            self.expect_ident_word("otherwise")?;
            let else_block = self.parse_single_stmt_or_block()?;
            let span = start.merge(else_block.span);
            let cond_span = cond.span;
            return Some(Stmt {
                kind: StmtKind::If {
                    condition: Expr {
                        kind: ExprKind::Unary {
                            op: UnaryOp::Not,
                            expr: Box::new(cond),
                        },
                        span: cond_span,
                    },
                    then_block: else_block,
                    else_branch: None,
                },
                span,
            });
        }

        // 1d. Plain-English counted loop: `repeat <count> times { ... }`
        if self.check_ident("repeat")
            && !self.peek_n(1).newline_before
            && !matches!(
                self.peek_n(1).kind,
                TokenKind::LParen | TokenKind::Assign | TokenKind::Dot | TokenKind::Colon | TokenKind::Eof
            )
            && self.has_word_before_block("times")
        {
            self.bump(); // repeat
            let count = self.with_expr_stops(&["times"], |p| p.parse_expr_no_struct_lit())?;
            self.expect_ident_word("times")?;
            let body = self.parse_block()?;
            return Some(Stmt {
                span: start.merge(body.span),
                kind: StmtKind::Repeat { count, body },
            });
        }

        // 2. `set name to expr` OR `set map at key to expr`
        if self.eat(&TokenKind::Set) {
            return self.parse_set_stmt(start);
        }

        // 3. `if ...`
        if self.check(&TokenKind::If) {
            return self.parse_if_stmt();
        }

        // 4. `match ...` / `check ...`
        if self.check(&TokenKind::Check) || self.check_ident("match") {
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

        // 7. `return [expr]` / `succeed [with] expr` / `fail [with] expr`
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
            if self.check(&TokenKind::Check) || self.check_ident("match") {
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
            let _ = self.eat_ident("with");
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
            let _ = self.eat_ident("with");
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

        // 9. `ignore expr` / `consume expr`
        if self.eat(&TokenKind::Ignore) {
            let expr = self.parse_expr()?;
            return Some(Stmt {
                span: start.merge(expr.span),
                kind: StmtKind::Discard(expr),
            });
        }
        if self.check_ident("consume")
            && !matches!(
                self.peek_n(1).kind,
                TokenKind::LParen | TokenKind::Assign | TokenKind::Colon
            )
        {
            let start = self.bump();
            let expr = self.parse_expr()?;
            return Some(Stmt {
                span: start.merge(expr.span),
                kind: StmtKind::Consume(expr),
            });
        }

        // 10. `await for [each] step in stream { ... }` / `wait for each step in stream { ... }`
        if (self.check_ident("await") && self.check_ident_at(1, "for"))
            || (self.check(&TokenKind::Wait)
                && self.check_ident_at(1, "for")
                && self.check_ident_at(2, "each"))
        {
            return self.parse_wait_for_each_stmt();
        }

        // 11. `for target { ... }` / `for [each] ...`
        if self.check_ident("for") && self.check_ident_at(1, "target") {
            return self.parse_for_target_stmt();
        }
        if self.check_ident("for")
            && (self.check_ident_at(1, "each") || matches!(self.peek_n(1).kind, TokenKind::Ident(_)))
        {
            return self.parse_for_each_stmt();
        }

        // 12. Explicit mutation verbs (`add`, `subtract`, `increase`, `decrease`, `append`, `remove`)
        if self.is_mutation_verb_stmt("add") {
            self.bump();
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
            self.bump();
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
            self.bump();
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
            self.bump();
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
            self.bump();
            let value = self.with_expr_stops(&["to"], |p| p.parse_expr())?;
            self.expect_ident_word("to")?;
            let (target, tspan) = self.parse_spaced_name("list variable name", &[])?;
            return Some(Stmt {
                kind: StmtKind::Append { value, target },
                span: start.merge(tspan),
            });
        }
        if self.is_mutation_verb_stmt("remove") {
            self.bump();
            let key = self.with_expr_stops(&["from"], |p| p.parse_expr())?;
            self.expect_ident_word("from")?;
            let (target, tspan) = self.parse_spaced_name("map variable name", &[])?;
            return Some(Stmt {
                kind: StmtKind::Remove { key, target },
                span: start.merge(tspan),
            });
        }

        // 12b. Compound assignment (`x += y`, `x -= y`, `x *= y`, `x /= y`)
        if matches!(self.peek().kind, TokenKind::Ident(_))
            && !self.peek_n(1).newline_before
            && matches!(
                self.peek_n(1).kind,
                TokenKind::PlusEq | TokenKind::MinusEq | TokenKind::StarEq | TokenKind::SlashEq
            )
        {
            let (target, tspan) = self.expect_ident("variable name")?;
            let op = match self.advance().kind {
                TokenKind::PlusEq => BinaryOp::Add,
                TokenKind::MinusEq => BinaryOp::Sub,
                TokenKind::StarEq => BinaryOp::Mul,
                TokenKind::SlashEq => BinaryOp::Div,
                _ => unreachable!(),
            };
            let rhs = self.parse_expr()?;
            let sp = start.merge(rhs.span);
            let value = Expr {
                kind: ExprKind::Binary {
                    op,
                    left: Box::new(Expr {
                        kind: ExprKind::Ident(target.clone()),
                        span: tspan,
                    }),
                    right: Box::new(rhs),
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

        // 12c. Map index assignment (`map[key] = value`)
        if self.is_map_index_assign_start() {
            let (target, _) = self.expect_ident("map variable name")?;
            self.expect(&TokenKind::LBracket, "'['")?;
            let key = self.parse_expr()?;
            self.expect(&TokenKind::RBracket, "']'")?;
            self.expect(&TokenKind::Assign, "'='")?;
            let value = self.parse_expr()?;
            let sp = start.merge(value.span);
            return Some(Stmt {
                kind: StmtKind::Put { value, key, target },
                span: sp,
            });
        }

        // 13. Bare binding or mutable reassignment: `name [: Type] = ...`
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

    fn is_map_index_assign_start(&self) -> bool {
        if !matches!(self.peek().kind, TokenKind::Ident(_))
            || self.peek_n(1).newline_before
            || self.peek_n(1).kind != TokenKind::LBracket
        {
            return false;
        }
        let mut i = 2usize;
        let mut depth = 1usize;
        while depth > 0 {
            match self.peek_n(i).kind {
                TokenKind::Eof => return false,
                TokenKind::LBracket => depth += 1,
                TokenKind::RBracket => depth -= 1,
                _ => {}
            }
            i += 1;
        }
        !self.peek_n(i).newline_before && self.peek_n(i).kind == TokenKind::Assign
    }

    fn is_bare_binding_start(&self) -> bool {
        matches!(self.peek().kind, TokenKind::Ident(_))
            && !self.peek_n(1).newline_before
            && matches!(self.peek_n(1).kind, TokenKind::Assign | TokenKind::Colon)
    }

    fn parse_binding_stmt(&mut self, start: Span, mutable: bool) -> Option<Stmt> {
        let (name, _) = self.parse_spaced_name("variable name", &[])?;
        let ty = if self.eat(&TokenKind::Colon) {
            Some(self.parse_type_expr()?)
        } else {
            None
        };
        self.expect(&TokenKind::Assign, "'='")?;

        if self.check(&TokenKind::Check) || self.check_ident("match") {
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

        if self.check_ident("race") && self.peek_n(1).kind == TokenKind::LBrace {
            self.bump(); // race
            self.expect(&TokenKind::LBrace, "'{'")?;
            let mut branches = Vec::new();
            while !self.check(&TokenKind::RBrace) && !matches!(self.peek().kind, TokenKind::Eof) {
                let label = if matches!(self.peek().kind, TokenKind::Ident(_))
                    && !self.peek_n(1).newline_before
                    && self.peek_n(1).kind == TokenKind::Colon
                {
                    let (lbl, _) = self.expect_ident("race branch label")?;
                    self.bump(); // ':'
                    Some(lbl)
                } else {
                    None
                };
                let expr = self.parse_expr()?;
                branches.push((label, expr));
                self.eat(&TokenKind::Comma);
            }
            let end = self.expect(&TokenKind::RBrace, "'}'")?;
            return Some(Stmt {
                kind: StmtKind::Race {
                    name,
                    mutable,
                    ty,
                    branches,
                },
                span: start.merge(end),
            });
        }

        let value = self.parse_expr()?;
        if self.check(&TokenKind::Or) && self.peek_n(1).kind == TokenKind::Return {
            self.bump(); // or
            self.bump(); // return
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
        let (target, _) = self.expect_ident("variable name")?;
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
        let start = self.expect(&TokenKind::If, "'if'")?;
        let condition = self.with_expr_stops(&["has", "succeeds", "fails"], |p| {
            p.parse_expr_no_struct_lit()
        })?;

        // Plain-English conditional pattern / narrowing statements:
        // - `if expr has value name { ... } [else/otherwise { ... }]`
        // - `if expr succeeds with name { ... } [else/otherwise { ... }]`
        // - `if expr fails with errName { ... } [else/otherwise { ... }]`
        let pattern_kind = if self.check_ident("has") && self.check_ident_at(1, "value") {
            self.bump();
            self.bump();
            Some(IfPatternKind::HasValue)
        } else if self.check_ident("succeeds") && self.check_ident_at(1, "with") {
            self.bump();
            self.bump();
            Some(IfPatternKind::SucceedsWith)
        } else if self.check_ident("fails") && self.check_ident_at(1, "with") {
            self.bump();
            self.bump();
            Some(IfPatternKind::FailsWith)
        } else {
            None
        };

        if let Some(kind) = pattern_kind {
            let (binding, binding_span) = self.expect_ident("binding name")?;
            let then_block = if self.eat(&TokenKind::FatArrow) {
                self.parse_single_stmt_or_block()?
            } else {
                self.parse_block()?
            };
            let mut end = then_block.span;
            let else_branch = if self.eat(&TokenKind::Else) || self.eat_ident("otherwise") {
                if self.check(&TokenKind::If) {
                    let nested = self.parse_if_stmt()?;
                    end = nested.span;
                    Some(ElseBranch::ElseIf(Box::new(nested)))
                } else if self.eat(&TokenKind::FatArrow) {
                    let eb = self.parse_single_stmt_or_block()?;
                    end = eb.span;
                    Some(ElseBranch::Else(eb))
                } else {
                    let eb = self.parse_block()?;
                    end = eb.span;
                    Some(ElseBranch::Else(eb))
                }
            } else {
                None
            };
            return Some(Stmt {
                kind: StmtKind::IfPattern {
                    subject: condition,
                    kind,
                    binding,
                    binding_span,
                    then_block,
                    else_branch,
                },
                span: start.merge(end),
            });
        }

        let then_block = if self.eat(&TokenKind::FatArrow) {
            self.parse_single_stmt_or_block()?
        } else {
            self.parse_block()?
        };
        let mut end = then_block.span;
        let else_branch = if self.eat(&TokenKind::Else) || self.eat_ident("otherwise") {
            if self.check(&TokenKind::If) {
                let nested = self.parse_if_stmt()?;
                end = nested.span;
                Some(ElseBranch::ElseIf(Box::new(nested)))
            } else if self.eat(&TokenKind::FatArrow) {
                let eb = self.parse_single_stmt_or_block()?;
                end = eb.span;
                Some(ElseBranch::Else(eb))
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

    fn parse_single_stmt_or_block(&mut self) -> Option<Block> {
        if self.check(&TokenKind::LBrace) {
            self.parse_block()
        } else {
            let stmt = self.parse_stmt()?;
            let sp = stmt.span;
            Some(Block {
                stmts: vec![stmt],
                span: sp,
            })
        }
    }

    fn parse_loop_invariants(&mut self) -> Vec<ContractClause> {
        let mut invariants = Vec::new();
        while self.eat_ident("invariant") {
            let istart = self.prev_span();
            let label = if matches!(self.peek().kind, TokenKind::StringLit(_))
                && self.peek_n(1).kind == TokenKind::Colon
            {
                let lbl = self.expect_string("invariant label").map(|(s, _)| s);
                self.bump();
                lbl
            } else {
                None
            };
            if let Some(expr) = self.with_expr_stops(&["invariant", "decreases"], |p| {
                p.parse_expr_no_struct_lit()
            }) {
                let span = istart.merge(expr.span);
                invariants.push(ContractClause { label, expr, span });
            } else {
                break;
            }
        }
        invariants
    }

    fn parse_while_stmt(&mut self) -> Option<Stmt> {
        let start = self.expect(&TokenKind::While, "'while'")?;
        let condition = self
            .with_expr_stops(&["invariant", "decreases"], |p| p.parse_expr_no_struct_lit())?;
        let mut invariants = Vec::new();
        let mut decreases = None;
        while self.check_ident("invariant") || self.check_ident("decreases") {
            if self.check_ident("invariant") {
                invariants.extend(self.parse_loop_invariants());
            } else if self.eat_ident("decreases") {
                let expr = self.with_expr_stops(&["invariant", "decreases"], |p| {
                    p.parse_expr_no_struct_lit()
                })?;
                decreases = Some(expr);
            }
        }
        let body = self.parse_block()?;
        Some(Stmt {
            span: start.merge(body.span),
            kind: StmtKind::While {
                condition,
                invariants,
                decreases,
                body,
            },
        })
    }

    fn parse_for_each_stmt(&mut self) -> Option<Stmt> {
        let start = self.expect_ident_word("for")?;
        let _ = self.eat_ident("each");
        let (var, _) = self.parse_spaced_name("loop variable name", &["in", "from"])?;

        if self.eat(&TokenKind::Comma) {
            let (val_var, _) = self.parse_spaced_name("value variable name", &["in"])?;
            self.expect_ident_word("in")?;
            let map_expr =
                self.with_expr_stops(&["invariant"], |p| p.parse_expr_no_struct_lit())?;
            let invariants = self.parse_loop_invariants();
            let body = self.parse_block()?;
            return Some(Stmt {
                span: start.merge(body.span),
                kind: StmtKind::ForEach {
                    var,
                    value_var: Some(val_var),
                    iterable: Iterable::Expr(map_expr),
                    invariants,
                    body,
                },
            });
        }

        if self.eat_ident("from") {
            let range_start = self.with_expr_stops(&["to", "through", "up"], |p| {
                p.parse_expr_no_struct_lit()
            })?;
            let inclusive = if self.eat_ident("through") {
                true
            } else if self.check_ident("up") && self.check_ident_at(1, "to") {
                self.bump();
                self.bump();
                false
            } else {
                self.expect_ident_word("to")?;
                false
            };
            let range_end =
                self.with_expr_stops(&["invariant"], |p| p.parse_expr_no_struct_lit())?;
            let invariants = self.parse_loop_invariants();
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
                    invariants,
                    body,
                },
            });
        }

        self.expect_ident_word("in")?;
        let iterable_expr =
            self.with_expr_stops(&["invariant"], |p| p.parse_expr_no_struct_lit())?;
        let iterable = if self.eat(&TokenKind::DotDotEq) {
            let range_end =
                self.with_expr_stops(&["invariant"], |p| p.parse_expr_no_struct_lit())?;
            Iterable::Range {
                start: iterable_expr,
                end: range_end,
                inclusive: true,
            }
        } else if self.eat(&TokenKind::DotDot) {
            let range_end =
                self.with_expr_stops(&["invariant"], |p| p.parse_expr_no_struct_lit())?;
            Iterable::Range {
                start: iterable_expr,
                end: range_end,
                inclusive: false,
            }
        } else {
            Iterable::Expr(iterable_expr)
        };
        let invariants = self.parse_loop_invariants();
        let body = self.parse_block()?;
        Some(Stmt {
            span: start.merge(body.span),
            kind: StmtKind::ForEach {
                var,
                value_var: None,
                iterable,
                invariants,
                body,
            },
        })
    }

    fn parse_wait_for_each_stmt(&mut self) -> Option<Stmt> {
        let start = if self.check_ident("await") {
            let sp = self.bump();
            self.expect_ident_word("for")?;
            let _ = self.eat_ident("each");
            sp
        } else {
            let sp = self.expect(&TokenKind::Wait, "'wait'")?;
            self.expect_ident_word("for")?;
            self.expect_ident_word("each")?;
            sp
        };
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
        let end = self.expect(&TokenKind::RBrace, "'}'")?;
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
        if !self.eat_ident("match") {
            self.expect(&TokenKind::Check, "'match' or 'check'")?;
        }
        let subject = self.parse_expr_no_struct_lit()?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut arms = Vec::new();
        while !self.check(&TokenKind::RBrace) && !matches!(self.peek().kind, TokenKind::Eof) {
            let arm_start = self.peek().span;
            let _ = self.eat(&TokenKind::When);
            let pattern = self.parse_arm_pattern()?;
            let guard = if self.eat(&TokenKind::If) || self.eat_ident("where") {
                Some(self.parse_expr_no_struct_lit()?)
            } else {
                None
            };
            let body = if self.eat(&TokenKind::FatArrow) {
                if self.check(&TokenKind::LBrace) {
                    self.parse_block()?
                } else {
                    let stmt = self.parse_stmt()?;
                    let sp = stmt.span;
                    Block {
                        stmts: vec![stmt],
                        span: sp,
                    }
                }
            } else {
                self.parse_block()?
            };
            let _ = self.eat(&TokenKind::Comma);
            arms.push(MatchArm {
                pattern,
                guard,
                span: arm_start.merge(body.span),
                body,
            });
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Some((subject, arms, end))
    }

    /// Parses top-level `when` arm patterns, allowing plain-English comma lists such as
    /// `when none, percentage(0), or fixed(0)` in addition to `or` / `|`.
    fn parse_arm_pattern(&mut self) -> Option<Pattern> {
        let first = self.parse_pattern()?;
        if !self.check(&TokenKind::Comma) {
            return Some(first);
        }
        let start = first.span;
        let mut alts = match first.kind {
            PatternKind::Or(items) => items,
            _ => vec![first],
        };
        while self.eat(&TokenKind::Comma) {
            let _ = self.eat(&TokenKind::Or);
            let next = self.parse_pattern()?;
            match next.kind {
                PatternKind::Or(items) => alts.extend(items),
                _ => alts.push(next),
            }
        }
        let end = alts.last().map(|p| p.span).unwrap_or(start);
        Some(Pattern {
            kind: PatternKind::Or(alts),
            span: start.merge(end),
        })
    }

    fn parse_pattern(&mut self) -> Option<Pattern> {
        let first = self.parse_single_pattern()?;
        if !self.check(&TokenKind::Or) && !self.check(&TokenKind::Pipe) {
            return Some(first);
        }
        let start = first.span;
        let mut alts = vec![first];
        while self.eat(&TokenKind::Or) || self.eat(&TokenKind::Pipe) {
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

        // `else` / `anything else` / `_` / `otherwise`
        if self.eat(&TokenKind::Else) {
            return Some(Pattern {
                kind: PatternKind::Wildcard,
                span: start,
            });
        }
        if self.check_ident("anything") && self.peek_n(1).kind == TokenKind::Else {
            self.bump();
            let end = self.bump();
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
                self.bump();
                return Some(Pattern {
                    kind: PatternKind::None,
                    span: start,
                });
            }
            TokenKind::True => {
                self.bump();
                return Some(Pattern {
                    kind: PatternKind::BoolLit(true),
                    span: start,
                });
            }
            TokenKind::False => {
                self.bump();
                return Some(Pattern {
                    kind: PatternKind::BoolLit(false),
                    span: start,
                });
            }
            TokenKind::IntLit(v) => {
                self.bump();
                return Some(Pattern {
                    kind: PatternKind::IntLit(v),
                    span: start,
                });
            }
            TokenKind::DecimalLit(v) => {
                self.bump();
                return Some(Pattern {
                    kind: PatternKind::DecimalLit(v),
                    span: start,
                });
            }
            TokenKind::Minus => {
                self.bump();
                match self.peek().kind.clone() {
                    TokenKind::IntLit(v) => {
                        let end = self.bump();
                        return Some(Pattern {
                            kind: PatternKind::IntLit(-v),
                            span: start.merge(end),
                        });
                    }
                    TokenKind::DecimalLit(v) => {
                        let end = self.bump();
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
                self.bump();
                return Some(Pattern {
                    kind: PatternKind::StringLit(s),
                    span: start,
                });
            }
            TokenKind::LBracket => {
                return self.parse_list_pattern();
            }
            TokenKind::LParen => {
                self.bump();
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
                | TokenKind::FatArrow
                | TokenKind::If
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
        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Some((fields, end))
    }

    fn parse_list_pattern(&mut self) -> Option<Pattern> {
        let start = self.expect(&TokenKind::LBracket, "'['")?;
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
        let end = self.expect(&TokenKind::RBracket, "']'")?;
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
            self.bump();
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

        // Symbolic comparisons (`==`, `!=`, `<`, `<=`, `>`, `>=`)
        let sym_op = match self.peek().kind {
            TokenKind::EqEq => Some(BinaryOp::Eq),
            TokenKind::BangEq => Some(BinaryOp::Neq),
            TokenKind::Lt => Some(BinaryOp::Lt),
            TokenKind::LtEq => Some(BinaryOp::Lte),
            TokenKind::Gt => Some(BinaryOp::Gt),
            TokenKind::GtEq => Some(BinaryOp::Gte),
            _ => None,
        };
        if let Some(op) = sym_op {
            self.bump();
            let right = self.parse_error_flow()?;
            let span = expr.span.merge(right.span);
            return Some(Expr {
                kind: ExprKind::Binary {
                    op,
                    left: Box::new(expr),
                    right: Box::new(right),
                },
                span,
            });
        }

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

        // Membership & range check: `x in xs` or `x in low..high` / `x in low..=high`
        if self.check_ident("in") && !self.is_active_stop_word_at(0) {
            self.bump();
            let haystack = self.parse_error_flow()?;
            let range_inclusive = if self.eat(&TokenKind::DotDotEq) {
                Some(true)
            } else if self.eat(&TokenKind::DotDot) {
                Some(false)
            } else {
                None
            };
            if let Some(inclusive) = range_inclusive {
                let high = self.parse_error_flow()?;
                let span = expr.span.merge(high.span);
                let low_cmp = Expr {
                    kind: ExprKind::Binary {
                        op: BinaryOp::Gte,
                        left: Box::new(expr.clone()),
                        right: Box::new(haystack),
                    },
                    span,
                };
                let high_cmp = Expr {
                    kind: ExprKind::Binary {
                        op: if inclusive { BinaryOp::Lte } else { BinaryOp::Lt },
                        left: Box::new(expr),
                        right: Box::new(high),
                    },
                    span,
                };
                return Some(Expr {
                    kind: ExprKind::Binary {
                        op: BinaryOp::And,
                        left: Box::new(low_cmp),
                        right: Box::new(high_cmp),
                    },
                    span,
                });
            }
            let span = expr.span.merge(haystack.span);
            return Some(Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident("contains".to_string()),
                        span,
                    }),
                    args: vec![CallArg::positional(haystack), CallArg::positional(expr)],
                    phrase_slots: None,
                },
                span,
            });
        }

        // Negated membership: `x not in xs` -> `not contains(xs, x)`
        if self.check_ident("not") && self.check_ident_at(1, "in") && !self.is_active_stop_word_at(0) {
            self.bump();
            self.bump();
            let haystack = self.parse_error_flow()?;
            let span = expr.span.merge(haystack.span);
            let call = Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident("contains".to_string()),
                        span,
                    }),
                    args: vec![CallArg::positional(haystack), CallArg::positional(expr)],
                    phrase_slots: None,
                },
                span,
            };
            return Some(Expr {
                kind: ExprKind::Unary {
                    op: UnaryOp::Not,
                    expr: Box::new(call),
                },
                span,
            });
        }

        if self.eat(&TokenKind::Is) {
            if self.check_ident("positive") || self.check_ident("negative") {
                let op = if self.eat_ident("positive") {
                    BinaryOp::Gt
                } else {
                    self.bump();
                    BinaryOp::Lt
                };
                let span = expr.span.merge(self.prev_span());
                let zero = Expr {
                    kind: ExprKind::IntLit(0),
                    span: self.prev_span(),
                };
                return Some(Expr {
                    kind: ExprKind::Binary {
                        op,
                        left: Box::new(expr),
                        right: Box::new(zero),
                    },
                    span,
                });
            }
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
            // `is ok`, `is error`, `is some`, `is none`, `is present`, `is missing`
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
            if self.eat_ident("some") || self.eat_ident("present") {
                let span = expr.span.merge(self.prev_span());
                return Some(Expr {
                    kind: ExprKind::StateCheck {
                        expr: Box::new(expr),
                        check: StateCheckKind::IsSome,
                    },
                    span,
                });
            }
            if self.eat(&TokenKind::None) || self.eat_ident("missing") {
                let span = expr.span.merge(self.prev_span());
                return Some(Expr {
                    kind: ExprKind::StateCheck {
                        expr: Box::new(expr),
                        check: StateCheckKind::IsNone,
                    },
                    span,
                });
            }
            // `is between <low> and <high>` (inclusive on both ends; single-evaluation subject)
            if self.eat_ident("between") {
                let low = self.parse_error_flow()?;
                if !self.eat(&TokenKind::And) {
                    let found = self.peek().clone();
                    self.diagnostics.push(
                        Diagnostic::error(
                            "E110",
                            format!(
                                "Expected 'and' after the lower bound in 'between ... and ...', found {:?}",
                                found.kind
                            ),
                            found.span,
                        )
                        .with_hint("Example: 'percent is between 0 and 100'"),
                    );
                    return None;
                }
                let high = self.parse_error_flow()?;
                let span = expr.span.merge(high.span);
                return Some(Expr {
                    kind: ExprKind::Between {
                        value: Box::new(expr),
                        low: Box::new(low),
                        high: Box::new(high),
                        negated: false,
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
                self.bump();
                self.bump();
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
                self.bump();
                self.bump();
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
            // `is in <xs>` / `is in <low>..<high>`
            if self.eat_ident("in") {
                let haystack = self.parse_error_flow()?;
                let span = expr.span.merge(haystack.span);
                return Some(Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr {
                            kind: ExprKind::Ident("contains".to_string()),
                            span,
                        }),
                        args: vec![CallArg::positional(haystack), CallArg::positional(expr)],
                        phrase_slots: None,
                    },
                    span,
                });
            }
            // `is not empty`, `is not missing`, `is not present`, `is not between`, `is not in <xs>`, or `is not <expr>`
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
                if self.eat_ident("missing") || self.eat(&TokenKind::None) {
                    let span = expr.span.merge(self.prev_span());
                    return Some(Expr {
                        kind: ExprKind::StateCheck {
                            expr: Box::new(expr),
                            check: StateCheckKind::IsSome,
                        },
                        span,
                    });
                }
                if self.eat_ident("present") || self.eat_ident("some") {
                    let span = expr.span.merge(self.prev_span());
                    return Some(Expr {
                        kind: ExprKind::StateCheck {
                            expr: Box::new(expr),
                            check: StateCheckKind::IsNone,
                        },
                        span,
                    });
                }
                if self.eat_ident("between") {
                    let low = self.parse_error_flow()?;
                    if !self.eat(&TokenKind::And) {
                        let found = self.peek().clone();
                        self.diagnostics.push(
                            Diagnostic::error(
                                "E110",
                                format!(
                                    "Expected 'and' after the lower bound in 'not between ... and ...', found {:?}",
                                    found.kind
                                ),
                                found.span,
                            )
                            .with_hint("Example: 'percent is not between 0 and 100'"),
                        );
                        return None;
                    }
                    let high = self.parse_error_flow()?;
                    let span = expr.span.merge(high.span);
                    return Some(Expr {
                        kind: ExprKind::Between {
                            value: Box::new(expr),
                            low: Box::new(low),
                            high: Box::new(high),
                            negated: true,
                        },
                        span,
                    });
                }
                if self.eat_ident("in") {
                    let haystack = self.parse_error_flow()?;
                    let span = expr.span.merge(haystack.span);
                    let call = Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("contains".to_string()),
                                span,
                            }),
                            args: vec![CallArg::positional(haystack), CallArg::positional(expr)],
                            phrase_slots: None,
                        },
                        span,
                    };
                    return Some(Expr {
                        kind: ExprKind::Unary {
                            op: UnaryOp::Not,
                            expr: Box::new(call),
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
        } else if !self.peek().newline_before
            && self.check_ident("exists")
            && self.peek_n(1).kind != TokenKind::LParen
        {
            let end = self.bump();
            let span = expr.span.merge(end);
            return Some(Expr {
                kind: ExprKind::StateCheck {
                    expr: Box::new(expr),
                    check: StateCheckKind::IsSome,
                },
                span,
            });
        }

        Some(expr)
    }

    fn parse_count(&mut self, positive: bool) -> Option<u32> {
        let t = self.peek().clone();
        if let TokenKind::IntLit(n) = t.kind
            && let Ok(n) = u32::try_from(n)
            && (!positive || n > 0)
            && n <= i32::MAX as u32
        {
            self.bump();
            return Some(n);
        }
        self.diagnostics.push(Diagnostic::error(
            "E110",
            if positive {
                "Expected a positive integer limit"
            } else {
                "Expected a non-negative integer duration"
            },
            t.span,
        ));
        None
    }

    fn parse_duration(&mut self) -> Option<u32> {
        let n = self.parse_count(false)?;
        if self.eat_ident("milliseconds") || self.eat_ident("millisecond") {
            return Some(n);
        }
        if !self.eat_ident("second") {
            self.expect_ident_word("seconds")?;
        }
        if n > i32::MAX as u32 / 1000 {
            self.diagnostics.push(Diagnostic::error(
                "E110",
                "Duration is too large",
                self.prev_span(),
            ));
            return None;
        }
        Some(n * 1000)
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
        if (self.check_ident("retry") && self.check_ident_at(1, "up"))
            || (self.check_ident("timeout") && self.check_ident_at(1, "after"))
        {
            let mut policy = RetryPolicy::default();
            if self.eat_ident("retry") {
                self.expect_ident_word("up")?;
                self.expect_ident_word("to")?;
                policy.retries = self.parse_count(true)?;
                if !self.eat_ident("time") {
                    self.expect_ident_word("times")?;
                }
                if self.check(&TokenKind::Wait)
                    && matches!(self.peek_n(1).kind, TokenKind::IntLit(_))
                {
                    self.bump();
                    policy.wait_ms = self.parse_duration()?;
                    self.expect_ident_word("between")?;
                    self.expect_ident_word("attempts")?;
                }
            }
            if self.eat_ident("timeout") {
                self.expect_ident_word("after")?;
                policy.timeout = Some(self.parse_duration()?);
            }
            expr = Expr {
                span: expr.span.merge(self.prev_span()),
                kind: ExprKind::Retry {
                    call: Box::new(expr),
                    policy,
                },
            };
        }
        if (self.check_ident("plus") || self.check_ident("minus"))
            && self.has_word_before_stmt_end("percent")
        {
            let subtract = self.check_ident("minus");
            self.bump();
            let rate = self.parse_additive()?;
            self.expect_ident_word("percent")?;
            self.expect_ident_word("rounded")?;
            self.expect_ident_word("to")?;
            let end = self.expect_ident_word("nearest")?;
            expr = Expr {
                span: expr.span.merge(end),
                kind: ExprKind::Percent {
                    value: Box::new(expr),
                    rate: Box::new(rate),
                    subtract,
                },
            };
        }

        loop {
            if self.check(&TokenKind::Then)
                && (self.check_ident_at(1, "transform")
                    || self.check_ident_at(1, "try")
                    || self.check_ident_at(1, "recover")
                    || (self.check_ident_at(1, "change") && self.check_ident_at(2, "error")))
            {
                self.bump(); // then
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
                    self.bump(); // change
                    self.bump(); // error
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
                self.bump(); // or
                let fail_span = self.bump(); // fail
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
                } else if self.eat_ident("via") || self.eat_ident("using") {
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
                self.bump(); // or
                self.bump(); // default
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
                self.bump(); // or
                self.bump(); // error
                self.expect(&TokenKind::LParen, "'('")?;
                let error_expr = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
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
        if self.check(&TokenKind::LParen) && self.is_arrow_lambda_at_lparen() {
            return self.parse_arrow_lambda();
        }
        let found = self.peek().clone();
        self.diagnostics.push(
            Diagnostic::error(
                "E110",
                format!("Expected '(...) => ...', 'with (...) {{ ... }}', or 'via <fn>', found {:?}", found.kind),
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
        if self.check(&TokenKind::Bang) {
            let bang = self.advance();
            self.diagnostics.push(
                Diagnostic::error("E101", "Unexpected '!' operator", bang.span).with_hint(
                    "Use plain-English 'not x' for boolean negation ('!' is used in fallible types like 'Int ! Text')",
                ),
            );
            return None;
        }
        if self.check_ident("not") && !matches!(self.peek_n(1).kind, TokenKind::Eof) {
            self.bump();
            let expr = self.parse_unary()?;
            return Some(Expr {
                span: start.merge(expr.span),
                kind: ExprKind::Unary {
                    op: UnaryOp::Not,
                    expr: Box::new(expr),
                },
            });
        }
        if self.check_ident("await")
            && !matches!(
                self.peek_n(1).kind,
                TokenKind::LParen | TokenKind::Assign | TokenKind::Colon | TokenKind::Dot | TokenKind::Eof
            )
        {
            self.bump(); // await
            let expr = self.parse_unary()?;
            return Some(Expr {
                span: start.merge(expr.span),
                kind: ExprKind::Await(Box::new(expr)),
            });
        }
        if self.check(&TokenKind::Wait) && self.check_ident_at(1, "for") {
            self.bump(); // wait
            self.bump(); // for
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
            if !self.peek().newline_before && self.eat(&TokenKind::LBracket) {
                let index = self.with_expr_stops(&[], |p| p.parse_expr())?;
                let end = self.expect(&TokenKind::RBracket, "']'")?;
                let span = expr.span.merge(end);
                expr = Expr {
                    kind: ExprKind::Index {
                        target: Box::new(expr),
                        index: Box::new(index),
                    },
                    span,
                };
                continue;
            }
            if !self.peek().newline_before && self.check(&TokenKind::Question) {
                if self.peek_n(1).kind == TokenKind::Dot {
                    self.bump();
                    self.bump();
                    let (field, end) = self.expect_member_word("optional field")?;
                    expr = Expr {
                        span: expr.span.merge(end),
                        kind: ExprKind::OptionalField {
                            target: Box::new(expr),
                            field,
                        },
                    };
                    continue;
                }
                let q = self.advance();
                self.diagnostics.push(
                    Diagnostic::error("E101", "Unexpected '?' operator", q.span).with_hint(
                        "Use 'or fail' to propagate errors in Clarity ('?' is used in optional types like 'Text?')",
                    ),
                );
                return None;
            }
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
                } else if !self.peek().newline_before
                    && let Some(cb) = self.try_parse_trailing_callback()?
                {
                    let span = expr.span.merge(self.prev_span());
                    expr = Expr {
                        kind: ExprKind::MethodCall {
                            receiver: Box::new(expr),
                            method: member,
                            args: vec![CallArg::positional(cb)],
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
                self.bump(); // with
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
                self.bump(); // as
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
        if matches!(self.peek().kind, TokenKind::Ident(_)) {
            return self.parse_ident_or_phrase_expr();
        }
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::IntLit(v) => {
                self.bump();
                Some(Expr {
                    kind: ExprKind::IntLit(v),
                    span: tok.span,
                })
            }
            TokenKind::DecimalLit(v) => {
                self.bump();
                Some(Expr {
                    kind: ExprKind::DecimalLit(v),
                    span: tok.span,
                })
            }
            TokenKind::True => {
                self.bump();
                Some(Expr {
                    kind: ExprKind::BoolLit(true),
                    span: tok.span,
                })
            }
            TokenKind::False => {
                self.bump();
                Some(Expr {
                    kind: ExprKind::BoolLit(false),
                    span: tok.span,
                })
            }
            TokenKind::None => {
                self.bump();
                Some(Expr {
                    kind: ExprKind::NoneLit,
                    span: tok.span,
                })
            }
            TokenKind::StringLit(s) => {
                self.bump();
                Some(Expr {
                    kind: ExprKind::StringLit(s),
                    span: tok.span,
                })
            }
            TokenKind::StringStart(first) => self.parse_interpolated_string(first, tok.span),
            TokenKind::LParen => {
                if self.is_arrow_lambda_at_lparen() {
                    return self.parse_arrow_lambda();
                }
                self.bump();
                let inner = self.with_expr_stops(&[], |p| p.parse_expr())?;
                self.expect(&TokenKind::RParen, "')'")?;
                Some(inner)
            }
            TokenKind::LBracket => self.parse_list_lit(),
            TokenKind::LBrace => self.parse_brace_lit(),
            TokenKind::If => self.parse_if_expr(),
            TokenKind::Ask | TokenKind::Tell => self.parse_receiver_call_expr(),
            TokenKind::Do if self.peek_n(1).kind == TokenKind::LBrace => {
                self.bump(); // do
                let block = self.parse_block()?;
                Some(Expr {
                    span: tok.span.merge(block.span),
                    kind: ExprKind::Lambda {
                        params: Vec::new(),
                        body: LambdaBody::Block(block),
                    },
                })
            }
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
        self.bump(); // StringStart
        let mut parts = Vec::new();
        if !first.is_empty() {
            parts.push(StringPart::Literal(first));
        }
        loop {
            let expr = self.with_expr_stops(&[], |p| p.parse_expr())?;
            parts.push(StringPart::Expr(expr));
            match self.peek().kind.clone() {
                TokenKind::StringMid(mid) => {
                    self.bump();
                    if !mid.is_empty() {
                        parts.push(StringPart::Literal(mid));
                    }
                }
                TokenKind::StringEnd(end_s) => {
                    let end_span = self.bump();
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
        let start = self.expect(&TokenKind::LBracket, "'['")?;
        let mut items = Vec::new();
        while !self.check(&TokenKind::RBracket) && !matches!(self.peek().kind, TokenKind::Eof) {
            items.push(self.with_expr_stops(&[], |p| p.parse_expr())?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let end = self.expect(&TokenKind::RBracket, "']'")?;
        Some(Expr {
            kind: ExprKind::ListLit(items),
            span: start.merge(end),
        })
    }

    /// Parses `{}` (empty map), `{ "k": v, ... }` (map literal), or `{ field: val, ... }` (JS object literal).
    fn parse_brace_lit(&mut self) -> Option<Expr> {
        let start = self.expect(&TokenKind::LBrace, "'{'")?;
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
            let end = self.expect(&TokenKind::RBrace, "'}'")?;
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
        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Some(Expr {
            kind: ExprKind::MapLit(entries),
            span: start.merge(end),
        })
    }

    fn parse_if_expr(&mut self) -> Option<Expr> {
        let start = self.expect(&TokenKind::If, "'if'")?;
        let condition = self.parse_expr_no_struct_lit()?;
        let then_expr = if self.eat(&TokenKind::FatArrow) || self.eat(&TokenKind::Then) {
            self.with_expr_stops(&["otherwise"], |p| p.parse_expr())?
        } else {
            self.expect(&TokenKind::LBrace, "'{'")?;
            let e = self.parse_expr()?;
            self.expect(&TokenKind::RBrace, "'}'")?;
            e
        };
        if !self.eat(&TokenKind::Else) && !self.eat_ident("otherwise") {
            self.expect(&TokenKind::Else, "'else' or 'otherwise'")?;
        }
        let (else_expr, end) = if self.eat(&TokenKind::FatArrow) {
            let e = self.parse_expr()?;
            let sp = e.span;
            (e, sp)
        } else if self.check(&TokenKind::LBrace) {
            self.bump();
            let e = self.parse_expr()?;
            let sp = self.expect(&TokenKind::RBrace, "'}'")?;
            (e, sp)
        } else {
            let e = self.parse_expr()?;
            let sp = e.span;
            (e, sp)
        };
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
        let start = self.bump(); // ask | tell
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
                self.bump(); // then
                continue;
            }
            break;
        }

        Some(current)
    }

    fn parse_method_phrase_call(&mut self) -> Option<MethodPhraseCall> {
        let (first_word, _) = self.expect_member_word("method name")?;
        let first_words = vec![first_word];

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

    fn is_arrow_lambda_at_lparen(&self) -> bool {
        if self.peek().kind != TokenKind::LParen {
            return false;
        }
        let mut i = 1usize;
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
        !self.peek_n(i).newline_before && self.peek_n(i).kind == TokenKind::FatArrow
    }

    fn parse_arrow_lambda(&mut self) -> Option<Expr> {
        let start = self.peek().span;
        let params = self.parse_lambda_params()?;
        self.expect(&TokenKind::FatArrow, "'=>'")?;
        let body = if self.check(&TokenKind::LBrace) {
            self.parse_lambda_body()?
        } else {
            let expr = self.parse_expr()?;
            LambdaBody::Expr(Box::new(expr))
        };
        Some(Expr {
            span: start.merge(self.prev_span()),
            kind: ExprKind::Lambda { params, body },
        })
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
            let start = self.bump(); // do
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
        if self.eat_ident("returning") || self.eat_ident("returns") {
            let expr = self.parse_expr()?;
            return Some(LambdaBody::Expr(Box::new(expr)));
        }
        let block = self.parse_block()?;
        if block.stmts.len() == 1
            && let StmtKind::Expr(expr) = &block.stmts[0].kind
        {
            return Some(LambdaBody::Expr(Box::new(expr.clone())));
        }
        Some(LambdaBody::Block(block))
    }

    fn parse_query(&mut self) -> Option<Expr> {
        let start = self.bump();
        let list = Box::new(self.parse_postfix()?);
        let mut filters = Vec::new();
        while self.eat_ident("where") {
            filters.push(self.parse_expr()?);
        }
        let order = if self.eat_ident("order") {
            self.expect_ident_word("by")?;
            let (field, _) = self.expect_member_word("sort field")?;
            let desc = self.eat_ident("descending");
            if !desc {
                self.eat_ident("ascending");
            }
            Some((field, desc))
        } else {
            None
        };
        let take = if self.eat_ident("take") {
            Some(Box::new(self.parse_additive()?))
        } else {
            None
        };
        let mut result = Expr {
            span: start.merge(self.prev_span()),
            kind: ExprKind::Rows {
                list,
                filters,
                order,
                take,
            },
        };
        let fast_sum = self.check_ident("fast") && self.check_ident_at(1, "sum");
        let sum = if fast_sum {
            self.bump();
            self.bump();
            true
        } else {
            self.eat_ident("sum")
        };
        if sum || self.eat_ident("select") {
            let transform = Box::new(self.parse_expr()?);
            result = Expr {
                span: start.merge(transform.span),
                kind: ExprKind::MapList {
                    item_var: QUERY_ROW.into(),
                    list: Box::new(result),
                    transform,
                },
            };
        }
        if sum {
            result = Expr {
                span: result.span,
                kind: if fast_sum {
                    ExprKind::FastSumOf(Box::new(result))
                } else {
                    ExprKind::SumOf(Box::new(result))
                },
            };
        } else {
            if self.eat_ident("distinct") {
                result = Expr {
                    span: start.merge(self.prev_span()),
                    kind: ExprKind::Distinct(Box::new(result)),
                };
            }
            if self.eat_ident("first") {
                result = Expr {
                    span: start.merge(self.prev_span()),
                    kind: ExprKind::ItemAt {
                        list: Box::new(result),
                        index: Box::new(Expr {
                            span: start,
                            kind: ExprKind::IntLit(0),
                        }),
                    },
                };
            }
        }
        Some(result)
    }

    fn parse_provide_bindings(&mut self) -> Option<Vec<ProvideBinding>> {
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut bindings = Vec::new();
        while !self.check(&TokenKind::RBrace) && !matches!(self.peek().kind, TokenKind::Eof) {
            let (cap, cspan) = self.expect_ident("capability name")?;
            let mut handlers = Vec::new();
            let mut bspan = cspan;
            if self.eat(&TokenKind::Colon) {
                self.expect(&TokenKind::LBrace, "'{'")?;
                while !self.check(&TokenKind::RBrace)
                    && !matches!(self.peek().kind, TokenKind::Eof)
                {
                    self.eat(&TokenKind::Semicolon);
                    if self.check(&TokenKind::RBrace) {
                        break;
                    }
                    let mstart = if self.eat_ident("function") || self.eat_ident("fn") {
                        self.prev_span()
                    } else {
                        self.peek().span
                    };
                    let (mname, _) = self.expect_ident("handler method name")?;
                    self.expect(&TokenKind::LParen, "'('")?;
                    let mut params = Vec::new();
                    while !self.check(&TokenKind::RParen)
                        && !matches!(self.peek().kind, TokenKind::Eof)
                    {
                        let (pname, pspan) = self.expect_ident("parameter name")?;
                        let pty = if self.eat(&TokenKind::Colon) {
                            self.parse_type_expr()?
                        } else {
                            TypeExpr {
                                kind: TypeExprKind::Named("Unknown".to_string()),
                                span: pspan,
                            }
                        };
                        params.push(ParamDecl {
                            name: pname,
                            ty: pty,
                            decorators: Vec::new(),
                            span: pspan,
                        });
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    self.expect(&TokenKind::RParen, "')'")?;
                    let return_type =
                        if self.eat_ident("returns") || self.eat(&TokenKind::Arrow) {
                            Some(self.parse_type_expr()?)
                        } else {
                            None
                        };
                    let mbody = self.parse_block()?;
                    let mspan = mstart.merge(mbody.span);
                    handlers.push(CapabilityHandlerMethod {
                        name: mname,
                        params,
                        return_type,
                        body: mbody,
                        span: mspan,
                    });
                    self.eat(&TokenKind::Comma);
                }
                let hend = self.expect(&TokenKind::RBrace, "'}'")?;
                bspan = cspan.merge(hend);
            }
            bindings.push(ProvideBinding {
                capability: cap,
                handlers,
                span: bspan,
            });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(&TokenKind::RBrace, "'}'")?;
        Some(bindings)
    }

    fn parse_ident_or_phrase_expr(&mut self) -> Option<Expr> {
        let start = self.peek().span;

        // Resumable algebraic effect handler expression:
        //   `handle { Cap: { function op(...) { ... resume(v) ... } } } { body }`
        if self.check_ident("handle") && self.peek_n(1).kind == TokenKind::LBrace {
            self.bump();
            let bindings = self.parse_provide_bindings()?;
            let body = self.parse_block()?;
            return Some(Expr {
                span: start.merge(body.span),
                kind: ExprKind::Handle { bindings, body },
            });
        }

        // Delimited continuation resumption inside a `handle` handler:
        //   `resume(value)`
        if self.check_ident("resume") && self.peek_n(1).kind == TokenKind::LParen {
            self.bump();
            self.expect(&TokenKind::LParen, "'('")?;
            let arg = self.with_expr_stops(&[], |p| p.parse_expr())?;
            let end = self.expect(&TokenKind::RParen, "')'")?;
            return Some(Expr {
                span: start.merge(end),
                kind: ExprKind::Resume(Box::new(arg)),
            });
        }

        if self.check_ident("for") && self.check_ident_at(1, "each") {
            self.bump();
            self.bump();
            let item = self.expect_ident("item name")?.0;
            self.expect_ident_word("in")?;
            let list = Box::new(self.parse_postfix()?);
            self.expect_ident_word("run")?;
            self.expect_ident_word("up")?;
            self.expect_ident_word("to")?;
            let limit = self.parse_count(true)?;
            self.expect_ident_word("at")?;
            self.expect_ident_word("once")?;
            self.expect_ident_word("collect")?;
            let call = Box::new(self.parse_postfix()?);
            return Some(Expr {
                span: start.merge(call.span),
                kind: ExprKind::Batch {
                    item,
                    list,
                    limit,
                    call,
                },
            });
        }
        if self.check_ident("from")
            && matches!(
                self.peek_n(1).kind,
                TokenKind::Ident(_) | TokenKind::LBracket
            )
            && !self.peek_n(1).newline_before
        {
            return self.parse_query();
        }
        if self.check_ident("round") && self.has_word_before_stmt_end("nearest") {
            self.bump();
            let value = self.parse_additive()?;
            self.expect_ident_word("to")?;
            let end = self.expect_ident_word("nearest")?;
            return Some(Expr {
                span: start.merge(end),
                kind: ExprKind::Round(Box::new(value)),
            });
        }
        if self.check_ident("clamp") && self.has_word_before_stmt_end("between") {
            self.bump();
            let value = Box::new(self.parse_additive()?);
            self.expect_ident_word("between")?;
            let low = Box::new(self.parse_additive()?);
            self.expect(&TokenKind::And, "'and'")?;
            let high = Box::new(self.parse_additive()?);
            return Some(Expr {
                span: start.merge(high.span),
                kind: ExprKind::Clamp { value, low, high },
            });
        }
        // Inline lambda: `with (x) { ... }`
        if self.is_trailing_with_callback_at(0) {
            return self.parse_inline_with_lambda();
        }

        // `new Type(...)`
        if self.check_ident("new") && !matches!(self.peek_n(1).kind, TokenKind::LParen) {
            self.bump();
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
            let args = if self.check(&TokenKind::LParen) && !self.peek().newline_before {
                let mut a = self.parse_paren_args()?;
                if let Some(cb) = self.try_parse_trailing_callback()? {
                    a.push(CallArg::positional(cb));
                }
                a
            } else if !self.peek().newline_before
                && let Some(cb) = self.try_parse_trailing_callback()?
            {
                vec![CallArg::positional(cb)]
            } else {
                self.parse_paren_args()?
            };
            return Some(Expr {
                span: start.merge(self.prev_span()),
                kind: ExprKind::New {
                    callee: Box::new(callee),
                    args,
                },
            });
        }

        // Built-in plain-English collection/utility phrases (work both with and without parens):
        // `copy [of] base with { ... }` -> record update
        if self.check_ident("copy")
            && !self.peek_n(1).newline_before
            && self.peek_n(1).kind != TokenKind::LParen
            && self.has_word_before_stmt_end("with")
        {
            self.bump(); // copy
            let _ = self.eat_ident("of");
            return self.parse_postfix();
        }

        // `keep <var> in <list> where <predicate>` -> FilterList
        if self.check_ident("keep")
            && matches!(self.peek_n(1).kind, TokenKind::Ident(_))
            && self.check_ident_at(2, "in")
        {
            self.bump(); // keep
            let (item_var, _) = self.expect_ident("item variable name")?;
            self.expect_ident_word("in")?;
            let list = self.parse_phrase_operand()?;
            self.expect_ident_word("where")?;
            let predicate = self.parse_expr_no_struct_lit()?;
            return Some(Expr {
                span: start.merge(predicate.span),
                kind: ExprKind::FilterList {
                    item_var,
                    list: Box::new(list),
                    predicate: Box::new(predicate),
                },
            });
        }

        // `collect <transform> for [each] <var> in <list>` -> MapList
        if self.check_ident("collect")
            && !self.peek_n(1).newline_before
            && self.peek_n(1).kind != TokenKind::LParen
            && self.has_word_before_stmt_end("for")
        {
            self.bump(); // collect
            let transform = self.with_expr_stops(&["for"], |p| p.parse_expr_no_struct_lit())?;
            self.expect_ident_word("for")?;
            let _ = self.eat_ident("each");
            let (item_var, _) = self.expect_ident("item variable name")?;
            self.expect_ident_word("in")?;
            let list = self.parse_phrase_operand()?;
            return Some(Expr {
                span: start.merge(list.span),
                kind: ExprKind::MapList {
                    item_var,
                    list: Box::new(list),
                    transform: Box::new(transform),
                },
            });
        }

        // `join <list> with <sep>` (never conflicts with `join(a, b)` function call!)
        if self.check_ident("join")
            && !self.peek_n(1).newline_before
            && self.peek_n(1).kind != TokenKind::LParen
            && self.has_word_before_stmt_end("with")
        {
            self.bump(); // join
            let list = self.with_expr_stops(&["with"], |p| p.parse_phrase_operand())?;
            self.expect_ident_word("with")?;
            let sep = self.parse_phrase_operand()?;
            return Some(Expr {
                span: start.merge(sep.span),
                kind: ExprKind::JoinText {
                    list: Box::new(list),
                    sep: Box::new(sep),
                },
            });
        }

        // `length of <expr>` / `size of <expr>`
        if (self.check_ident("length") || self.check_ident("size"))
            && self.check_ident_at(1, "of")
            && !self.peek_n(2).newline_before
        {
            self.bump();
            self.bump();
            let arg = self.parse_phrase_operand()?;
            return Some(Expr {
                span: start.merge(self.prev_span()),
                kind: ExprKind::LengthOf(Box::new(arg)),
            });
        }

        // `fast sum of <list>` (opt-in associative SIMD reduction)
        if self.check_ident("fast")
            && self.check_ident_at(1, "sum")
            && self.check_ident_at(2, "of")
            && !self.peek_n(3).newline_before
        {
            self.bump();
            self.bump();
            self.bump();
            let list = self.parse_phrase_operand()?;
            return Some(Expr {
                span: start.merge(self.prev_span()),
                kind: ExprKind::FastSumOf(Box::new(list)),
            });
        }

        // `sum of <list>`
        if self.check_ident("sum")
            && self.check_ident_at(1, "of")
            && !self.peek_n(2).newline_before
        {
            self.bump();
            self.bump();
            let list = self.parse_phrase_operand()?;
            return Some(Expr {
                span: start.merge(self.prev_span()),
                kind: ExprKind::SumOf(Box::new(list)),
            });
        }

        // `first [item] of <list>` -> `ItemAt { index: 0, list }`
        if self.check_ident("first")
            && ((self.check_ident_at(1, "of") && !self.peek_n(2).newline_before)
                || (self.check_ident_at(1, "item")
                    && self.check_ident_at(2, "of")
                    && !self.peek_n(3).newline_before))
        {
            self.bump(); // first
            let _ = self.eat_ident("item");
            self.bump(); // of
            let list = self.parse_phrase_operand()?;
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

        // `last [item] of <list>` -> `LastOf(list)`
        if self.check_ident("last")
            && ((self.check_ident_at(1, "of") && !self.peek_n(2).newline_before)
                || (self.check_ident_at(1, "item")
                    && self.check_ident_at(2, "of")
                    && !self.peek_n(3).newline_before))
        {
            self.bump(); // last
            let _ = self.eat_ident("item");
            self.bump(); // of
            let list = self.parse_phrase_operand()?;
            let sp = start.merge(self.prev_span());
            return Some(Expr {
                kind: ExprKind::LastOf(Box::new(list)),
                span: sp,
            });
        }

        // `item at <idx> in <list>`
        if self.check_ident("item")
            && self.check_ident_at(1, "at")
            && !self.peek_n(2).newline_before
        {
            self.bump();
            self.bump();
            let index = self.with_expr_stops(&["in"], |p| p.parse_phrase_operand())?;
            self.expect_ident_word("in")?;
            let list = self.parse_phrase_operand()?;
            return Some(Expr {
                span: start.merge(self.prev_span()),
                kind: ExprKind::ItemAt {
                    index: Box::new(index),
                    list: Box::new(list),
                },
            });
        }

        // `lookup <key> in <map>`
        if self.check_ident("lookup")
            && !self.peek_n(1).newline_before
            && (self.peek_n(1).kind != TokenKind::LParen || self.is_paren_followed_by(1, "in"))
            && self.has_word_before_stmt_end("in")
        {
            self.bump(); // lookup
            let key = self.with_expr_stops(&["in"], |p| p.parse_phrase_operand())?;
            self.expect_ident_word("in")?;
            let map = self.parse_phrase_operand()?;
            return Some(Expr {
                span: start.merge(self.prev_span()),
                kind: ExprKind::ValueAt {
                    key: Box::new(key),
                    map: Box::new(map),
                },
            });
        }

        // `value for <key> in <map>`
        if self.check_ident("value")
            && self.check_ident_at(1, "for")
            && !self.peek_n(2).newline_before
        {
            self.bump();
            self.bump();
            let key = self.with_expr_stops(&["in"], |p| p.parse_phrase_operand())?;
            self.expect_ident_word("in")?;
            let map = self.parse_phrase_operand()?;
            return Some(Expr {
                span: start.merge(self.prev_span()),
                kind: ExprKind::ValueAt {
                    key: Box::new(key),
                    map: Box::new(map),
                },
            });
        }

        // `keys of <map>`
        if self.check_ident("keys")
            && self.check_ident_at(1, "of")
            && !self.peek_n(2).newline_before
        {
            self.bump();
            self.bump();
            let map = self.parse_phrase_operand()?;
            return Some(self.make_builtin_call("keys_of", vec![map], start));
        }

        // `text of <val>`
        if self.check_ident("text")
            && self.check_ident_at(1, "of")
            && !self.peek_n(2).newline_before
        {
            self.bump();
            self.bump();
            let val = self.parse_phrase_operand()?;
            return Some(self.make_builtin_call("to_text", vec![val], start));
        }

        // `parse integer/whole from <raw>`
        if self.check_ident("parse")
            && (self.check_ident_at(1, "whole") || self.check_ident_at(1, "integer"))
            && self.check_ident_at(2, "from")
            && !self.peek_n(3).newline_before
        {
            self.bump();
            self.bump();
            self.bump();
            let raw = self.parse_phrase_operand()?;
            return Some(self.make_builtin_call("parse_int", vec![raw], start));
        }

        // `parse float/decimal from <raw>`
        if self.check_ident("parse")
            && (self.check_ident_at(1, "decimal") || self.check_ident_at(1, "float"))
            && self.check_ident_at(2, "from")
            && !self.peek_n(3).newline_before
        {
            self.bump();
            self.bump();
            self.bump();
            let raw = self.parse_phrase_operand()?;
            return Some(self.make_builtin_call("parse_float", vec![raw], start));
        }

        // `divide <a> by <b>` (works with or without parens; `divide(a, b)` remains a normal call!)
        if self.check_ident("divide")
            && !self.peek_n(1).newline_before
            && ((self.peek_n(1).kind == TokenKind::LParen && self.is_paren_followed_by(1, "by"))
                || (self.peek_n(1).kind != TokenKind::LParen
                    && self.has_word_before_stmt_end("by")))
        {
            self.bump();
            let a = self.with_expr_stops(&["by"], |p| p.parse_phrase_operand())?;
            self.expect_ident_word("by")?;
            let b = self.parse_phrase_operand()?;
            return Some(self.make_builtin_call("safe_divide", vec![a, b], start));
        }

        // `all ok from <list>`
        if self.check_ident("all")
            && self.check_ident_at(1, "ok")
            && self.check_ident_at(2, "from")
            && !self.peek_n(3).newline_before
        {
            self.bump();
            self.bump();
            self.bump();
            let list = self.parse_phrase_operand()?;
            return Some(self.make_builtin_call("all_ok", vec![list], start));
        }

        // Single-token identifier (`camelCase` values / `PascalCase` types — no spaces)
        let (first_word, span) = if !self.is_expr_word_stopper(0)
            && matches!(self.peek().kind, TokenKind::Ident(_))
        {
            let tok = self.advance();
            let sp = tok.span;
            match tok.kind {
                TokenKind::Ident(w) => (w, sp),
                _ => unreachable!(),
            }
        } else {
            let tok = self.peek().clone();
            self.diagnostics.push(Diagnostic::error(
                "E110",
                format!("Expected expression, found {:?}", tok.kind),
                tok.span,
            ));
            return None;
        };
        let words = vec![first_word];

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

        // Case 1b: Lone trailing callback `callee with (x) { ... }`, `callee with (x) returning ...`,
        // or `callee do { ... }` without empty `()`.
        if !self.peek().newline_before
            && let Some(cb) = self.try_parse_trailing_callback()?
        {
            let callee_name = canonicalize_phrase_head(&words, true);
            return Some(Expr {
                span: start.merge(self.prev_span()),
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident(callee_name),
                        span,
                    }),
                    args: vec![CallArg::positional(cb)],
                    phrase_slots: None,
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

    /// Parses one operand for a built-in plain-English phrase (`first of items`, `lookup "k" in counts`):
    /// accepts either a parenthesized full expression `(expr)` or a single postfix operand
    /// (literal, name, list/map literal, field access, index, or call).
    fn parse_phrase_operand(&mut self) -> Option<Expr> {
        if self.check(&TokenKind::LParen) {
            self.parse_single_paren_expr()
        } else {
            self.parse_postfix()
        }
    }

    /// True if `word` appears at nesting depth 0 before `{`, newline, `;`, or EOF.
    fn has_word_before_block(&self, word: &str) -> bool {
        let mut i = 1usize;
        let mut depth = 0usize;
        loop {
            let tok = self.peek_n(i);
            if depth == 0 && (tok.newline_before || matches!(tok.kind, TokenKind::Eof | TokenKind::Semicolon | TokenKind::LBrace)) {
                return false;
            }
            match &tok.kind {
                TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => depth += 1,
                TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                    if depth == 0 {
                        return false;
                    }
                    depth -= 1;
                }
                TokenKind::Ident(w) if depth == 0 && w == word => return true,
                TokenKind::Eof => return false,
                _ => {}
            }
            i += 1;
        }
    }

    /// True if `word` appears at nesting depth 0 before statement/delimiter end on the same line.
    fn has_word_before_stmt_end(&self, word: &str) -> bool {
        let mut i = 1usize;
        let mut depth = 0usize;
        loop {
            let tok = self.peek_n(i);
            if depth == 0 && (tok.newline_before || matches!(tok.kind, TokenKind::Eof | TokenKind::Semicolon | TokenKind::Comma)) {
                return false;
            }
            match &tok.kind {
                TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => depth += 1,
                TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                    if depth == 0 {
                        return false;
                    }
                    depth -= 1;
                }
                TokenKind::Ident(w) if depth == 0 && w == word => return true,
                TokenKind::Eof => return false,
                _ => {}
            }
            i += 1;
        }
    }

    /// True if the `(...)` group starting at `lparen_offset` is immediately followed by `Ident(word)`.
    fn is_paren_followed_by(&self, lparen_offset: usize, word: &str) -> bool {
        if self.peek_n(lparen_offset).kind != TokenKind::LParen {
            return false;
        }
        let mut i = lparen_offset + 1;
        let mut depth = 1usize;
        while depth > 0 {
            match self.peek_n(i).kind {
                TokenKind::LParen => depth += 1,
                TokenKind::RParen => depth -= 1,
                TokenKind::Eof => return false,
                _ => {}
            }
            i += 1;
        }
        matches!(&self.peek_n(i).kind, TokenKind::Ident(w) if w == word)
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
        matches!(self.peek().kind, TokenKind::Ident(_))
            && !self.peek_n(1).newline_before
            && self.peek_n(1).kind == TokenKind::Colon
    }

    /// True if a single same-line connector `Ident` starts a mixfix call continuation slot
    /// (e.g. `to (subtotal)`, `with (items)`, `using (discount)`),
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
        let tok0 = self.peek_n(0);
        let tok1 = self.peek_n(1);
        if tok0.newline_before || tok1.newline_before {
            return false;
        }
        matches!(
            &tok0.kind,
            TokenKind::Ident(w)
                if !matches!(
                    w.as_str(),
                    "returning" | "returns" | "emitting" | "fails" | "otherwise"
                )
        ) && tok1.kind == TokenKind::LParen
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
            let (fname, fspan) = self.expect_member_word("field name")?;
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
        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Some((fields, end))
    }
}

fn expr_mentions_ident(expr: &Expr, target: &str) -> bool {
    match &expr.kind {
        ExprKind::Ident(name) => name == target,
        ExprKind::Unary { expr, .. }
        | ExprKind::StateCheck { expr, .. }
        | ExprKind::IsEmpty { expr, .. }
        | ExprKind::OrFail(expr)
        | ExprKind::LengthOf(expr)
        | ExprKind::Round(expr)
        | ExprKind::LastOf(expr)
        | ExprKind::SumOf(expr)
        | ExprKind::FastSumOf(expr)
        | ExprKind::Distinct(expr)
        | ExprKind::Await(expr) => expr_mentions_ident(expr, target),
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index {
            target: left,
            index: right,
        }
        | ExprKind::Percent {
            value: left,
            rate: right,
            ..
        }
        | ExprKind::OrDefault {
            expr: left,
            fallback: right,
        } => expr_mentions_ident(left, target) || expr_mentions_ident(right, target),
        ExprKind::Between {
            value, low, high, ..
        }
        | ExprKind::Clamp { value, low, high } => {
            expr_mentions_ident(value, target)
                || expr_mentions_ident(low, target)
                || expr_mentions_ident(high, target)
        }
        ExprKind::FieldAccess { target: base, .. }
        | ExprKind::OptionalField { target: base, .. } => expr_mentions_ident(base, target),
        ExprKind::IfExpr {
            condition,
            then_expr,
            else_expr,
        } => {
            expr_mentions_ident(condition, target)
                || expr_mentions_ident(then_expr, target)
                || expr_mentions_ident(else_expr, target)
        }
        ExprKind::Call { callee, args, .. } => {
            expr_mentions_ident(callee, target)
                || args.iter().any(|a| expr_mentions_ident(&a.value, target))
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            expr_mentions_ident(receiver, target)
                || args.iter().any(|a| expr_mentions_ident(&a.value, target))
        }
        _ => false,
    }
}

fn derive_fn_prefix(name: &str) -> String {
    let mut chars = name.chars();
    match chars.next() {
        Some(c) => format!("{}{}", c.to_ascii_lowercase(), chars.as_str()),
        None => String::new(),
    }
}

fn synthesize_record_derives(
    records: &[RecordDecl],
    existing_fns: &[FunctionDecl],
) -> Vec<FunctionDecl> {
    use std::collections::BTreeSet;
    let existing: BTreeSet<&str> = existing_fns.iter().map(|f| f.name.as_str()).collect();
    let eq_recs: BTreeSet<&str> = records
        .iter()
        .filter(|r| r.derives.iter().any(|d| d == "Eq"))
        .map(|r| r.name.as_str())
        .collect();
    let show_recs: BTreeSet<&str> = records
        .iter()
        .filter(|r| r.derives.iter().any(|d| d == "Show"))
        .map(|r| r.name.as_str())
        .collect();
    let json_recs: BTreeSet<&str> = records
        .iter()
        .filter(|r| r.derives.iter().any(|d| d == "Json"))
        .map(|r| r.name.as_str())
        .collect();

    let mut out = Vec::new();
    for rec in records {
        if rec.derives.is_empty() {
            continue;
        }
        let sp = rec.span;
        let prefix = derive_fn_prefix(&rec.name);
        let rec_ty = if rec.type_params.is_empty() {
            TypeExpr {
                kind: TypeExprKind::Named(rec.name.clone()),
                span: sp,
            }
        } else {
            TypeExpr {
                kind: TypeExprKind::Generic {
                    name: rec.name.clone(),
                    args: rec
                        .type_params
                        .iter()
                        .map(|tp| TypeExpr {
                            kind: TypeExprKind::Named(tp.clone()),
                            span: sp,
                        })
                        .collect(),
                },
                span: sp,
            }
        };

        for trait_name in &rec.derives {
            match trait_name.as_str() {
                "Eq" => {
                    let fn_name = format!("{prefix}Equals");
                    if existing.contains(fn_name.as_str()) {
                        continue;
                    }
                    let mut cond: Option<Expr> = None;
                    for f in &rec.fields {
                        let a_f = Expr {
                            kind: ExprKind::FieldAccess {
                                target: Box::new(Expr {
                                    kind: ExprKind::Ident("a".to_string()),
                                    span: sp,
                                }),
                                field: f.name.clone(),
                            },
                            span: sp,
                        };
                        let b_f = Expr {
                            kind: ExprKind::FieldAccess {
                                target: Box::new(Expr {
                                    kind: ExprKind::Ident("b".to_string()),
                                    span: sp,
                                }),
                                field: f.name.clone(),
                            },
                            span: sp,
                        };
                        let cmp = match &f.ty.kind {
                            TypeExprKind::Named(other) if eq_recs.contains(other.as_str()) => Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr {
                                        kind: ExprKind::Ident(format!(
                                            "{}Equals",
                                            derive_fn_prefix(other)
                                        )),
                                        span: sp,
                                    }),
                                    args: vec![CallArg::positional(a_f), CallArg::positional(b_f)],
                                    phrase_slots: None,
                                },
                                span: sp,
                            },
                            TypeExprKind::List(_) | TypeExprKind::Map(_, _) => Expr {
                                kind: ExprKind::Binary {
                                    op: BinaryOp::Eq,
                                    left: Box::new(Expr {
                                        kind: ExprKind::LengthOf(Box::new(a_f)),
                                        span: sp,
                                    }),
                                    right: Box::new(Expr {
                                        kind: ExprKind::LengthOf(Box::new(b_f)),
                                        span: sp,
                                    }),
                                },
                                span: sp,
                            },
                            _ => Expr {
                                kind: ExprKind::Binary {
                                    op: BinaryOp::Eq,
                                    left: Box::new(a_f),
                                    right: Box::new(b_f),
                                },
                                span: sp,
                            },
                        };
                        cond = Some(match cond {
                            None => cmp,
                            Some(prev) => Expr {
                                kind: ExprKind::Binary {
                                    op: BinaryOp::And,
                                    left: Box::new(prev),
                                    right: Box::new(cmp),
                                },
                                span: sp,
                            },
                        });
                    }
                    let ret_expr = cond.unwrap_or(Expr {
                        kind: ExprKind::BoolLit(true),
                        span: sp,
                    });
                    out.push(FunctionDecl {
                        retryable: false,
                        is_pure: true,
                        public: rec.public,
                        is_async: false,
                        is_generator: false,
                        name: fn_name,
                        type_params: rec.type_params.clone(),
                        phrase_slots: Vec::new(),
                        params: vec![
                            ParamDecl {
                                name: "a".to_string(),
                                ty: rec_ty.clone(),
                                decorators: Vec::new(),
                                span: sp,
                            },
                            ParamDecl {
                                name: "b".to_string(),
                                ty: rec_ty.clone(),
                                decorators: Vec::new(),
                                span: sp,
                            },
                        ],
                        return_type: Some(TypeExpr {
                            kind: TypeExprKind::Named("Boolean".to_string()),
                            span: sp,
                        }),
                        uses: Vec::new(),
                        requires: Vec::new(),
                        ensures: Vec::new(),
                        decreases: None,
                        budget: None,
                        body: FunctionBody::Portable(Block {
                            stmts: vec![Stmt {
                                kind: StmtKind::Return(Some(ret_expr)),
                                span: sp,
                            }],
                            span: sp,
                        }),
                        span: sp,
                    });
                }
                "Show" => {
                    let fn_name = format!("{prefix}Show");
                    if existing.contains(fn_name.as_str()) {
                        continue;
                    }
                    let mut parts = vec![StringPart::Literal(format!("{}(", rec.name))];
                    for (idx, f) in rec.fields.iter().enumerate() {
                        if idx > 0 {
                            parts.push(StringPart::Literal(", ".to_string()));
                        }
                        parts.push(StringPart::Literal(format!("{}=", f.name)));
                        let val_f = Expr {
                            kind: ExprKind::FieldAccess {
                                target: Box::new(Expr {
                                    kind: ExprKind::Ident("value".to_string()),
                                    span: sp,
                                }),
                                field: f.name.clone(),
                            },
                            span: sp,
                        };
                        let rendered = match &f.ty.kind {
                            TypeExprKind::Named(other) if show_recs.contains(other.as_str()) => {
                                Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Ident(format!(
                                                "{}Show",
                                                derive_fn_prefix(other)
                                            )),
                                            span: sp,
                                        }),
                                        args: vec![CallArg::positional(val_f)],
                                        phrase_slots: None,
                                    },
                                    span: sp,
                                }
                            }
                            TypeExprKind::List(_) | TypeExprKind::Map(_, _) => Expr {
                                kind: ExprKind::InterpolatedString(vec![
                                    StringPart::Literal("<collection len=".to_string()),
                                    StringPart::Expr(Expr {
                                        kind: ExprKind::LengthOf(Box::new(val_f)),
                                        span: sp,
                                    }),
                                    StringPart::Literal(">".to_string()),
                                ]),
                                span: sp,
                            },
                            _ => val_f,
                        };
                        parts.push(StringPart::Expr(rendered));
                    }
                    parts.push(StringPart::Literal(")".to_string()));
                    out.push(FunctionDecl {
                        retryable: false,
                        is_pure: true,
                        public: rec.public,
                        is_async: false,
                        is_generator: false,
                        name: fn_name,
                        type_params: rec.type_params.clone(),
                        phrase_slots: Vec::new(),
                        params: vec![ParamDecl {
                            name: "value".to_string(),
                            ty: rec_ty.clone(),
                            decorators: Vec::new(),
                            span: sp,
                        }],
                        return_type: Some(TypeExpr {
                            kind: TypeExprKind::Named("Text".to_string()),
                            span: sp,
                        }),
                        uses: Vec::new(),
                        requires: Vec::new(),
                        ensures: Vec::new(),
                        decreases: None,
                        budget: None,
                        body: FunctionBody::Portable(Block {
                            stmts: vec![Stmt {
                                kind: StmtKind::Return(Some(Expr {
                                    kind: ExprKind::InterpolatedString(parts),
                                    span: sp,
                                })),
                                span: sp,
                            }],
                            span: sp,
                        }),
                        span: sp,
                    });
                }
                "Json" => {
                    let fn_name = format!("{prefix}ToJson");
                    if existing.contains(fn_name.as_str()) {
                        continue;
                    }
                    let mut parts = vec![StringPart::Literal("{".to_string())];
                    for (idx, f) in rec.fields.iter().enumerate() {
                        if idx > 0 {
                            parts.push(StringPart::Literal(",".to_string()));
                        }
                        let escaped_key = f.name.replace('\\', "\\\\").replace('"', "\\\"");
                        parts.push(StringPart::Literal(format!("\"{escaped_key}\":")));
                        let val_f = Expr {
                            kind: ExprKind::FieldAccess {
                                target: Box::new(Expr {
                                    kind: ExprKind::Ident("value".to_string()),
                                    span: sp,
                                }),
                                field: f.name.clone(),
                            },
                            span: sp,
                        };
                        match &f.ty.kind {
                            TypeExprKind::Named(tn)
                                if matches!(
                                    tn.as_str(),
                                    "Whole"
                                        | "Int"
                                        | "Integer"
                                        | "Number"
                                        | "Decimal"
                                        | "Float"
                                        | "Boolean"
                                        | "Flag"
                                ) =>
                            {
                                parts.push(StringPart::Expr(val_f));
                            }
                            TypeExprKind::Named(other) if json_recs.contains(other.as_str()) => {
                                parts.push(StringPart::Expr(Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Ident(format!(
                                                "{}ToJson",
                                                derive_fn_prefix(other)
                                            )),
                                            span: sp,
                                        }),
                                        args: vec![CallArg::positional(val_f)],
                                        phrase_slots: None,
                                    },
                                    span: sp,
                                }));
                            }
                            TypeExprKind::Named(tn)
                                if matches!(tn.as_str(), "Text" | "String") =>
                            {
                                parts.push(StringPart::Expr(Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Ident("jsonEscape".to_string()),
                                            span: sp,
                                        }),
                                        args: vec![CallArg::positional(val_f)],
                                        phrase_slots: None,
                                    },
                                    span: sp,
                                }));
                            }
                            TypeExprKind::List(_) | TypeExprKind::Map(_, _) => {
                                parts.push(StringPart::Literal("{\"count\":".to_string()));
                                parts.push(StringPart::Expr(Expr {
                                    kind: ExprKind::LengthOf(Box::new(val_f)),
                                    span: sp,
                                }));
                                parts.push(StringPart::Literal("}".to_string()));
                            }
                            _ => {
                                parts.push(StringPart::Expr(Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Ident("jsonEscape".to_string()),
                                            span: sp,
                                        }),
                                        args: vec![CallArg::positional(Expr {
                                            kind: ExprKind::InterpolatedString(vec![
                                                StringPart::Expr(val_f),
                                            ]),
                                            span: sp,
                                        })],
                                        phrase_slots: None,
                                    },
                                    span: sp,
                                }));
                            }
                        }
                    }
                    parts.push(StringPart::Literal("}".to_string()));
                    out.push(FunctionDecl {
                        retryable: false,
                        is_pure: true,
                        public: rec.public,
                        is_async: false,
                        is_generator: false,
                        name: fn_name,
                        type_params: rec.type_params.clone(),
                        phrase_slots: Vec::new(),
                        params: vec![ParamDecl {
                            name: "value".to_string(),
                            ty: rec_ty.clone(),
                            decorators: Vec::new(),
                            span: sp,
                        }],
                        return_type: Some(TypeExpr {
                            kind: TypeExprKind::Named("Text".to_string()),
                            span: sp,
                        }),
                        uses: Vec::new(),
                        requires: Vec::new(),
                        ensures: Vec::new(),
                        decreases: None,
                        budget: None,
                        body: FunctionBody::Portable(Block {
                            stmts: vec![Stmt {
                                kind: StmtKind::Return(Some(Expr {
                                    kind: ExprKind::InterpolatedString(parts),
                                    span: sp,
                                })),
                                span: sp,
                            }],
                            span: sp,
                        }),
                        span: sp,
                    });
                }
                "SqlRow" => {
                    let cols_fn = format!("{prefix}SqlColumns");
                    if !existing.contains(cols_fn.as_str()) {
                        let elems: Vec<Expr> = rec
                            .fields
                            .iter()
                            .map(|f| Expr {
                                kind: ExprKind::StringLit(f.name.clone()),
                                span: sp,
                            })
                            .collect();
                        out.push(FunctionDecl {
                            retryable: false,
                            is_pure: true,
                            public: rec.public,
                            is_async: false,
                            is_generator: false,
                            name: cols_fn,
                            type_params: Vec::new(),
                            phrase_slots: Vec::new(),
                            params: Vec::new(),
                            return_type: Some(TypeExpr {
                                kind: TypeExprKind::List(Box::new(TypeExpr {
                                    kind: TypeExprKind::Named("Text".to_string()),
                                    span: sp,
                                })),
                                span: sp,
                            }),
                            uses: Vec::new(),
                            requires: Vec::new(),
                            ensures: Vec::new(),
                            decreases: None,
                            budget: None,
                            body: FunctionBody::Portable(Block {
                                stmts: vec![Stmt {
                                    kind: StmtKind::Return(Some(Expr {
                                        kind: ExprKind::ListLit(elems),
                                        span: sp,
                                    })),
                                    span: sp,
                                }],
                                span: sp,
                            }),
                            span: sp,
                        });
                    }
                    let ddl_fn = format!("{prefix}SqlCreateTable");
                    if !existing.contains(ddl_fn.as_str()) {
                        let mut cols_sql = String::new();
                        for (idx, f) in rec.fields.iter().enumerate() {
                            if idx > 0 {
                                cols_sql.push_str(", ");
                            }
                            let sql_ty = match &f.ty.kind {
                                TypeExprKind::Named(tn)
                                    if matches!(
                                        tn.as_str(),
                                        "Whole" | "Int" | "Integer" | "Number"
                                    ) =>
                                {
                                    "INTEGER"
                                }
                                TypeExprKind::Named(tn)
                                    if matches!(tn.as_str(), "Decimal" | "Float") =>
                                {
                                    "REAL"
                                }
                                TypeExprKind::Named(tn)
                                    if matches!(tn.as_str(), "Boolean" | "Flag") =>
                                {
                                    "BOOLEAN"
                                }
                                _ => "TEXT",
                            };
                            cols_sql.push_str(&format!("{} {}", f.name, sql_ty));
                        }
                        let parts = vec![
                            StringPart::Literal("CREATE TABLE IF NOT EXISTS ".to_string()),
                            StringPart::Expr(Expr {
                                kind: ExprKind::Ident("table".to_string()),
                                span: sp,
                            }),
                            StringPart::Literal(format!(" ({cols_sql})")),
                        ];
                        out.push(FunctionDecl {
                            retryable: false,
                            is_pure: true,
                            public: rec.public,
                            is_async: false,
                            is_generator: false,
                            name: ddl_fn,
                            type_params: Vec::new(),
                            phrase_slots: Vec::new(),
                            params: vec![ParamDecl {
                                name: "table".to_string(),
                                ty: TypeExpr {
                                    kind: TypeExprKind::Named("Text".to_string()),
                                    span: sp,
                                },
                                decorators: Vec::new(),
                                span: sp,
                            }],
                            return_type: Some(TypeExpr {
                                kind: TypeExprKind::Named("Text".to_string()),
                                span: sp,
                            }),
                            uses: Vec::new(),
                            requires: Vec::new(),
                            ensures: Vec::new(),
                            decreases: None,
                            budget: None,
                            body: FunctionBody::Portable(Block {
                                stmts: vec![Stmt {
                                    kind: StmtKind::Return(Some(Expr {
                                        kind: ExprKind::InterpolatedString(parts),
                                        span: sp,
                                    })),
                                    span: sp,
                                }],
                                span: sp,
                            }),
                            span: sp,
                        });
                    }
                    let ins_fn = format!("{prefix}ToSqlInsert");
                    if !existing.contains(ins_fn.as_str()) {
                        let col_names: String = rec
                            .fields
                            .iter()
                            .map(|f| f.name.as_str())
                            .collect::<Vec<_>>()
                            .join(", ");
                        let mut parts = vec![
                            StringPart::Literal("INSERT INTO ".to_string()),
                            StringPart::Expr(Expr {
                                kind: ExprKind::Ident("table".to_string()),
                                span: sp,
                            }),
                            StringPart::Literal(format!(" ({col_names}) VALUES (")),
                        ];
                        for (idx, f) in rec.fields.iter().enumerate() {
                            if idx > 0 {
                                parts.push(StringPart::Literal(", ".to_string()));
                            }
                            let val_f = Expr {
                                kind: ExprKind::FieldAccess {
                                    target: Box::new(Expr {
                                        kind: ExprKind::Ident("value".to_string()),
                                        span: sp,
                                    }),
                                    field: f.name.clone(),
                                },
                                span: sp,
                            };
                            match &f.ty.kind {
                                TypeExprKind::Named(tn)
                                    if matches!(
                                        tn.as_str(),
                                        "Whole"
                                            | "Int"
                                            | "Integer"
                                            | "Number"
                                            | "Decimal"
                                            | "Float"
                                            | "Boolean"
                                            | "Flag"
                                    ) =>
                                {
                                    parts.push(StringPart::Expr(val_f));
                                }
                                TypeExprKind::Named(tn)
                                    if matches!(tn.as_str(), "Text" | "String") =>
                                {
                                    parts.push(StringPart::Expr(Expr {
                                        kind: ExprKind::Call {
                                            callee: Box::new(Expr {
                                                kind: ExprKind::Ident("sqlEscape".to_string()),
                                                span: sp,
                                            }),
                                            args: vec![CallArg::positional(val_f)],
                                            phrase_slots: None,
                                        },
                                        span: sp,
                                    }));
                                }
                                TypeExprKind::List(_) | TypeExprKind::Map(_, _) => {
                                    parts.push(StringPart::Literal("'{\"count\":".to_string()));
                                    parts.push(StringPart::Expr(Expr {
                                        kind: ExprKind::LengthOf(Box::new(val_f)),
                                        span: sp,
                                    }));
                                    parts.push(StringPart::Literal("}'".to_string()));
                                }
                                _ => {
                                    parts.push(StringPart::Expr(Expr {
                                        kind: ExprKind::Call {
                                            callee: Box::new(Expr {
                                                kind: ExprKind::Ident("sqlEscape".to_string()),
                                                span: sp,
                                            }),
                                            args: vec![CallArg::positional(Expr {
                                                kind: ExprKind::InterpolatedString(vec![
                                                    StringPart::Expr(val_f),
                                                ]),
                                                span: sp,
                                            })],
                                            phrase_slots: None,
                                        },
                                        span: sp,
                                    }));
                                }
                            }
                        }
                        parts.push(StringPart::Literal(")".to_string()));
                        out.push(FunctionDecl {
                            retryable: false,
                            is_pure: true,
                            public: rec.public,
                            is_async: false,
                            is_generator: false,
                            name: ins_fn,
                            type_params: rec.type_params.clone(),
                            phrase_slots: Vec::new(),
                            params: vec![
                                ParamDecl {
                                    name: "table".to_string(),
                                    ty: TypeExpr {
                                        kind: TypeExprKind::Named("Text".to_string()),
                                        span: sp,
                                    },
                                    decorators: Vec::new(),
                                    span: sp,
                                },
                                ParamDecl {
                                    name: "value".to_string(),
                                    ty: rec_ty.clone(),
                                    decorators: Vec::new(),
                                    span: sp,
                                },
                            ],
                            return_type: Some(TypeExpr {
                                kind: TypeExprKind::Named("Text".to_string()),
                                span: sp,
                            }),
                            uses: Vec::new(),
                            requires: Vec::new(),
                            ensures: Vec::new(),
                            decreases: None,
                            budget: None,
                            body: FunctionBody::Portable(Block {
                                stmts: vec![Stmt {
                                    kind: StmtKind::Return(Some(Expr {
                                        kind: ExprKind::InterpolatedString(parts),
                                        span: sp,
                                    })),
                                    span: sp,
                                }],
                                span: sp,
                            }),
                            span: sp,
                        });
                    }
                }
                "Cli" => {
                    let flags_fn = format!("{prefix}CliFlags");
                    if !existing.contains(flags_fn.as_str()) {
                        let elems: Vec<Expr> = rec
                            .fields
                            .iter()
                            .map(|f| Expr {
                                kind: ExprKind::StringLit(format!("--{}", f.name)),
                                span: sp,
                            })
                            .collect();
                        out.push(FunctionDecl {
                            retryable: false,
                            is_pure: true,
                            public: rec.public,
                            is_async: false,
                            is_generator: false,
                            name: flags_fn,
                            type_params: Vec::new(),
                            phrase_slots: Vec::new(),
                            params: Vec::new(),
                            return_type: Some(TypeExpr {
                                kind: TypeExprKind::List(Box::new(TypeExpr {
                                    kind: TypeExprKind::Named("Text".to_string()),
                                    span: sp,
                                })),
                                span: sp,
                            }),
                            uses: Vec::new(),
                            requires: Vec::new(),
                            ensures: Vec::new(),
                            decreases: None,
                            budget: None,
                            body: FunctionBody::Portable(Block {
                                stmts: vec![Stmt {
                                    kind: StmtKind::Return(Some(Expr {
                                        kind: ExprKind::ListLit(elems),
                                        span: sp,
                                    })),
                                    span: sp,
                                }],
                                span: sp,
                            }),
                            span: sp,
                        });
                    }
                    let usage_fn = format!("{prefix}CliUsage");
                    if !existing.contains(usage_fn.as_str()) {
                        let mut lines = vec![format!("{} options:", rec.name)];
                        for f in &rec.fields {
                            let ty_label = match &f.ty.kind {
                                TypeExprKind::Named(tn) => tn.clone(),
                                TypeExprKind::Generic { name, .. } => name.clone(),
                                _ => "Value".to_string(),
                            };
                            lines.push(format!("  --{} <{}>", f.name, ty_label));
                        }
                        out.push(FunctionDecl {
                            retryable: false,
                            is_pure: true,
                            public: rec.public,
                            is_async: false,
                            is_generator: false,
                            name: usage_fn,
                            type_params: Vec::new(),
                            phrase_slots: Vec::new(),
                            params: Vec::new(),
                            return_type: Some(TypeExpr {
                                kind: TypeExprKind::Named("Text".to_string()),
                                span: sp,
                            }),
                            uses: Vec::new(),
                            requires: Vec::new(),
                            ensures: Vec::new(),
                            decreases: None,
                            budget: None,
                            body: FunctionBody::Portable(Block {
                                stmts: vec![Stmt {
                                    kind: StmtKind::Return(Some(Expr {
                                        kind: ExprKind::StringLit(lines.join("\n")),
                                        span: sp,
                                    })),
                                    span: sp,
                                }],
                                span: sp,
                            }),
                            span: sp,
                        });
                    }
                }
                _ => {}
            }
        }
    }
    out
}

fn synthesize_capability_derives(
    capabilities: &[CapabilityDecl],
    existing_fns: &[FunctionDecl],
) -> Vec<FunctionDecl> {
    use std::collections::BTreeSet;
    let existing: BTreeSet<&str> = existing_fns.iter().map(|f| f.name.as_str()).collect();
    let mut out = Vec::new();
    for cap in capabilities {
        if !cap.derives.iter().any(|d| d == "HttpApi") {
            continue;
        }
        let sp = cap.span;
        let prefix = derive_fn_prefix(&cap.name);
        let routes_fn = format!("{prefix}HttpRoutes");
        if !existing.contains(routes_fn.as_str()) {
            let elems: Vec<Expr> = cap
                .methods
                .iter()
                .map(|m| Expr {
                    kind: ExprKind::StringLit(format!("POST /{prefix}/{}", m.name)),
                    span: sp,
                })
                .collect();
            out.push(FunctionDecl {
                retryable: false,
                is_pure: true,
                public: cap.public,
                is_async: false,
                is_generator: false,
                name: routes_fn,
                type_params: Vec::new(),
                phrase_slots: Vec::new(),
                params: Vec::new(),
                return_type: Some(TypeExpr {
                    kind: TypeExprKind::List(Box::new(TypeExpr {
                        kind: TypeExprKind::Named("Text".to_string()),
                        span: sp,
                    })),
                    span: sp,
                }),
                uses: Vec::new(),
                requires: Vec::new(),
                ensures: Vec::new(),
                decreases: None,
                budget: None,
                body: FunctionBody::Portable(Block {
                    stmts: vec![Stmt {
                        kind: StmtKind::Return(Some(Expr {
                            kind: ExprKind::ListLit(elems),
                            span: sp,
                        })),
                        span: sp,
                    }],
                    span: sp,
                }),
                span: sp,
            });
        }
        let spec_fn = format!("{prefix}HttpSpecJson");
        if !existing.contains(spec_fn.as_str()) {
            let mut routes_json = Vec::new();
            for m in &cap.methods {
                let params_json: Vec<String> = m
                    .params
                    .iter()
                    .map(|p| crate::std_pkgs::json::escape_json_str(&p.name))
                    .collect();
                let ret_name = match &m.return_type.kind {
                    TypeExprKind::Named(tn) => tn.clone(),
                    TypeExprKind::Generic { name, .. } => name.clone(),
                    _ => "Value".to_string(),
                };
                routes_json.push(format!(
                    "{{\"method\":\"POST\",\"path\":{},\"name\":{},\"params\":[{}],\"returns\":{}}}",
                    crate::std_pkgs::json::escape_json_str(&format!("/{prefix}/{}", m.name)),
                    crate::std_pkgs::json::escape_json_str(&m.name),
                    params_json.join(","),
                    crate::std_pkgs::json::escape_json_str(&ret_name),
                ));
            }
            let manifest = format!(
                "{{\"service\":{},\"basePath\":{},\"routes\":[{}]}}",
                crate::std_pkgs::json::escape_json_str(&cap.name),
                crate::std_pkgs::json::escape_json_str(&format!("/{prefix}")),
                routes_json.join(","),
            );
            out.push(FunctionDecl {
                retryable: false,
                is_pure: true,
                public: cap.public,
                is_async: false,
                is_generator: false,
                name: spec_fn,
                type_params: Vec::new(),
                phrase_slots: Vec::new(),
                params: Vec::new(),
                return_type: Some(TypeExpr {
                    kind: TypeExprKind::Named("Text".to_string()),
                    span: sp,
                }),
                uses: Vec::new(),
                requires: Vec::new(),
                ensures: Vec::new(),
                decreases: None,
                budget: None,
                body: FunctionBody::Portable(Block {
                    stmts: vec![Stmt {
                        kind: StmtKind::Return(Some(Expr {
                            kind: ExprKind::StringLit(manifest),
                            span: sp,
                        })),
                        span: sp,
                    }],
                    span: sp,
                }),
                span: sp,
            });
        }
    }
    out
}
