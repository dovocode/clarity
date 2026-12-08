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

struct Parser {
    file: FileId,
    tokens: Vec<Token>,
    pos: usize,
    allow_struct_lit: bool,
    diagnostics: Vec<Diagnostic>,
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
            _ => {
                let found = self.peek().clone();
                self.diagnostics.push(Diagnostic::error(
                    "E111",
                    format!("Expected {}, found {:?}", what, found.kind),
                    found.span,
                ));
                None
            }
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

    fn is_leading_decorator_start(&self) -> bool {
        (self.check_ident("mark") && self.check_ident_at(1, "as"))
            || (self.check_ident("handle") && matches!(self.peek_n(1).kind, TokenKind::Ident(_)))
            || (self.check_ident("apply") && matches!(self.peek_n(1).kind, TokenKind::Ident(_)))
    }

    fn synchronize_top_level(&mut self) {
        while !matches!(
            self.peek().kind,
            TokenKind::Eof
                | TokenKind::Define
                | TokenKind::Public
                | TokenKind::Import
                | TokenKind::Use
        ) && !self.is_leading_decorator_start()
        {
            self.advance();
        }
    }

    fn parse_module(&mut self, default_name: &str) -> Module {
        let mut name = default_name.to_string();
        let mut name_span = Span::new(self.file, 0, 0);

        if self.eat_ident("module")
            && let Some((mod_name, span)) = self.expect_ident("module name")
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
            match &self.peek().kind {
                TokenKind::Import => {
                    if let Some(imp) = self.parse_import_decl() {
                        imports.push(imp);
                    } else {
                        self.synchronize_top_level();
                    }
                }
                TokenKind::Use => {
                    if let Some(ext) = self.parse_external_package_decl() {
                        externals.push(ext);
                    } else {
                        self.synchronize_top_level();
                    }
                }
                _ if self.is_leading_decorator_start()
                    || matches!(self.peek().kind, TokenKind::Public | TokenKind::Define)
                    || self.check_ident("async") =>
                {
                    let leading_decs = match self.parse_leading_decorators() {
                        Some(d) => d,
                        None => {
                            self.synchronize_top_level();
                            continue;
                        }
                    };
                    let public = self.eat(&TokenKind::Public);
                    let is_async = self.eat_ident("async");
                    if self.expect(&TokenKind::Define, "'define'").is_none() {
                        self.synchronize_top_level();
                        continue;
                    }
                    if self.eat_ident("class") {
                        if let Some(cls) = self.parse_class_decl(public, leading_decs) {
                            classes.push(cls);
                        } else {
                            self.synchronize_top_level();
                        }
                    } else {
                        if let Some(first_dec) = leading_decs.first() {
                            self.diagnostics.push(Diagnostic::error(
                                "E114",
                                "Decorators ('mark as', 'handle', 'apply') can only be attached to 'define class', class fields, methods, or method parameters",
                                first_dec.span,
                            ));
                        }
                        if self.eat_ident("alias") {
                            if let Some(alias) = self.parse_alias_decl(public) {
                                aliases.push(alias);
                            } else {
                                self.synchronize_top_level();
                            }
                        } else if self.eat_ident("type") {
                            if let Some(rec) = self.parse_record_decl(public) {
                                records.push(rec);
                            } else {
                                self.synchronize_top_level();
                            }
                        } else if self.eat_ident("choice") {
                            if let Some(choice) = self.parse_choice_decl(public) {
                                choices.push(choice);
                            } else {
                                self.synchronize_top_level();
                            }
                        } else if self.eat_ident("function") {
                            if let Some(func) = self.parse_function_decl(public, is_async, false) {
                                functions.push(func);
                            } else {
                                self.synchronize_top_level();
                            }
                        } else if self.eat_ident("generator") {
                            if !is_async {
                                self.diagnostics.push(
                                    Diagnostic::error(
                                        "E113",
                                        "Generators must be declared with 'async' (e.g. 'async define generator name(...) emitting Text')",
                                        self.prev_span(),
                                    ),
                                );
                            }
                            if let Some(func) = self.parse_function_decl(public, true, true) {
                                functions.push(func);
                            } else {
                                self.synchronize_top_level();
                            }
                        } else {
                            let tok = self.advance();
                            self.diagnostics.push(Diagnostic::error(
                                "E113",
                                format!(
                                    "Expected 'type', 'choice', 'class', 'alias', 'function', or 'generator' after 'define', found {:?}",
                                    tok.kind
                                ),
                                tok.span,
                            ));
                            self.synchronize_top_level();
                        }
                    }
                }
                _ => {
                    let tok = self.advance();
                    self.diagnostics.push(Diagnostic::error(
                        "E114",
                        format!(
                            "Unexpected token {:?} at top level (expected 'import', 'use', 'mark as', 'handle', 'apply', 'public', 'async', or 'define')",
                            tok.kind
                        ),
                        tok.span,
                    ));
                    self.synchronize_top_level();
                }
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

    fn parse_import_decl(&mut self) -> Option<ImportDecl> {
        let start = self.advance().span; // 'import'
        self.expect_ident_word("from")?;
        let (path, _) = self.expect_string("module import path")?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut items = Vec::new();
        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            let (name, item_start) = self.expect_ident("imported symbol name")?;
            let alias = if self.eat_ident("as") {
                Some(self.expect_ident("import alias")?.0)
            } else {
                None
            };
            let item_end = self.prev_span();
            items.push(ImportedItem {
                name,
                alias,
                span: item_start.merge(item_end),
            });
            self.eat(&TokenKind::Comma);
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
        Some(ImportDecl {
            path,
            items,
            span: start.merge(end),
        })
    }

    fn parse_external_package_decl(&mut self) -> Option<ExternalPackageDecl> {
        let start = self.advance().span; // 'use'
        let (target_name, target_span) =
            self.expect_ident("target name ('typescript', 'go', or 'rust')")?;
        let Some(target) = Target::parse_name(&target_name) else {
            self.diagnostics.push(Diagnostic::error(
                "E115",
                format!(
                    "Unknown target '{}' (expected 'typescript', 'go', or 'rust')",
                    target_name
                ),
                target_span,
            ));
            return None;
        };

        // Optional 'package' or 'crate' keyword (allows concise `use typescript "hono" { Hono }`).
        let _ = self.eat_ident("package") || self.eat_ident("crate");

        let (package, _) = self.expect_string("package or crate name")?;

        let mut go_module = None;
        let mut version = None;
        let mut ts_types_package = None;
        let mut side_effect = false;
        let mut features = Vec::new();
        let mut ns_alias: Option<(String, bool)> = None;

        loop {
            if self.eat_ident("from") {
                self.expect_ident_word("module")?;
                go_module = Some(self.expect_string("Go module path")?.0);
            } else if self.eat_ident("version") {
                version = Some(self.expect_string("version string")?.0);
            } else if self.eat_ident("types") {
                let types_pkg = self.expect_string("TypeScript @types package name")?.0;
                self.expect_ident_word("version")?;
                let types_ver = self.expect_string("TypeScript @types version")?.0;
                ts_types_package = Some((types_pkg, types_ver));
            } else if self.eat_ident("side_effect") {
                side_effect = true;
            } else if self.check(&TokenKind::For)
                && self.check_ident_at(1, "side")
                && self.check_ident_at(2, "effects")
            {
                self.advance();
                self.advance();
                self.advance();
                side_effect = true;
            } else if self.check_ident("default") && self.check_ident_at(1, "as") {
                self.advance();
                self.advance();
                let (alias, _) = self.expect_ident("default import alias")?;
                ns_alias = Some((alias, true));
            } else if self.eat_ident("as") {
                let (alias, _) = self.expect_ident("package alias")?;
                ns_alias = Some((alias, false));
            } else if self.eat_ident("features") {
                self.expect(&TokenKind::LBracket, "'['")?;
                while !self.check(&TokenKind::RBracket) && !self.check(&TokenKind::Eof) {
                    features.push(self.expect_string("feature name")?.0);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(&TokenKind::RBracket, "']'")?;
            } else {
                break;
            }
        }

        if let Some((alias, is_default)) = ns_alias {
            let end = self.prev_span();
            return Some(ExternalPackageDecl {
                target,
                package,
                go_module,
                version,
                ts_types_package,
                side_effect,
                import_kind: ExternalImportKind::Namespace { alias, is_default },
                features,
                ts_namespace: None,
                rust_traits: Vec::new(),
                items: Vec::new(),
                span: start.merge(end),
            });
        }

        if !self.check(&TokenKind::LBrace) {
            let end = self.prev_span();
            // Bare `use typescript "reflect-metadata"` (no inline version) is a side-effect import.
            let is_side_effect = side_effect || (target == Target::TypeScript && version.is_none());
            return Some(ExternalPackageDecl {
                target,
                package,
                go_module,
                version,
                ts_types_package,
                side_effect: is_side_effect,
                import_kind: ExternalImportKind::DependencyOnly,
                features,
                ts_namespace: None,
                rust_traits: Vec::new(),
                items: Vec::new(),
                span: start.merge(end),
            });
        }

        // Distinguish explicit typed block (`{ function ... }`) vs inferred named imports (`{ Hono, type Response }`).
        let is_explicit_block = match &self.peek_n(1).kind {
            TokenKind::RBrace => true,
            TokenKind::Ident(w)
                if matches!(
                    w.as_str(),
                    "function"
                        | "constructor"
                        | "method"
                        | "property"
                        | "decorator"
                        | "namespace"
                        | "trait"
                        | "default"
                        | "named"
                        | "async"
                        | "global"
                ) =>
            {
                true
            }
            TokenKind::Ident(w) if w == "type" && self.check_ident_at(3, "as") => true,
            _ => false,
        };

        if !is_explicit_block {
            self.expect(&TokenKind::LBrace, "'{'")?;
            let mut inferred_items = Vec::new();
            while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
                let item_start = self.peek().span;
                let type_only = self.eat_ident("type");
                let (name, _) = self.expect_ident("imported symbol name")?;
                let alias = if self.eat_ident("as") {
                    Some(self.expect_ident("import alias")?.0)
                } else {
                    None
                };
                let item_end = self.prev_span();
                inferred_items.push(InferredImportItem {
                    name,
                    alias,
                    type_only,
                    span: item_start.merge(item_end),
                });
                self.eat(&TokenKind::Comma);
            }
            let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
            return Some(ExternalPackageDecl {
                target,
                package,
                go_module,
                version,
                ts_types_package,
                side_effect,
                import_kind: ExternalImportKind::InferredNamed(inferred_items),
                features,
                ts_namespace: None,
                rust_traits: Vec::new(),
                items: Vec::new(),
                span: start.merge(end),
            });
        }

        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut ts_namespace = None;
        let mut rust_traits = Vec::new();
        let mut items = Vec::new();

        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            self.eat(&TokenKind::Semicolon);
            if self.check(&TokenKind::RBrace) {
                break;
            }
            if self.eat_ident("namespace") {
                ts_namespace = Some(self.expect_string("TypeScript namespace alias")?.0);
            } else if self.eat_ident("trait") {
                rust_traits.push(self.expect_string("Rust trait path")?.0);
            } else if self.eat_ident("decorator") {
                let item_start = self.prev_span();
                let (name, _) = self.expect_ident("decorator name")?;
                self.expect(&TokenKind::LParen, "'('")?;
                let mut params = Vec::new();
                while !self.check(&TokenKind::RParen) && !self.check(&TokenKind::Eof) {
                    let p_start = self.peek().span;
                    let borrowed = self.eat_ident("borrowed");
                    let (p_name, _) = self.expect_ident("decorator parameter name")?;
                    self.expect(&TokenKind::Colon, "':'")?;
                    let p_ty = self.parse_type_expr()?;
                    let target_cast = if self.eat_ident("as") {
                        Some(self.expect_string("target parameter cast type")?.0)
                    } else {
                        None
                    };
                    let p_end = self.prev_span();
                    params.push(ExternalParam {
                        name: p_name,
                        ty: p_ty,
                        borrowed,
                        target_cast,
                        span: p_start.merge(p_end),
                    });
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(&TokenKind::RParen, "')'")?;
                let target_symbol = if self.eat_ident("as") {
                    self.expect_string("target decorator symbol")?.0
                } else {
                    name.clone()
                };
                let item_end = self.prev_span();
                items.push(ExternalItem::Decorator {
                    name,
                    params,
                    target_symbol,
                    span: item_start.merge(item_end),
                });
            } else if self.eat_ident("global") || self.check_ident("type") {
                let global = self.prev_span().end > 0
                    && matches!(self.tokens.get(self.pos.saturating_sub(1)).map(|t| &t.kind), Some(TokenKind::Ident(w)) if w == "global");
                let item_start = if global {
                    let s = self.prev_span();
                    self.expect_ident_word("type")?;
                    s
                } else {
                    self.advance().span
                };
                let (name, _) = self.expect_ident("external type name")?;
                let target_type = if self.eat_ident("as") {
                    self.expect_string("target type name")?.0
                } else {
                    name.clone()
                };
                let item_end = self.prev_span();
                items.push(ExternalItem::Type {
                    name,
                    target_type,
                    global,
                    span: item_start.merge(item_end),
                });
            } else {
                let item_start = self.peek().span;
                let is_async = self.eat_ident("async");
                let explicit_style = if self.eat_ident("default") {
                    Some(TsImportStyle::Default)
                } else if self.eat_ident("named") {
                    Some(TsImportStyle::Named)
                } else {
                    None
                };

                let kind = if self.eat_ident("function") {
                    ExternalCallableKind::Function
                } else if self.eat_ident("constructor") {
                    ExternalCallableKind::Constructor
                } else if self.eat_ident("method") {
                    ExternalCallableKind::Method
                } else if self.eat_ident("property") {
                    ExternalCallableKind::Property
                } else {
                    let found = self.advance();
                    self.diagnostics.push(Diagnostic::error(
                        "E117",
                        format!(
                            "Expected 'type', 'decorator', 'function', 'constructor', 'method', 'property', 'namespace', or 'trait' inside external package block, found {:?}",
                            found.kind
                        ),
                        found.span,
                    ));
                    return None;
                };

                let (name, _) = self.expect_ident("external binding name")?;
                self.expect(&TokenKind::LParen, "'('")?;
                let mut params = Vec::new();
                while !self.check(&TokenKind::RParen) && !self.check(&TokenKind::Eof) {
                    let p_start = self.peek().span;
                    let borrowed = self.eat_ident("borrowed");
                    let (p_name, _) = self.expect_ident("parameter name")?;
                    self.expect(&TokenKind::Colon, "':'")?;
                    let p_ty = self.parse_type_expr()?;
                    let target_cast = if self.eat_ident("as") {
                        Some(self.expect_string("target parameter cast type")?.0)
                    } else {
                        None
                    };
                    let p_end = self.prev_span();
                    params.push(ExternalParam {
                        name: p_name,
                        ty: p_ty,
                        borrowed,
                        target_cast,
                        span: p_start.merge(p_end),
                    });
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(&TokenKind::RParen, "')'")?;

                let (return_type, fallible_text) = self.parse_external_return_spec()?;

                let target_symbol = if self.eat_ident("as") {
                    self.expect_string("target symbol name")?.0
                } else {
                    name.clone()
                };

                let ts_import_style = explicit_style.unwrap_or_else(|| {
                    if ts_namespace.is_some() {
                        TsImportStyle::Namespace
                    } else {
                        TsImportStyle::Named
                    }
                });

                let item_end = self.prev_span();
                items.push(ExternalItem::Callable {
                    kind,
                    is_async,
                    name,
                    params,
                    return_type,
                    fallible_text,
                    target_symbol,
                    ts_import_style,
                    span: item_start.merge(item_end),
                });
            }
            self.eat(&TokenKind::Comma);
        }

        let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
        Some(ExternalPackageDecl {
            target,
            package,
            go_module,
            version,
            ts_types_package,
            side_effect,
            import_kind: ExternalImportKind::Explicit,
            features,
            ts_namespace,
            rust_traits,
            items,
            span: start.merge(end),
        })
    }

    fn parse_external_return_spec(&mut self) -> Option<(TypeExpr, bool)> {
        if !self.eat_ident("returning") {
            return Some((
                TypeExpr {
                    kind: TypeExprKind::Named("Nothing".to_string()),
                    span: self.prev_span(),
                },
                false,
            ));
        }
        let ok_ty = self.parse_type_expr()?;
        if self.check(&TokenKind::Or) && self.check_ident_at(1, "fails") {
            self.advance(); // 'or'
            self.advance(); // 'fails'
            if self.eat_ident("with") {
                let err_ty = self.parse_type_expr()?;
                // External fallible adapters convert host errors to Text.
                if !matches!(&err_ty.kind, TypeExprKind::Named(n) if n == "Text") {
                    self.diagnostics.push(
                        Diagnostic::error(
                            "E118",
                            "External fallible bindings must fail with 'Text'",
                            err_ty.span,
                        )
                        .with_hint("Use 'or fails with Text' on external bindings, then map errors with '.map_error(...)'"),
                    );
                    return None;
                }
            }
            Some((ok_ty, true))
        } else {
            Some((ok_ty, false))
        }
    }

    fn parse_alias_decl(&mut self, public: bool) -> Option<TypeAliasDecl> {
        let start = self.prev_span();
        let (name, _) = self.expect_ident("type alias name")?;
        self.expect_ident_word("as")?;
        let target = self.parse_type_expr()?;
        let end = target.span;
        Some(TypeAliasDecl {
            public,
            name,
            target,
            span: start.merge(end),
        })
    }

    fn parse_record_decl(&mut self, public: bool) -> Option<RecordDecl> {
        let start = self.prev_span();
        let (name, _) = self.expect_ident("record type name")?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut fields = Vec::new();
        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            let (f_name, f_start) = self.expect_ident("field name")?;
            self.expect(&TokenKind::Colon, "':'")?;
            let ty = self.parse_type_expr()?;
            let f_end = ty.span;
            fields.push(FieldDecl {
                name: f_name,
                ty,
                span: f_start.merge(f_end),
            });
            self.eat(&TokenKind::Comma);
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
        Some(RecordDecl {
            public,
            name,
            fields,
            span: start.merge(end),
        })
    }

    fn parse_choice_decl(&mut self, public: bool) -> Option<ChoiceDecl> {
        let start = self.prev_span();
        let (name, _) = self.expect_ident("choice type name")?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut variants = Vec::new();
        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            let (v_name, v_start) = self.expect_ident("choice variant name")?;
            let mut fields = Vec::new();
            let v_end = if self.eat(&TokenKind::LParen) {
                while !self.check(&TokenKind::RParen) && !self.check(&TokenKind::Eof) {
                    let (f_name, f_start) = self.expect_ident("variant field name")?;
                    self.expect(&TokenKind::Colon, "':'")?;
                    let ty = self.parse_type_expr()?;
                    let f_end = ty.span;
                    fields.push(FieldDecl {
                        name: f_name,
                        ty,
                        span: f_start.merge(f_end),
                    });
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(&TokenKind::RParen, "')'")?.span
            } else {
                v_start
            };
            variants.push(VariantDecl {
                name: v_name,
                fields,
                span: v_start.merge(v_end),
            });
            self.eat(&TokenKind::Comma);
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
        Some(ChoiceDecl {
            public,
            name,
            variants,
            span: start.merge(end),
        })
    }

    fn parse_single_decorator(&mut self, lead_start: Span) -> Option<DecoratorCall> {
        let (d_name, d_start) = self.expect_ident("decorator name")?;
        let (args, d_end) = if self.check(&TokenKind::LParen) && !self.peek().newline_before {
            self.parse_arg_list()?
        } else {
            (Vec::new(), d_start)
        };
        Some(DecoratorCall {
            name: d_name,
            args,
            span: lead_start.merge(d_end),
        })
    }

    fn parse_leading_decorators(&mut self) -> Option<Vec<DecoratorCall>> {
        let mut decorators = Vec::new();
        loop {
            let lead_start = if self.check_ident("mark") && self.check_ident_at(1, "as") {
                let s = self.advance().span;
                self.advance();
                s
            } else if (self.check_ident("handle") || self.check_ident("apply"))
                && matches!(self.peek_n(1).kind, TokenKind::Ident(_))
            {
                self.advance().span
            } else {
                break;
            };
            decorators.push(self.parse_single_decorator(lead_start)?);
        }
        Some(decorators)
    }

    fn parse_inline_decorators(&mut self) -> Option<Vec<DecoratorCall>> {
        let mut decorators = Vec::new();
        loop {
            if self.eat_ident("from") || self.eat_ident("using") {
                let lead_start = self.prev_span();
                decorators.push(self.parse_single_decorator(lead_start)?);
            } else if self.check_ident("decorated") && self.check_ident_at(1, "with") {
                decorators.extend(self.parse_decorator_clause()?);
            } else {
                break;
            }
        }
        Some(decorators)
    }

    fn parse_decorator_clause(&mut self) -> Option<Vec<DecoratorCall>> {
        let mut decorators = Vec::new();
        while self.check_ident("decorated") && self.check_ident_at(1, "with") {
            self.advance();
            self.advance();
            loop {
                let (d_name, d_start) = self.expect_ident("decorator name")?;
                let (args, d_end) = if self.check(&TokenKind::LParen) && !self.peek().newline_before
                {
                    self.parse_arg_list()?
                } else {
                    (Vec::new(), d_start)
                };
                decorators.push(DecoratorCall {
                    name: d_name,
                    args,
                    span: d_start.merge(d_end),
                });
                if self.check(&TokenKind::Comma)
                    && matches!(self.peek_n(1).kind, TokenKind::Ident(_))
                    && !matches!(self.peek_n(2).kind, TokenKind::Colon)
                {
                    self.advance();
                } else {
                    break;
                }
            }
        }
        Some(decorators)
    }

    fn parse_class_decl(
        &mut self,
        public: bool,
        mut decorators: Vec<DecoratorCall>,
    ) -> Option<ClassDecl> {
        let start = self.prev_span();
        let (name, _) = self.expect_ident("class name")?;
        decorators.extend(self.parse_decorator_clause()?);
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut injected_fields = Vec::new();
        let mut methods = Vec::new();

        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            self.eat(&TokenKind::Semicolon);
            if self.check(&TokenKind::RBrace) {
                break;
            }
            let mut member_decs = self.parse_leading_decorators()?;
            if self.eat_ident("inject") || self.eat_ident("uses") {
                let f_start = self.prev_span();
                let (f_name, _) = self.expect_ident("injected dependency name")?;
                self.expect(&TokenKind::Colon, "':'")?;
                let f_ty = self.parse_type_expr()?;
                member_decs.extend(self.parse_inline_decorators()?);
                let f_end = self.prev_span();
                injected_fields.push(ClassInjectedField {
                    name: f_name,
                    ty: f_ty,
                    decorators: member_decs,
                    span: f_start.merge(f_end),
                });
            } else {
                let m_start = self.peek().span;
                let m_public = self.eat(&TokenKind::Public);
                let m_async = self.eat_ident("async");
                self.expect(&TokenKind::Define, "'define'")?;
                let m_generator = self.eat_ident("generator");
                if m_generator && !m_async {
                    self.diagnostics.push(Diagnostic::error(
                        "E113",
                        "Generator methods must be declared with 'async' (e.g. 'async define generator method name(...) emitting Text')",
                        self.prev_span(),
                    ));
                }
                self.expect_ident_word("method")?;
                let (m_name, _) = self.expect_ident("method name")?;
                self.expect(&TokenKind::LParen, "'('")?;
                let mut params = Vec::new();
                while !self.check(&TokenKind::RParen) && !self.check(&TokenKind::Eof) {
                    let (p_name, p_start) = self.expect_ident("parameter name")?;
                    self.expect(&TokenKind::Colon, "':'")?;
                    let ty = self.parse_type_expr()?;
                    let p_decs = self.parse_inline_decorators()?;
                    let p_end = self.prev_span();
                    params.push(ParamDecl {
                        name: p_name,
                        ty,
                        decorators: p_decs,
                        span: p_start.merge(p_end),
                    });
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(&TokenKind::RParen, "')'")?;
                let return_type = if m_generator {
                    self.parse_emit_type_spec()?
                } else {
                    self.parse_return_type_spec()?
                };
                member_decs.extend(self.parse_decorator_clause()?);
                let body = self.parse_block()?;
                let m_end = body.span;
                methods.push(ClassMethodDecl {
                    public: m_public,
                    is_async: m_async || m_generator,
                    is_generator: m_generator,
                    name: m_name,
                    params,
                    return_type,
                    decorators: member_decs,
                    body,
                    span: m_start.merge(m_end),
                });
            }
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
        Some(ClassDecl {
            public,
            name,
            decorators,
            injected_fields,
            methods,
            span: start.merge(end),
        })
    }

    fn parse_function_decl(
        &mut self,
        public: bool,
        is_async: bool,
        is_generator: bool,
    ) -> Option<FunctionDecl> {
        let start = self.prev_span();
        let (name, _) = self.expect_ident("function name")?;
        self.expect(&TokenKind::LParen, "'('")?;
        let mut params = Vec::new();
        while !self.check(&TokenKind::RParen) && !self.check(&TokenKind::Eof) {
            let (p_name, p_start) = self.expect_ident("parameter name")?;
            self.expect(&TokenKind::Colon, "':'")?;
            let ty = self.parse_type_expr()?;
            let p_end = ty.span;
            params.push(ParamDecl {
                name: p_name,
                ty,
                decorators: Vec::new(),
                span: p_start.merge(p_end),
            });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(&TokenKind::RParen, "')'")?;
        let return_type = if is_generator {
            Some(self.parse_emit_type_spec()?)
        } else if self.check_ident("returning") {
            Some(self.parse_return_type_spec()?)
        } else {
            None
        };

        // Check if body contains target-specific blocks (`for typescript { ... }`, `for go { ... }`, `for rust { ... }`).
        let is_target_specific = self.check(&TokenKind::LBrace)
            && matches!(self.peek_n(1).kind, TokenKind::For)
            && matches!(&self.peek_n(2).kind, TokenKind::Ident(s) if Target::parse_name(s).is_some());

        let (body, end) = if is_target_specific {
            self.expect(&TokenKind::LBrace, "'{'")?;
            let mut target_blocks = Vec::new();
            while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
                let tb_start = self.expect(&TokenKind::For, "'for'")?.span;
                let (t_name, t_span) =
                    self.expect_ident("target name ('typescript', 'go', or 'rust')")?;
                let Some(target) = Target::parse_name(&t_name) else {
                    self.diagnostics.push(Diagnostic::error(
                        "E115",
                        format!("Unknown target '{}'", t_name),
                        t_span,
                    ));
                    return None;
                };
                let block = self.parse_block()?;
                let tb_end = block.span;
                target_blocks.push(TargetBlock {
                    target,
                    block,
                    span: tb_start.merge(tb_end),
                });
            }
            let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
            (FunctionBody::TargetSpecific(target_blocks), end)
        } else {
            let block = self.parse_block()?;
            let end = block.span;
            (FunctionBody::Portable(block), end)
        };

        Some(FunctionDecl {
            public,
            is_async,
            is_generator,
            name,
            params,
            return_type,
            body,
            span: start.merge(end),
        })
    }

    fn parse_emit_type_spec(&mut self) -> Option<TypeExpr> {
        let start = self.expect_ident_word("emitting")?;
        let ok_ty = self.parse_type_expr()?;
        let item_ty = if self.check(&TokenKind::Or) && self.check_ident_at(1, "fails") {
            self.advance(); // 'or'
            let fails_span = self.advance().span; // 'fails'
            let err_ty = if self.eat_ident("with") {
                self.parse_type_expr()?
            } else {
                TypeExpr {
                    kind: TypeExprKind::Named("Text".to_string()),
                    span: fails_span,
                }
            };
            let span = ok_ty.span.merge(err_ty.span);
            TypeExpr {
                kind: TypeExprKind::Result(Box::new(ok_ty), Box::new(err_ty)),
                span,
            }
        } else {
            ok_ty
        };
        let span = start.merge(item_ty.span);
        Some(TypeExpr {
            kind: TypeExprKind::Stream(Box::new(item_ty)),
            span,
        })
    }

    fn parse_return_type_spec(&mut self) -> Option<TypeExpr> {
        if !self.eat_ident("returning") {
            return Some(TypeExpr {
                kind: TypeExprKind::Named("Nothing".to_string()),
                span: self.prev_span(),
            });
        }
        let ok_ty = self.parse_type_expr()?;
        if self.check(&TokenKind::Or) && self.check_ident_at(1, "fails") {
            self.advance(); // 'or'
            let fails_span = self.advance().span; // 'fails'
            let err_ty = if self.eat_ident("with") {
                self.parse_type_expr()?
            } else {
                TypeExpr {
                    kind: TypeExprKind::Named("Text".to_string()),
                    span: fails_span,
                }
            };
            let span = ok_ty.span.merge(err_ty.span);
            Some(TypeExpr {
                kind: TypeExprKind::Result(Box::new(ok_ty), Box::new(err_ty)),
                span,
            })
        } else {
            Some(ok_ty)
        }
    }

    fn parse_type_expr(&mut self) -> Option<TypeExpr> {
        if self.eat(&TokenKind::LParen) {
            let inner = self.parse_type_expr()?;
            self.expect(&TokenKind::RParen, "')'")?;
            return Some(inner);
        }

        if self.eat_ident("List") {
            let start = self.prev_span();
            self.expect_ident_word("of")?;
            let elem = self.parse_type_expr()?;
            let span = start.merge(elem.span);
            return Some(TypeExpr {
                kind: TypeExprKind::List(Box::new(elem)),
                span,
            });
        }

        if self.eat_ident("Map") {
            let start = self.prev_span();
            self.expect_ident_word("from")?;
            let key = self.parse_type_expr()?;
            self.expect_ident_word("to")?;
            let val = self.parse_type_expr()?;
            let span = start.merge(val.span);
            return Some(TypeExpr {
                kind: TypeExprKind::Map(Box::new(key), Box::new(val)),
                span,
            });
        }

        if self.eat_ident("Stream") {
            let start = self.prev_span();
            self.expect_ident_word("of")?;
            let elem = self.parse_type_expr()?;
            let span = start.merge(elem.span);
            return Some(TypeExpr {
                kind: TypeExprKind::Stream(Box::new(elem)),
                span,
            });
        }

        if self.eat_ident("Optional") {
            let start = self.prev_span();
            let inner = self.parse_type_expr()?;
            let span = start.merge(inner.span);
            return Some(TypeExpr {
                kind: TypeExprKind::Optional(Box::new(inner)),
                span,
            });
        }

        if self.eat_ident("Result") {
            let start = self.prev_span();
            self.expect_ident_word("of")?;
            let ok_ty = self.parse_type_expr()?;
            self.expect(&TokenKind::Or, "'or'")?;
            let err_ty = self.parse_type_expr()?;
            let span = start.merge(err_ty.span);
            return Some(TypeExpr {
                kind: TypeExprKind::Result(Box::new(ok_ty), Box::new(err_ty)),
                span,
            });
        }

        if self.eat_ident("function") {
            let start = self.prev_span();
            self.expect(&TokenKind::LParen, "'('")?;
            let mut params = Vec::new();
            while !self.check(&TokenKind::RParen) && !self.check(&TokenKind::Eof) {
                params.push(self.parse_type_expr()?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RParen, "')'")?;
            let ret = self.parse_return_type_spec()?;
            let span = start.merge(ret.span);
            return Some(TypeExpr {
                kind: TypeExprKind::Function {
                    params,
                    ret: Box::new(ret),
                },
                span,
            });
        }

        let (name, span) = self.expect_ident("type name")?;
        Some(TypeExpr {
            kind: TypeExprKind::Named(name),
            span,
        })
    }

    fn parse_block(&mut self) -> Option<Block> {
        let start = self.expect(&TokenKind::LBrace, "'{'")?.span;
        let mut stmts = Vec::new();
        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            self.eat(&TokenKind::Semicolon);
            if self.check(&TokenKind::RBrace) {
                break;
            }
            if let Some(stmt) = self.parse_stmt() {
                stmts.push(stmt);
            } else {
                // Recover to next line or closing brace.
                while !self.check(&TokenKind::RBrace)
                    && !self.check(&TokenKind::Eof)
                    && !self.peek().newline_before
                {
                    self.advance();
                }
            }
            self.eat(&TokenKind::Semicolon);
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
        Some(Block {
            stmts,
            span: start.merge(end),
        })
    }

    fn parse_stmt(&mut self) -> Option<Stmt> {
        match &self.peek().kind {
            TokenKind::Let => self.parse_let_stmt(),
            TokenKind::Set => self.parse_set_stmt(),
            TokenKind::If => self.parse_if_stmt(),
            TokenKind::For => self.parse_for_stmt(),
            TokenKind::While => self.parse_while_stmt(),
            TokenKind::Match => self.parse_match_stmt(),
            TokenKind::Return => self.parse_return_stmt(),
            TokenKind::Stop => {
                let span = self.advance().span;
                Some(Stmt {
                    kind: StmtKind::Stop,
                    span,
                })
            }
            TokenKind::Skip => {
                let span = self.advance().span;
                Some(Stmt {
                    kind: StmtKind::Skip,
                    span,
                })
            }
            TokenKind::Ident(word)
                if word == "append"
                    && !matches!(
                        self.peek_n(1).kind,
                        TokenKind::LParen | TokenKind::Dot | TokenKind::Assign
                    ) =>
            {
                self.parse_append_stmt()
            }
            TokenKind::Ident(word)
                if word == "put"
                    && !matches!(
                        self.peek_n(1).kind,
                        TokenKind::LParen | TokenKind::Dot | TokenKind::Assign
                    ) =>
            {
                self.parse_put_stmt()
            }
            TokenKind::Ident(word)
                if word == "remove"
                    && !matches!(
                        self.peek_n(1).kind,
                        TokenKind::LParen | TokenKind::Dot | TokenKind::Assign
                    ) =>
            {
                self.parse_remove_stmt()
            }
            TokenKind::Ident(word)
                if word == "yield"
                    && !matches!(
                        self.peek_n(1).kind,
                        TokenKind::LParen | TokenKind::Dot | TokenKind::Assign
                    ) =>
            {
                self.parse_yield_stmt()
            }
            _ => {
                let expr = self.parse_expr()?;
                let span = expr.span;
                Some(Stmt {
                    kind: StmtKind::Expr(expr),
                    span,
                })
            }
        }
    }

    fn parse_let_stmt(&mut self) -> Option<Stmt> {
        let start = self.advance().span; // 'let'
        let mutable = self.eat_ident("mutable");
        let (name, _) = self.expect_ident("variable name")?;
        let ty = if self.eat(&TokenKind::Colon) {
            Some(self.parse_type_expr()?)
        } else {
            None
        };
        self.expect(&TokenKind::Assign, "'='")?;
        let value = self.parse_expr()?;
        let span = start.merge(value.span);
        Some(Stmt {
            kind: StmtKind::Let {
                name,
                mutable,
                ty,
                value,
            },
            span,
        })
    }

    fn parse_set_stmt(&mut self) -> Option<Stmt> {
        let start = self.advance().span; // 'set'
        let (name, _) = self.expect_ident("variable name")?;
        self.expect_ident_word("to")?;
        let value = self.parse_expr()?;
        let span = start.merge(value.span);
        Some(Stmt {
            kind: StmtKind::Set { name, value },
            span,
        })
    }

    fn parse_append_stmt(&mut self) -> Option<Stmt> {
        let start = self.advance().span; // 'append'
        let value = self.parse_expr()?;
        self.expect_ident_word("to")?;
        let (target, end) = self.expect_ident("list variable name")?;
        Some(Stmt {
            kind: StmtKind::Append { value, target },
            span: start.merge(end),
        })
    }

    fn parse_put_stmt(&mut self) -> Option<Stmt> {
        let start = self.advance().span; // 'put'
        let value = self.parse_expr()?;
        self.expect_ident_word("at")?;
        let key = self.parse_expr()?;
        self.expect_ident_word("in")?;
        let (target, end) = self.expect_ident("map variable name")?;
        Some(Stmt {
            kind: StmtKind::Put { value, key, target },
            span: start.merge(end),
        })
    }

    fn parse_remove_stmt(&mut self) -> Option<Stmt> {
        let start = self.advance().span; // 'remove'
        let key = self.parse_expr()?;
        self.expect_ident_word("from")?;
        let (target, end) = self.expect_ident("map variable name")?;
        Some(Stmt {
            kind: StmtKind::Remove { key, target },
            span: start.merge(end),
        })
    }

    fn parse_if_stmt(&mut self) -> Option<Stmt> {
        let start = self.advance().span; // 'if'
        let condition = self.parse_expr_no_struct_lit()?;
        let then_block = self.parse_block()?;
        let mut end = then_block.span;
        let else_branch = if self.eat(&TokenKind::Otherwise) {
            if self.check(&TokenKind::If) {
                let elif = self.parse_if_stmt()?;
                end = elif.span;
                Some(ElseBranch::ElseIf(Box::new(elif)))
            } else {
                let else_block = self.parse_block()?;
                end = else_block.span;
                Some(ElseBranch::Else(else_block))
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

    fn parse_yield_stmt(&mut self) -> Option<Stmt> {
        let start = self.advance().span; // 'yield'
        if self.eat_ident("all") {
            let stream = self.parse_expr()?;
            let span = start.merge(stream.span);
            Some(Stmt {
                kind: StmtKind::YieldAll(stream),
                span,
            })
        } else {
            let value = self.parse_expr()?;
            let span = start.merge(value.span);
            Some(Stmt {
                kind: StmtKind::Yield(value),
                span,
            })
        }
    }

    fn parse_for_stmt(&mut self) -> Option<Stmt> {
        let start = self.advance().span; // 'for'
        self.expect_ident_word("each")?;
        if self.eat_ident("await") {
            let (var, _) = self.expect_ident("loop variable name")?;
            self.expect_ident_word("in")?;
            let stream = self.parse_expr_no_struct_lit()?;
            let body = self.parse_block()?;
            let span = start.merge(body.span);
            return Some(Stmt {
                kind: StmtKind::ForEachAwait { var, stream, body },
                span,
            });
        }
        let (var, _) = self.expect_ident("loop variable name")?;
        let value_var = if self.eat(&TokenKind::Comma) {
            Some(self.expect_ident("map value variable name")?.0)
        } else {
            None
        };
        self.expect_ident_word("in")?;
        let first = self.parse_expr_no_struct_lit()?;
        let iterable = if self.eat_ident("to") {
            let end_expr = self.parse_expr_no_struct_lit()?;
            Iterable::Range {
                start: first,
                end: end_expr,
                inclusive: false,
            }
        } else if self.eat_ident("through") {
            let end_expr = self.parse_expr_no_struct_lit()?;
            Iterable::Range {
                start: first,
                end: end_expr,
                inclusive: true,
            }
        } else {
            Iterable::Expr(first)
        };
        let body = self.parse_block()?;
        let span = start.merge(body.span);
        Some(Stmt {
            kind: StmtKind::ForEach {
                var,
                value_var,
                iterable,
                body,
            },
            span,
        })
    }

    fn parse_while_stmt(&mut self) -> Option<Stmt> {
        let start = self.advance().span; // 'while'
        let condition = self.parse_expr_no_struct_lit()?;
        let body = self.parse_block()?;
        let span = start.merge(body.span);
        Some(Stmt {
            kind: StmtKind::While { condition, body },
            span,
        })
    }

    fn parse_match_stmt(&mut self) -> Option<Stmt> {
        let start = self.advance().span; // 'match'
        let subject = self.parse_expr_no_struct_lit()?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut arms = Vec::new();
        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            let arm_start = self.expect(&TokenKind::When, "'when'")?.span;
            let pattern = self.parse_pattern()?;
            let body = if self.eat(&TokenKind::FatArrow) {
                if self.check(&TokenKind::LBrace) {
                    self.parse_block()?
                } else {
                    let stmt = self.parse_stmt()?;
                    let s = stmt.span;
                    Block {
                        stmts: vec![stmt],
                        span: s,
                    }
                }
            } else {
                self.parse_block()?
            };
            let arm_end = body.span;
            arms.push(MatchArm {
                pattern,
                body,
                span: arm_start.merge(arm_end),
            });
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
        Some(Stmt {
            kind: StmtKind::Match { subject, arms },
            span: start.merge(end),
        })
    }

    fn parse_pattern(&mut self) -> Option<Pattern> {
        if self.eat(&TokenKind::Otherwise) {
            return Some(Pattern {
                kind: PatternKind::Wildcard,
                span: self.prev_span(),
            });
        }
        let (name, start) = self.expect_ident("pattern name")?;
        if name == "_" {
            return Some(Pattern {
                kind: PatternKind::Wildcard,
                span: start,
            });
        }
        if name == "ok" && self.eat(&TokenKind::LParen) {
            let (binding, _) = self.expect_ident("binding name")?;
            let end = self.expect(&TokenKind::RParen, "')'")?.span;
            return Some(Pattern {
                kind: PatternKind::Ok(binding),
                span: start.merge(end),
            });
        }
        if name == "error" && self.eat(&TokenKind::LParen) {
            let (binding, _) = self.expect_ident("binding name")?;
            let end = self.expect(&TokenKind::RParen, "')'")?.span;
            return Some(Pattern {
                kind: PatternKind::Error(binding),
                span: start.merge(end),
            });
        }
        if name == "some" && self.eat(&TokenKind::LParen) {
            let (binding, _) = self.expect_ident("binding name")?;
            let end = self.expect(&TokenKind::RParen, "')'")?.span;
            return Some(Pattern {
                kind: PatternKind::Some(binding),
                span: start.merge(end),
            });
        }
        if name == "none" && !self.check(&TokenKind::LParen) {
            return Some(Pattern {
                kind: PatternKind::None,
                span: start,
            });
        }
        let mut bindings = Vec::new();
        let end = if self.eat(&TokenKind::LParen) {
            while !self.check(&TokenKind::RParen) && !self.check(&TokenKind::Eof) {
                bindings.push(self.expect_ident("pattern binding")?.0);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RParen, "')'")?.span
        } else {
            start
        };
        Some(Pattern {
            kind: PatternKind::Variant { name, bindings },
            span: start.merge(end),
        })
    }

    fn parse_return_stmt(&mut self) -> Option<Stmt> {
        let start = self.advance().span; // 'return'
        if self.peek().newline_before
            || matches!(
                self.peek().kind,
                TokenKind::RBrace | TokenKind::Semicolon | TokenKind::Eof
            )
        {
            return Some(Stmt {
                kind: StmtKind::Return(None),
                span: start,
            });
        }
        let expr = self.parse_expr()?;
        let span = start.merge(expr.span);
        Some(Stmt {
            kind: StmtKind::Return(Some(expr)),
            span,
        })
    }

    // --- Expressions ---

    fn parse_expr_no_struct_lit(&mut self) -> Option<Expr> {
        let prev = self.allow_struct_lit;
        self.allow_struct_lit = false;
        let result = self.parse_expr();
        self.allow_struct_lit = prev;
        result
    }

    fn parse_expr(&mut self) -> Option<Expr> {
        self.parse_railway()
    }

    fn parse_railway(&mut self) -> Option<Expr> {
        let mut expr = self.parse_or()?;
        loop {
            if self.check_ident("then") && self.check_ident_at(1, "try") {
                self.advance();
                self.advance();
                let arg = self.parse_or()?;
                let span = expr.span.merge(arg.span);
                expr = Expr {
                    kind: ExprKind::MethodCall {
                        receiver: Box::new(expr),
                        method: "and_then".to_string(),
                        args: vec![CallArg::positional(arg)],
                    },
                    span,
                };
            } else if self.check_ident("then")
                && (self.check_ident_at(1, "transform") || self.check_ident_at(1, "map"))
            {
                self.advance();
                self.advance();
                let arg = self.parse_or()?;
                let span = expr.span.merge(arg.span);
                expr = Expr {
                    kind: ExprKind::MethodCall {
                        receiver: Box::new(expr),
                        method: "map".to_string(),
                        args: vec![CallArg::positional(arg)],
                    },
                    span,
                };
            } else if self.check_ident("on")
                && self.check_ident_at(1, "error")
                && (self.check_ident_at(2, "transform") || self.check_ident_at(2, "map"))
            {
                self.advance();
                self.advance();
                self.advance();
                let arg = self.parse_or()?;
                let span = expr.span.merge(arg.span);
                expr = Expr {
                    kind: ExprKind::MethodCall {
                        receiver: Box::new(expr),
                        method: "map_error".to_string(),
                        args: vec![CallArg::positional(arg)],
                    },
                    span,
                };
            } else if self.check_ident("on")
                && self.check_ident_at(1, "error")
                && self.check_ident_at(2, "recover")
            {
                self.advance();
                self.advance();
                self.advance();
                let arg = self.parse_or()?;
                let span = expr.span.merge(arg.span);
                expr = Expr {
                    kind: ExprKind::MethodCall {
                        receiver: Box::new(expr),
                        method: "or_else".to_string(),
                        args: vec![CallArg::positional(arg)],
                    },
                    span,
                };
            } else if self.check(&TokenKind::Or) && self.check_ident_at(1, "default") {
                self.advance();
                self.advance();
                let fallback = self.parse_or()?;
                let span = expr.span.merge(fallback.span);
                expr = Expr {
                    kind: ExprKind::OrDefault {
                        expr: Box::new(expr),
                        fallback: Box::new(fallback),
                    },
                    span,
                };
            } else if self.check(&TokenKind::Or)
                && self.check_ident_at(1, "error")
                && !matches!(self.peek_n(2).kind, TokenKind::LParen)
            {
                self.advance();
                self.advance();
                let err_expr = self.parse_or()?;
                let span = expr.span.merge(err_expr.span);
                expr = Expr {
                    kind: ExprKind::MethodCall {
                        receiver: Box::new(expr),
                        method: "ok_or".to_string(),
                        args: vec![CallArg::positional(err_expr)],
                    },
                    span,
                };
            } else if self.check(&TokenKind::Or) && self.check_ident_at(1, "fail") {
                self.advance();
                let end = self.advance().span;
                let span = expr.span.merge(end);
                expr = Expr {
                    kind: ExprKind::OrFail(Box::new(expr)),
                    span,
                };
            } else {
                break;
            }
        }
        Some(expr)
    }

    fn parse_or(&mut self) -> Option<Expr> {
        let mut left = self.parse_and()?;
        while self.check(&TokenKind::Or)
            && !self.check_ident_at(1, "fail")
            && !self.check_ident_at(1, "default")
            && !(self.check_ident_at(1, "error")
                && !matches!(self.peek_n(2).kind, TokenKind::LParen))
        {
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
        let mut left = self.parse_or_default()?;
        while self.check(&TokenKind::Is) {
            self.advance(); // 'is'
            if self.eat(&TokenKind::Not) {
                let right = self.parse_or_default()?;
                let span = left.span.merge(right.span);
                left = Expr {
                    kind: ExprKind::Binary {
                        op: BinaryOp::Neq,
                        left: Box::new(left),
                        right: Box::new(right),
                    },
                    span,
                };
            } else if self.check_ident("less") && self.check_ident_at(1, "than") {
                self.advance();
                self.advance();
                let right = self.parse_or_default()?;
                let span = left.span.merge(right.span);
                left = Expr {
                    kind: ExprKind::Binary {
                        op: BinaryOp::Lt,
                        left: Box::new(left),
                        right: Box::new(right),
                    },
                    span,
                };
            } else if self.check_ident("greater") && self.check_ident_at(1, "than") {
                self.advance();
                self.advance();
                let right = self.parse_or_default()?;
                let span = left.span.merge(right.span);
                left = Expr {
                    kind: ExprKind::Binary {
                        op: BinaryOp::Gt,
                        left: Box::new(left),
                        right: Box::new(right),
                    },
                    span,
                };
            } else if self.check_ident("at") && self.check_ident_at(1, "least") {
                self.advance();
                self.advance();
                let right = self.parse_or_default()?;
                let span = left.span.merge(right.span);
                left = Expr {
                    kind: ExprKind::Binary {
                        op: BinaryOp::Gte,
                        left: Box::new(left),
                        right: Box::new(right),
                    },
                    span,
                };
            } else if self.check_ident("at") && self.check_ident_at(1, "most") {
                self.advance();
                self.advance();
                let right = self.parse_or_default()?;
                let span = left.span.merge(right.span);
                left = Expr {
                    kind: ExprKind::Binary {
                        op: BinaryOp::Lte,
                        left: Box::new(left),
                        right: Box::new(right),
                    },
                    span,
                };
            } else if self.check_ident("ok") && !matches!(self.peek_n(1).kind, TokenKind::LParen) {
                let end = self.advance().span;
                let span = left.span.merge(end);
                left = Expr {
                    kind: ExprKind::StateCheck {
                        expr: Box::new(left),
                        check: StateCheckKind::IsOk,
                    },
                    span,
                };
            } else if self.check_ident("error") && !matches!(self.peek_n(1).kind, TokenKind::LParen)
            {
                let end = self.advance().span;
                let span = left.span.merge(end);
                left = Expr {
                    kind: ExprKind::StateCheck {
                        expr: Box::new(left),
                        check: StateCheckKind::IsError,
                    },
                    span,
                };
            } else if self.check_ident("some") && !matches!(self.peek_n(1).kind, TokenKind::LParen)
            {
                let end = self.advance().span;
                let span = left.span.merge(end);
                left = Expr {
                    kind: ExprKind::StateCheck {
                        expr: Box::new(left),
                        check: StateCheckKind::IsSome,
                    },
                    span,
                };
            } else if self.check_ident("none") && !matches!(self.peek_n(1).kind, TokenKind::LParen)
            {
                let end = self.advance().span;
                let span = left.span.merge(end);
                left = Expr {
                    kind: ExprKind::StateCheck {
                        expr: Box::new(left),
                        check: StateCheckKind::IsNone,
                    },
                    span,
                };
            } else {
                let right = self.parse_or_default()?;
                let span = left.span.merge(right.span);
                left = Expr {
                    kind: ExprKind::Binary {
                        op: BinaryOp::Eq,
                        left: Box::new(left),
                        right: Box::new(right),
                    },
                    span,
                };
            }
        }
        Some(left)
    }

    fn parse_or_default(&mut self) -> Option<Expr> {
        let mut left = self.parse_additive()?;
        loop {
            if !self.peek().newline_before
                && self.check(&TokenKind::Or)
                && self.check_ident_at(1, "default")
            {
                self.advance();
                self.advance();
                let fallback = self.parse_additive()?;
                let span = left.span.merge(fallback.span);
                left = Expr {
                    kind: ExprKind::OrDefault {
                        expr: Box::new(left),
                        fallback: Box::new(fallback),
                    },
                    span,
                };
            } else if !self.peek().newline_before
                && self.check(&TokenKind::Or)
                && self.check_ident_at(1, "error")
                && !matches!(self.peek_n(2).kind, TokenKind::LParen)
            {
                self.advance();
                self.advance();
                let err_expr = self.parse_additive()?;
                let span = left.span.merge(err_expr.span);
                left = Expr {
                    kind: ExprKind::MethodCall {
                        receiver: Box::new(left),
                        method: "ok_or".to_string(),
                        args: vec![CallArg::positional(err_expr)],
                    },
                    span,
                };
            } else {
                break;
            }
        }
        Some(left)
    }

    fn parse_additive(&mut self) -> Option<Expr> {
        let mut left = self.parse_multiplicative()?;
        loop {
            let op = if self.eat(&TokenKind::Plus) {
                BinaryOp::Add
            } else if self.eat(&TokenKind::Minus) {
                BinaryOp::Sub
            } else if self.check_ident("joined") && self.check_ident_at(1, "with") {
                self.advance();
                self.advance();
                BinaryOp::JoinText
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
        if self.eat(&TokenKind::Not) {
            let start = self.prev_span();
            let expr = self.parse_unary()?;
            let span = start.merge(expr.span);
            return Some(Expr {
                kind: ExprKind::Unary {
                    op: UnaryOp::Not,
                    expr: Box::new(expr),
                },
                span,
            });
        }
        if self.eat(&TokenKind::Minus) {
            let start = self.prev_span();
            let expr = self.parse_unary()?;
            let span = start.merge(expr.span);
            return Some(Expr {
                kind: ExprKind::Unary {
                    op: UnaryOp::Neg,
                    expr: Box::new(expr),
                },
                span,
            });
        }
        if self.check_ident("length") && self.check_ident_at(1, "of") {
            let start = self.advance().span;
            self.advance(); // 'of'
            let expr = self.parse_unary()?;
            let span = start.merge(expr.span);
            return Some(Expr {
                kind: ExprKind::LengthOf(Box::new(expr)),
                span,
            });
        }
        if self.check_ident("all")
            && self.check_ident_at(1, "ok")
            && self.check_ident_at(2, "of")
        {
            let start = self.advance().span;
            self.advance(); // 'ok'
            self.advance(); // 'of'
            let expr = self.parse_unary()?;
            let span = start.merge(expr.span);
            return Some(Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident("combine".to_string()),
                        span: start,
                    }),
                    args: vec![CallArg::positional(expr)],
                },
                span,
            });
        }
        if self.check_ident("await")
            && !matches!(self.peek_n(1).kind, TokenKind::LParen | TokenKind::Dot | TokenKind::Assign)
        {
            let start = self.advance().span;
            let expr = self.parse_unary()?;
            let span = start.merge(expr.span);
            return Some(Expr {
                kind: ExprKind::Await(Box::new(expr)),
                span,
            });
        }
        self.parse_postfix()
    }

    fn parse_postfix(&mut self) -> Option<Expr> {
        let mut expr = self.parse_primary()?;
        loop {
            if self.eat(&TokenKind::Dot) {
                let (field, field_span) = self.expect_ident("field or method name")?;
                if self.check(&TokenKind::LParen) && !self.peek().newline_before {
                    let (args, end) = self.parse_arg_list()?;
                    let span = expr.span.merge(end);
                    expr = Expr {
                        kind: ExprKind::MethodCall {
                            receiver: Box::new(expr),
                            method: field,
                            args,
                        },
                        span,
                    };
                } else {
                    let span = expr.span.merge(field_span);
                    expr = Expr {
                        kind: ExprKind::FieldAccess {
                            target: Box::new(expr),
                            field,
                        },
                        span,
                    };
                }
            } else if self.check(&TokenKind::LParen) && !self.peek().newline_before {
                let (args, end) = self.parse_arg_list()?;
                let span = expr.span.merge(end);
                expr = Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(expr),
                        args,
                    },
                    span,
                };
            } else if self.check_ident("with") && matches!(self.peek_n(1).kind, TokenKind::LBrace) {
                self.advance(); // 'with'
                let (updates, end) = self.parse_field_init_list()?;
                let span = expr.span.merge(end);
                expr = Expr {
                    kind: ExprKind::RecordUpdate {
                        base: Box::new(expr),
                        updates,
                    },
                    span,
                };
            } else if self.eat_ident("as") {
                if let TokenKind::StringLit(target_type) = self.peek().kind.clone() {
                    let end = self.advance().span;
                    let span = expr.span.merge(end);
                    expr = Expr {
                        kind: ExprKind::TargetCast {
                            expr: Box::new(expr),
                            target_type,
                        },
                        span,
                    };
                } else {
                    let ty = self.parse_type_expr()?;
                    let span = expr.span.merge(ty.span);
                    expr = Expr {
                        kind: ExprKind::TypedEmpty {
                            expr: Box::new(expr),
                            ty,
                        },
                        span,
                    };
                }
            } else if self.check(&TokenKind::Or) && self.check_ident_at(1, "fail") {
                self.advance(); // 'or'
                let end = self.advance().span; // 'fail'
                let span = expr.span.merge(end);
                expr = Expr {
                    kind: ExprKind::OrFail(Box::new(expr)),
                    span,
                };
            } else {
                break;
            }
        }
        Some(expr)
    }

    fn parse_arg_list(&mut self) -> Option<(Vec<CallArg>, Span)> {
        self.expect(&TokenKind::LParen, "'('")?;
        let prev = self.allow_struct_lit;
        self.allow_struct_lit = true;
        let mut args = Vec::new();
        while !self.check(&TokenKind::RParen) && !self.check(&TokenKind::Eof) {
            let name = if matches!(self.peek().kind, TokenKind::Ident(_))
                && self.peek_n(1).kind == TokenKind::Colon
            {
                let (label, label_span) = self.expect_ident("argument name")?;
                self.expect(&TokenKind::Colon, "':'")?;
                Some((label, label_span))
            } else {
                None
            };
            let Some(value) = self.parse_expr() else {
                self.allow_struct_lit = prev;
                return None;
            };
            let span = match &name {
                Some((_, ns)) => ns.merge(value.span),
                None => value.span,
            };
            args.push(CallArg { name, value, span });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.allow_struct_lit = prev;
        let end = self.expect(&TokenKind::RParen, "')'")?.span;
        Some((args, end))
    }

    fn is_call_on_start(&self) -> bool {
        self.check_ident("call")
            && matches!(self.peek_n(1).kind, TokenKind::Ident(_))
            && self.peek_n(2).kind == TokenKind::LParen
            && !self.peek_n(2).newline_before
    }

    fn parse_call_receiver(&mut self) -> Option<Expr> {
        let (first, first_span) = self.expect_ident("receiver name")?;
        let mut expr = Expr {
            kind: ExprKind::Ident(first),
            span: first_span,
        };
        while self.eat(&TokenKind::Dot) {
            let (field, field_span) = self.expect_ident("field or method name")?;
            if self.check(&TokenKind::LParen) && !self.peek().newline_before {
                let (args, end) = self.parse_arg_list()?;
                let span = expr.span.merge(end);
                expr = Expr {
                    kind: ExprKind::MethodCall {
                        receiver: Box::new(expr),
                        method: field,
                        args,
                    },
                    span,
                };
            } else {
                let span = expr.span.merge(field_span);
                expr = Expr {
                    kind: ExprKind::FieldAccess {
                        target: Box::new(expr),
                        field,
                    },
                    span,
                };
            }
        }
        Some(expr)
    }

    fn parse_field_init_list(&mut self) -> Option<(Vec<FieldInit>, Span)> {
        self.expect(&TokenKind::LBrace, "'{'")?;
        let prev = self.allow_struct_lit;
        self.allow_struct_lit = true;
        let mut fields = Vec::new();
        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            let Some((name, f_start)) = self.expect_ident("field name") else {
                self.allow_struct_lit = prev;
                return None;
            };
            if self.expect(&TokenKind::Colon, "':'").is_none() {
                self.allow_struct_lit = prev;
                return None;
            }
            let Some(val) = self.parse_expr() else {
                self.allow_struct_lit = prev;
                return None;
            };
            let f_span = f_start.merge(val.span);
            fields.push((name, val, f_span));
            self.eat(&TokenKind::Comma);
        }
        self.allow_struct_lit = prev;
        let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
        Some((fields, end))
    }

    fn is_lambda_start(&self) -> bool {
        if !self.check(&TokenKind::LParen) {
            return false;
        }
        let mut depth = 0usize;
        let mut idx = self.pos;
        while let Some(tok) = self.tokens.get(idx) {
            match tok.kind {
                TokenKind::LParen => depth += 1,
                TokenKind::RParen => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        return matches!(
                            self.tokens.get(idx + 1).map(|t| &t.kind),
                            Some(TokenKind::FatArrow)
                        );
                    }
                }
                TokenKind::Eof => return false,
                _ => {}
            }
            idx += 1;
        }
        false
    }

    fn parse_lambda(&mut self) -> Option<Expr> {
        let start = self.expect(&TokenKind::LParen, "'('")?.span;
        let mut params = Vec::new();
        while !self.check(&TokenKind::RParen) && !self.check(&TokenKind::Eof) {
            let (name, p_start) = self.expect_ident("lambda parameter name")?;
            let ty = if self.eat(&TokenKind::Colon) {
                Some(self.parse_type_expr()?)
            } else {
                None
            };
            let p_end = ty.as_ref().map(|t| t.span).unwrap_or(p_start);
            params.push(LambdaParam {
                name,
                ty,
                span: p_start.merge(p_end),
            });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(&TokenKind::RParen, "')'")?;
        self.expect(&TokenKind::FatArrow, "'=>'")?;
        let (body, end) = if self.check(&TokenKind::LBrace) {
            let block = self.parse_block()?;
            let end = block.span;
            (LambdaBody::Block(block), end)
        } else {
            let prev = self.allow_struct_lit;
            self.allow_struct_lit = true;
            let expr = self.parse_or();
            self.allow_struct_lit = prev;
            let expr = expr?;
            let end = expr.span;
            (LambdaBody::Expr(Box::new(expr)), end)
        };
        Some(Expr {
            kind: ExprKind::Lambda { params, body },
            span: start.merge(end),
        })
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
            TokenKind::StringLit(s) => {
                self.advance();
                Some(Expr {
                    kind: ExprKind::StringLit(s),
                    span: tok.span,
                })
            }
            TokenKind::StringStart(first) => {
                let start = self.advance().span;
                let mut parts = Vec::new();
                if !first.is_empty() {
                    parts.push(StringPart::Literal(first));
                }
                loop {
                    let prev = self.allow_struct_lit;
                    self.allow_struct_lit = true;
                    let expr = self.parse_expr();
                    self.allow_struct_lit = prev;
                    parts.push(StringPart::Expr(expr?));
                    match self.peek().kind.clone() {
                        TokenKind::StringMid(mid) => {
                            self.advance();
                            if !mid.is_empty() {
                                parts.push(StringPart::Literal(mid));
                            }
                        }
                        TokenKind::StringEnd(tail) => {
                            let end = self.advance().span;
                            if !tail.is_empty() {
                                parts.push(StringPart::Literal(tail));
                            }
                            return Some(Expr {
                                kind: ExprKind::InterpolatedString(parts),
                                span: start.merge(end),
                            });
                        }
                        other => {
                            let found = self.peek().clone();
                            self.diagnostics.push(Diagnostic::error(
                                "E119",
                                format!("Expected closing '}}' in interpolated text, found {:?}", other),
                                found.span,
                            ));
                            return None;
                        }
                    }
                }
            }
            TokenKind::LParen => {
                if self.is_lambda_start() {
                    return self.parse_lambda();
                }
                self.advance();
                let prev = self.allow_struct_lit;
                self.allow_struct_lit = true;
                let inner = self.parse_expr();
                self.allow_struct_lit = prev;
                let inner = inner?;
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                Some(Expr {
                    kind: inner.kind,
                    span: tok.span.merge(end),
                })
            }
            TokenKind::LBracket => {
                let start = self.advance().span;
                let prev = self.allow_struct_lit;
                self.allow_struct_lit = true;
                let mut items = Vec::new();
                while !self.check(&TokenKind::RBracket) && !self.check(&TokenKind::Eof) {
                    let Some(item) = self.parse_expr() else {
                        self.allow_struct_lit = prev;
                        return None;
                    };
                    items.push(item);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.allow_struct_lit = prev;
                let end = self.expect(&TokenKind::RBracket, "']'")?.span;
                Some(Expr {
                    kind: ExprKind::ListLit(items),
                    span: start.merge(end),
                })
            }
            TokenKind::LBrace => {
                let start = self.advance().span;
                let prev = self.allow_struct_lit;
                self.allow_struct_lit = true;
                // `{ ident: expr, ... }` parses as an ObjectLit; `{}` or `{ "k": v }` parses as a MapLit.
                let is_object_lit = matches!(self.peek().kind, TokenKind::Ident(_))
                    && matches!(self.peek_n(1).kind, TokenKind::Colon);
                if is_object_lit {
                    let mut fields = Vec::new();
                    while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
                        let Some((k, _)) = self.expect_ident("object field name") else {
                            self.allow_struct_lit = prev;
                            return None;
                        };
                        if self.expect(&TokenKind::Colon, "':'").is_none() {
                            self.allow_struct_lit = prev;
                            return None;
                        }
                        let Some(v) = self.parse_expr() else {
                            self.allow_struct_lit = prev;
                            return None;
                        };
                        fields.push((k, v));
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    self.allow_struct_lit = prev;
                    let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
                    return Some(Expr {
                        kind: ExprKind::ObjectLit(fields),
                        span: start.merge(end),
                    });
                }
                let mut entries = Vec::new();
                while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
                    let Some(k) = self.parse_expr() else {
                        self.allow_struct_lit = prev;
                        return None;
                    };
                    if self.expect(&TokenKind::Colon, "':'").is_none() {
                        self.allow_struct_lit = prev;
                        return None;
                    }
                    let Some(v) = self.parse_expr() else {
                        self.allow_struct_lit = prev;
                        return None;
                    };
                    entries.push((k, v));
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.allow_struct_lit = prev;
                let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
                Some(Expr {
                    kind: ExprKind::MapLit(entries),
                    span: start.merge(end),
                })
            }
            TokenKind::If => self.parse_if_expr(),
            TokenKind::Ident(ref word) if word == "item" && self.check_ident_at(1, "at") => {
                let start = self.advance().span;
                self.advance(); // 'at'
                let index = self.parse_expr()?;
                self.expect_ident_word("in")?;
                let list = self.parse_postfix()?;
                let span = start.merge(list.span);
                Some(Expr {
                    kind: ExprKind::ItemAt {
                        index: Box::new(index),
                        list: Box::new(list),
                    },
                    span,
                })
            }
            TokenKind::Ident(ref word) if word == "value" && self.check_ident_at(1, "at") => {
                let start = self.advance().span;
                self.advance(); // 'at'
                let key = self.parse_expr()?;
                self.expect_ident_word("in")?;
                let map = self.parse_postfix()?;
                let span = start.merge(map.span);
                Some(Expr {
                    kind: ExprKind::ValueAt {
                        key: Box::new(key),
                        map: Box::new(map),
                    },
                    span,
                })
            }
            TokenKind::Ident(_) if self.is_call_on_start() => {
                let start = self.advance().span; // 'call'
                let (method, _) = self.expect_ident("method name")?;
                let (args, _) = self.parse_arg_list()?;
                self.expect_ident_word("on")?;
                let receiver = self.parse_call_receiver()?;
                let span = start.merge(receiver.span);
                let mut expr = Expr {
                    kind: ExprKind::MethodCall {
                        receiver: Box::new(receiver),
                        method,
                        args,
                    },
                    span,
                };
                while self.check_ident("then")
                    && matches!(
                        &self.peek_n(1).kind,
                        TokenKind::Ident(w) if !matches!(w.as_str(), "try" | "transform" | "map")
                    )
                    && self.peek_n(2).kind == TokenKind::LParen
                    && !self.peek_n(2).newline_before
                {
                    self.advance(); // 'then'
                    let (next_method, _) = self.expect_ident("chained method name")?;
                    let (next_args, next_end) = self.parse_arg_list()?;
                    let next_span = expr.span.merge(next_end);
                    expr = Expr {
                        kind: ExprKind::MethodCall {
                            receiver: Box::new(expr),
                            method: next_method,
                            args: next_args,
                        },
                        span: next_span,
                    };
                }
                Some(expr)
            }
            TokenKind::Ident(ref word) if word == "new" && !matches!(self.peek_n(1).kind, TokenKind::LParen | TokenKind::Dot | TokenKind::Assign) => {
                let start = self.advance().span;
                // Parse constructor target path (e.g., `Hono` or `hono.Hono`) followed by `(args...)`.
                let (first, first_span) = self.expect_ident("constructor name")?;
                let mut callee = Expr {
                    kind: ExprKind::Ident(first),
                    span: first_span,
                };
                while self.eat(&TokenKind::Dot) {
                    let (seg, seg_span) = self.expect_ident("constructor member name")?;
                    let span = callee.span.merge(seg_span);
                    callee = Expr {
                        kind: ExprKind::FieldAccess {
                            target: Box::new(callee),
                            field: seg,
                        },
                        span,
                    };
                }
                let (args, end) = self.parse_arg_list()?;
                Some(Expr {
                    kind: ExprKind::New {
                        callee: Box::new(callee),
                        args,
                    },
                    span: start.merge(end),
                })
            }
            TokenKind::Ident(ref word) if word == "none" => {
                self.advance();
                Some(Expr {
                    kind: ExprKind::NoneLit,
                    span: tok.span,
                })
            }
            TokenKind::Ident(name) => {
                self.advance();
                let is_pascal = name.chars().next().is_some_and(|c| c.is_ascii_uppercase());
                if self.allow_struct_lit && is_pascal && self.check(&TokenKind::LBrace) {
                    let (fields, end) = self.parse_field_init_list()?;
                    return Some(Expr {
                        kind: ExprKind::RecordLit { name, fields },
                        span: tok.span.merge(end),
                    });
                }
                Some(Expr {
                    kind: ExprKind::Ident(name),
                    span: tok.span,
                })
            }
            _ => {
                self.advance();
                self.diagnostics.push(Diagnostic::error(
                    "E120",
                    format!("Expected expression, found {:?}", tok.kind),
                    tok.span,
                ));
                None
            }
        }
    }

    fn parse_if_expr(&mut self) -> Option<Expr> {
        let start = self.advance().span; // 'if'
        let condition = self.parse_expr_no_struct_lit()?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let prev = self.allow_struct_lit;
        self.allow_struct_lit = true;
        let then_expr = self.parse_expr();
        self.allow_struct_lit = prev;
        let then_expr = then_expr?;
        self.expect(&TokenKind::RBrace, "'}'")?;
        self.expect(&TokenKind::Otherwise, "'otherwise'")?;
        let (else_expr, end) = if self.check(&TokenKind::If) {
            let nested = self.parse_if_expr()?;
            let end = nested.span;
            (nested, end)
        } else {
            self.expect(&TokenKind::LBrace, "'{'")?;
            let prev = self.allow_struct_lit;
            self.allow_struct_lit = true;
            let e = self.parse_expr();
            self.allow_struct_lit = prev;
            let e = e?;
            let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
            (e, end)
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
}
