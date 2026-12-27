use std::borrow::Cow;

use crate::diagnostics::{Diagnostic, FileId, Span};

#[derive(Debug, Clone, PartialEq)]
pub enum TokenKind {
    // Tier-1 hard keywords (structural & expression boundaries)
    Public,
    Record,
    Choice,
    Class,
    Async,
    Mutable,
    Set,
    If,
    Else,
    Check,
    When,
    While,
    Break,
    Continue,
    Return,
    Succeed,
    Fail,
    Emit,
    Wait,
    Ignore,
    Is,
    And,
    Or,
    Contains,
    Then,
    Do,
    Ask,
    Tell,
    True,
    False,
    None,

    // Identifiers and literals (Tier-2 contextual keywords are Ident)
    Ident(String),
    IntLit(i64),
    DecimalLit(f64),
    StringLit(String),
    StringStart(String),
    StringMid(String),
    StringEnd(String),

    // Punctuation, comparisons, arrows, ranges & arithmetic
    LBrace,
    RBrace,
    LParen,
    RParen,
    LBracket,
    RBracket,
    Colon,
    Comma,
    Dot,
    DotDot,
    DotDotDot,
    DotDotEq,
    Semicolon,
    Assign,
    EqEq,
    BangEq,
    Lt,
    LtEq,
    Gt,
    GtEq,
    Arrow,
    FatArrow,
    Pipe,
    Question,
    Bang,
    Plus,
    PlusEq,
    Minus,
    MinusEq,
    Star,
    StarEq,
    Slash,
    SlashEq,
    Percent,

    Eof,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
    pub newline_before: bool,
}

struct Lexer<'a> {
    file: FileId,
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    newline_seen: bool,
    /// Tracks nested `{` depth inside active `{expr}` string interpolations.
    interp_brace_stack: Vec<usize>,
    diagnostics: Vec<Diagnostic>,
}

pub fn lex(file: FileId, src: &str) -> Result<Vec<Token>, Vec<Diagnostic>> {
    let mut lexer = Lexer {
        file,
        src,
        bytes: src.as_bytes(),
        pos: 0,
        newline_seen: false,
        interp_brace_stack: Vec::new(),
        diagnostics: Vec::new(),
    };
    let tokens = lexer.lex_all();
    if lexer.diagnostics.is_empty() {
        Ok(tokens)
    } else {
        Err(lexer.diagnostics)
    }
}

impl<'a> Lexer<'a> {
    fn lex_all(&mut self) -> Vec<Token> {
        // Clarity sources average more than four bytes per token.
        let mut tokens = Vec::with_capacity(self.bytes.len() / 4 + 1);
        loop {
            self.skip_whitespace_and_comments();
            let newline_before = self.newline_seen;
            self.newline_seen = false;

            if self.pos >= self.bytes.len() {
                tokens.push(Token {
                    kind: TokenKind::Eof,
                    span: Span::new(self.file, self.pos, self.pos),
                    newline_before,
                });
                break;
            }

            let start = self.pos;
            let b = self.bytes[self.pos];

            match b {
                b'{' => {
                    self.pos += 1;
                    if let Some(depth) = self.interp_brace_stack.last_mut() {
                        *depth += 1;
                    }
                    tokens.push(self.tok(TokenKind::LBrace, start, self.pos, newline_before));
                }
                b'}' => {
                    self.pos += 1;
                    if let Some(depth) = self.interp_brace_stack.last_mut() {
                        if *depth == 0 {
                            self.interp_brace_stack.pop();
                            if let Some(t) = self.lex_string_continuation(start, newline_before) {
                                tokens.push(t);
                            }
                            continue;
                        } else {
                            *depth -= 1;
                        }
                    }
                    tokens.push(self.tok(TokenKind::RBrace, start, self.pos, newline_before));
                }
                b'(' => {
                    self.pos += 1;
                    tokens.push(self.tok(TokenKind::LParen, start, self.pos, newline_before));
                }
                b')' => {
                    self.pos += 1;
                    tokens.push(self.tok(TokenKind::RParen, start, self.pos, newline_before));
                }
                b'[' => {
                    self.pos += 1;
                    tokens.push(self.tok(TokenKind::LBracket, start, self.pos, newline_before));
                }
                b']' => {
                    self.pos += 1;
                    tokens.push(self.tok(TokenKind::RBracket, start, self.pos, newline_before));
                }
                b':' => {
                    if self.peek_byte(1) == Some(b':') {
                        self.pos += 2;
                        self.push_transfer_error(
                            start,
                            "Unexpected '::' operator",
                            "Use '.' for member and variant access (e.g. 'Billing Error.empty order')",
                        );
                    } else {
                        self.pos += 1;
                        tokens.push(self.tok(TokenKind::Colon, start, self.pos, newline_before));
                    }
                }
                b',' => {
                    self.pos += 1;
                    tokens.push(self.tok(TokenKind::Comma, start, self.pos, newline_before));
                }
                b'.' => {
                    if self.peek_byte(1) == Some(b'.') {
                        if self.peek_byte(2) == Some(b'=') {
                            self.pos += 3;
                            tokens.push(self.tok(TokenKind::DotDotEq, start, self.pos, newline_before));
                        } else if self.peek_byte(2) == Some(b'.') {
                            self.pos += 3;
                            tokens.push(self.tok(TokenKind::DotDotDot, start, self.pos, newline_before));
                        } else {
                            self.pos += 2;
                            tokens.push(self.tok(TokenKind::DotDot, start, self.pos, newline_before));
                        }
                    } else {
                        self.pos += 1;
                        tokens.push(self.tok(TokenKind::Dot, start, self.pos, newline_before));
                    }
                }
                b';' => {
                    self.pos += 1;
                    tokens.push(self.tok(TokenKind::Semicolon, start, self.pos, newline_before));
                }
                b'@' => {
                    self.pos += 1;
                    self.push_transfer_error(
                        start,
                        "Unexpected '@' symbol",
                        "Use plain-English clauses: 'marked with ...', 'handling ...', or 'from ...'",
                    );
                }
                b'?' => {
                    if self.peek_byte(1) == Some(b'?') {
                        self.pos += 2;
                        self.push_transfer_error(
                            start,
                            "Unexpected '??' operator",
                            "Use 'or default ...' for fallback values (e.g. 'value or default \"Unknown\"')",
                        );
                    } else {
                        self.pos += 1;
                        tokens.push(self.tok(TokenKind::Question, start, self.pos, newline_before));
                    }
                }
                b'=' => {
                    if self.peek_byte(1) == Some(b'>') {
                        self.pos += 2;
                        tokens.push(self.tok(TokenKind::FatArrow, start, self.pos, newline_before));
                    } else if self.peek_byte(1) == Some(b'=') {
                        if self.peek_byte(2) == Some(b'=') {
                            self.pos += 3;
                            self.push_transfer_error(
                                start,
                                "Unexpected '===' operator",
                                "Use '==' for equality in Clarity (e.g. 'id == 42')",
                            );
                        } else {
                            self.pos += 2;
                            tokens.push(self.tok(TokenKind::EqEq, start, self.pos, newline_before));
                        }
                    } else {
                        self.pos += 1;
                        tokens.push(self.tok(TokenKind::Assign, start, self.pos, newline_before));
                    }
                }
                b'!' => {
                    if self.peek_byte(1) == Some(b'=') {
                        if self.peek_byte(2) == Some(b'=') {
                            self.pos += 3;
                            self.push_transfer_error(
                                start,
                                "Unexpected '!==' operator",
                                "Use '!=' for inequality in Clarity (e.g. 'id != 0')",
                            );
                        } else {
                            self.pos += 2;
                            tokens.push(self.tok(TokenKind::BangEq, start, self.pos, newline_before));
                        }
                    } else {
                        self.pos += 1;
                        tokens.push(self.tok(TokenKind::Bang, start, self.pos, newline_before));
                    }
                }
                b'<' => {
                    if self.peek_byte(1) == Some(b'=') {
                        self.pos += 2;
                        tokens.push(self.tok(TokenKind::LtEq, start, self.pos, newline_before));
                    } else {
                        self.pos += 1;
                        tokens.push(self.tok(TokenKind::Lt, start, self.pos, newline_before));
                    }
                }
                b'>' => {
                    if self.peek_byte(1) == Some(b'=') {
                        self.pos += 2;
                        tokens.push(self.tok(TokenKind::GtEq, start, self.pos, newline_before));
                    } else {
                        self.pos += 1;
                        tokens.push(self.tok(TokenKind::Gt, start, self.pos, newline_before));
                    }
                }
                b'+' => {
                    if self.peek_byte(1) == Some(b'=') {
                        self.pos += 2;
                        tokens.push(self.tok(TokenKind::PlusEq, start, self.pos, newline_before));
                    } else {
                        self.pos += 1;
                        tokens.push(self.tok(TokenKind::Plus, start, self.pos, newline_before));
                    }
                }
                b'-' => {
                    if self.peek_byte(1) == Some(b'>') {
                        self.pos += 2;
                        tokens.push(self.tok(TokenKind::Arrow, start, self.pos, newline_before));
                    } else if self.peek_byte(1) == Some(b'=') {
                        self.pos += 2;
                        tokens.push(self.tok(TokenKind::MinusEq, start, self.pos, newline_before));
                    } else {
                        self.pos += 1;
                        tokens.push(self.tok(TokenKind::Minus, start, self.pos, newline_before));
                    }
                }
                b'*' => {
                    if self.peek_byte(1) == Some(b'=') {
                        self.pos += 2;
                        tokens.push(self.tok(TokenKind::StarEq, start, self.pos, newline_before));
                    } else {
                        self.pos += 1;
                        tokens.push(self.tok(TokenKind::Star, start, self.pos, newline_before));
                    }
                }
                b'/' => {
                    if self.peek_byte(1) == Some(b'=') {
                        self.pos += 2;
                        tokens.push(self.tok(TokenKind::SlashEq, start, self.pos, newline_before));
                    } else {
                        self.pos += 1;
                        tokens.push(self.tok(TokenKind::Slash, start, self.pos, newline_before));
                    }
                }
                b'%' => {
                    self.pos += 1;
                    tokens.push(self.tok(TokenKind::Percent, start, self.pos, newline_before));
                }
                b'&' if self.peek_byte(1) == Some(b'&') => {
                    self.pos += 2;
                    self.push_transfer_error(
                        start,
                        "Unexpected '&&' operator",
                        "Use 'and' for logical conjunction",
                    );
                }
                b'|' if self.peek_byte(1) == Some(b'|') => {
                    self.pos += 2;
                    self.push_transfer_error(
                        start,
                        "Unexpected '||' operator",
                        "Use 'or' for logical disjunction",
                    );
                }
                b'|' => {
                    self.pos += 1;
                    tokens.push(self.tok(TokenKind::Pipe, start, self.pos, newline_before));
                }
                b'"' => {
                    if let Some(t) = self.lex_string_start(newline_before) {
                        tokens.push(t);
                    }
                }
                b'0'..=b'9' => {
                    if let Some(t) = self.lex_number(newline_before) {
                        tokens.push(t);
                    }
                }
                b'a'..=b'z' | b'A'..=b'Z' | b'_' => {
                    tokens.push(self.lex_ident_or_keyword(newline_before));
                }
                _ => {
                    let ch = self.src[self.pos..].chars().next().unwrap_or('?');
                    let end = self.pos + ch.len_utf8();
                    self.diagnostics.push(Diagnostic::error(
                        "E101",
                        format!("Unexpected character '{}'", ch),
                        Span::new(self.file, start, end),
                    ));
                    self.pos = end;
                }
            }
        }
        tokens
    }

    fn push_transfer_error(&mut self, start: usize, msg: &str, hint: &str) {
        self.diagnostics.push(
            Diagnostic::error("E101", msg, Span::new(self.file, start, self.pos)).with_hint(hint),
        );
    }

    fn tok(&self, kind: TokenKind, start: usize, end: usize, newline_before: bool) -> Token {
        Token {
            kind,
            span: Span::new(self.file, start, end),
            newline_before,
        }
    }

    fn peek_byte(&self, offset: usize) -> Option<u8> {
        self.bytes.get(self.pos + offset).copied()
    }

    fn skip_whitespace_and_comments(&mut self) {
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            match b {
                b' ' | b'\t' | b'\r' => {
                    self.pos += 1;
                }
                b'\n' => {
                    self.pos += 1;
                    self.newline_seen = true;
                }
                b'/' if self.peek_byte(1) == Some(b'/') => {
                    self.pos += 2;
                    while self.pos < self.bytes.len() && self.bytes[self.pos] != b'\n' {
                        self.pos += 1;
                    }
                }
                b'/' if self.peek_byte(1) == Some(b'*') => {
                    let comment_start = self.pos;
                    self.pos += 2;
                    let mut depth = 1usize;
                    while self.pos < self.bytes.len() && depth > 0 {
                        if self.bytes[self.pos] == b'\n' {
                            self.newline_seen = true;
                            self.pos += 1;
                        } else if self.bytes[self.pos] == b'/' && self.peek_byte(1) == Some(b'*') {
                            depth += 1;
                            self.pos += 2;
                        } else if self.bytes[self.pos] == b'*' && self.peek_byte(1) == Some(b'/') {
                            depth -= 1;
                            self.pos += 2;
                        } else {
                            self.pos += 1;
                        }
                    }
                    if depth > 0 {
                        self.diagnostics.push(Diagnostic::error(
                            "E102",
                            "Unterminated block comment",
                            Span::new(self.file, comment_start, self.pos),
                        ));
                    }
                }
                _ => break,
            }
        }
    }

    fn lex_string_start(&mut self, newline_before: bool) -> Option<Token> {
        let start = self.pos;
        self.pos += 1; // opening '"'
        let (content, interpolated) = self.scan_string_segment(start)?;
        let kind = if interpolated {
            self.interp_brace_stack.push(0);
            TokenKind::StringStart(content)
        } else {
            TokenKind::StringLit(content)
        };
        Some(self.tok(kind, start, self.pos, newline_before))
    }

    fn lex_string_continuation(&mut self, brace_start: usize, newline_before: bool) -> Option<Token> {
        let (content, interpolated) = self.scan_string_segment(brace_start)?;
        let kind = if interpolated {
            self.interp_brace_stack.push(0);
            TokenKind::StringMid(content)
        } else {
            TokenKind::StringEnd(content)
        };
        Some(self.tok(kind, brace_start, self.pos, newline_before))
    }

    fn scan_string_segment(&mut self, start: usize) -> Option<(String, bool)> {
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            // The special bytes are ASCII, so a run never ends inside a multi-byte character.
            let rest = &self.bytes[self.pos..];
            let plain = rest
                .iter()
                .position(|b| matches!(b, b'"' | b'{' | b'}' | b'\\' | b'\n'))
                .unwrap_or(rest.len());
            out.push_str(&self.src[self.pos..self.pos + plain]);
            self.pos += plain;
            let Some(&special) = self.bytes.get(self.pos) else {
                break;
            };
            match special {
                b'"' => {
                    self.pos += 1;
                    return Some((out, false));
                }
                b'{' => {
                    if self.peek_byte(1) == Some(b'{') {
                        out.push('{');
                        self.pos += 2;
                    } else {
                        self.pos += 1;
                        return Some((out, true));
                    }
                }
                b'}' => {
                    if self.peek_byte(1) == Some(b'}') {
                        out.push('}');
                        self.pos += 2;
                    } else {
                        let brace_pos = self.pos;
                        self.pos += 1;
                        self.diagnostics.push(
                            Diagnostic::error(
                                "E104",
                                "Unmatched '}' in text literal",
                                Span::new(self.file, brace_pos, self.pos),
                            )
                            .with_hint("Use '}}' (or '\\}') for a literal '}' inside text"),
                        );
                    }
                }
                b'\\' => {
                    let esc_start = self.pos;
                    self.pos += 1;
                    let Some(next) = self.src[self.pos..].chars().next() else {
                        self.diagnostics.push(Diagnostic::error(
                            "E103",
                            "Unterminated escape sequence in text literal",
                            Span::new(self.file, esc_start, self.pos),
                        ));
                        return None;
                    };
                    self.pos += next.len_utf8();
                    match next {
                        'n' => out.push('\n'),
                        'r' => out.push('\r'),
                        't' => out.push('\t'),
                        '0' => out.push('\0'),
                        '\\' => out.push('\\'),
                        '"' => out.push('"'),
                        '\'' => out.push('\''),
                        '$' => out.push('$'),
                        '{' => out.push('{'),
                        '}' => out.push('}'),
                        'x' => {
                            let hex = self.src.get(self.pos..self.pos + 2);
                            if let Some(h) = hex
                                && let Ok(v) = u8::from_str_radix(h, 16)
                            {
                                out.push(v as char);
                                self.pos += 2;
                            } else {
                                self.diagnostics.push(Diagnostic::error(
                                    "E104",
                                    "Invalid '\\x' hex escape in text literal",
                                    Span::new(self.file, esc_start, self.pos),
                                ));
                            }
                        }
                        'u' => {
                            if self.src[self.pos..].starts_with('{') {
                                if let Some(close_rel) = self.src[self.pos + 1..].find('}') {
                                    let hex = &self.src[self.pos + 1..self.pos + 1 + close_rel];
                                    if let Ok(code) = u32::from_str_radix(hex, 16)
                                        && let Some(ch) = char::from_u32(code)
                                    {
                                        out.push(ch);
                                        self.pos += close_rel + 2;
                                    } else {
                                        self.diagnostics.push(Diagnostic::error(
                                            "E104",
                                            format!("Invalid unicode escape '\\u{{{}}}'", hex),
                                            Span::new(self.file, esc_start, self.pos),
                                        ));
                                    }
                                } else {
                                    self.diagnostics.push(Diagnostic::error(
                                        "E104",
                                        "Unterminated '\\u{...}' escape in text literal",
                                        Span::new(self.file, esc_start, self.pos),
                                    ));
                                }
                            } else if let Some(hex) = self.src.get(self.pos..self.pos + 4)
                                && let Ok(code) = u32::from_str_radix(hex, 16)
                                && let Some(ch) = char::from_u32(code)
                            {
                                out.push(ch);
                                self.pos += 4;
                            } else {
                                self.diagnostics.push(Diagnostic::error(
                                    "E104",
                                    "Invalid '\\u' unicode escape in text literal",
                                    Span::new(self.file, esc_start, self.pos),
                                ));
                            }
                        }
                        other => {
                            self.diagnostics.push(Diagnostic::error(
                                "E104",
                                format!("Unknown escape sequence '\\{}'", other),
                                Span::new(self.file, esc_start, self.pos),
                            ));
                        }
                    }
                }
                _ => {
                    self.diagnostics.push(Diagnostic::error(
                        "E105",
                        "Unterminated text literal",
                        Span::new(self.file, start, self.pos),
                    ));
                    return None;
                }
            }
        }
        self.diagnostics.push(Diagnostic::error(
            "E105",
            "Unterminated text literal",
            Span::new(self.file, start, self.pos),
        ));
        None
    }

    fn lex_number(&mut self, newline_before: bool) -> Option<Token> {
        let start = self.pos;
        let mut is_decimal = false;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b.is_ascii_digit() || b == b'_' {
                self.pos += 1;
            } else if b == b'.'
                && !is_decimal
                && self
                    .peek_byte(1)
                    .is_some_and(|next| next.is_ascii_digit())
            {
                is_decimal = true;
                self.pos += 1;
            } else {
                break;
            }
        }
        let raw = &self.src[start..self.pos];
        let cleaned = if raw.contains('_') {
            Cow::Owned(raw.replace('_', ""))
        } else {
            Cow::Borrowed(raw)
        };
        if is_decimal {
            match cleaned.parse::<f64>() {
                Ok(v) => Some(self.tok(TokenKind::DecimalLit(v), start, self.pos, newline_before)),
                Err(_) => {
                    self.diagnostics.push(Diagnostic::error(
                        "E106",
                        format!("Invalid decimal literal '{}'", raw),
                        Span::new(self.file, start, self.pos),
                    ));
                    None
                }
            }
        } else {
            match cleaned.parse::<i64>() {
                Ok(v) => Some(self.tok(TokenKind::IntLit(v), start, self.pos, newline_before)),
                Err(_) => {
                    self.diagnostics.push(Diagnostic::error(
                        "E106",
                        format!("Invalid whole number literal '{}'", raw),
                        Span::new(self.file, start, self.pos),
                    ));
                    None
                }
            }
        }
    }

    fn lex_ident_or_keyword(&mut self, newline_before: bool) -> Token {
        let start = self.pos;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b.is_ascii_alphanumeric() || b == b'_' {
                self.pos += 1;
            } else {
                break;
            }
        }
        let text = &self.src[start..self.pos];
        let kind = match text {
            "public" => TokenKind::Public,
            "record" => TokenKind::Record,
            "choice" => TokenKind::Choice,
            "class" => TokenKind::Class,
            "async" => TokenKind::Async,
            "mutable" => TokenKind::Mutable,
            "set" => TokenKind::Set,
            "if" => TokenKind::If,
            "else" => TokenKind::Else,
            "check" => TokenKind::Check,
            "when" => TokenKind::When,
            "while" => TokenKind::While,
            "break" => TokenKind::Break,
            "continue" => TokenKind::Continue,
            "return" => TokenKind::Return,
            "succeed" => TokenKind::Succeed,
            "fail" => TokenKind::Fail,
            "emit" => TokenKind::Emit,
            "wait" => TokenKind::Wait,
            "ignore" => TokenKind::Ignore,
            "is" => TokenKind::Is,
            "and" => TokenKind::And,
            "or" => TokenKind::Or,
            "contains" => TokenKind::Contains,
            "then" => TokenKind::Then,
            "do" => TokenKind::Do,
            "ask" => TokenKind::Ask,
            "tell" => TokenKind::Tell,
            "true" => TokenKind::True,
            "false" => TokenKind::False,
            "none" => TokenKind::None,
            _ => TokenKind::Ident(text.to_string()),
        };
        self.tok(kind, start, self.pos, newline_before)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn kinds(src: &str) -> Vec<TokenKind> {
        lex(FileId(0), src)
            .unwrap_or_else(|diags| panic!("{diags:?}"))
            .into_iter()
            .map(|token| token.kind)
            .collect()
    }

    #[test]
    fn number_separators_do_not_change_the_value() {
        use TokenKind::{DecimalLit, Eof, IntLit};
        assert_eq!(
            kinds("1234567 1_234_567 12.5 1_2.5_0 9223372036854775807"),
            [IntLit(1234567), IntLit(1234567), DecimalLit(12.5), DecimalLit(12.5), IntLit(i64::MAX), Eof]
        );
        assert_eq!(lex(FileId(0), "9223372036854775808").unwrap_err()[0].code, "E106");
    }

    #[test]
    fn text_keeps_unicode_escapes_and_interpolation_boundaries() {
        use TokenKind::{Eof, Ident, StringEnd, StringLit, StringMid, StringStart};
        assert_eq!(
            kinds(r#""héé→{a}, {{ünï}} \"\n{b}🎉" "" "plain""#),
            [
                StringStart("héé→".into()),
                Ident("a".into()),
                StringMid(", {ünï} \"\n".into()),
                Ident("b".into()),
                StringEnd("🎉".into()),
                StringLit(String::new()),
                StringLit("plain".into()),
                Eof
            ]
        );
        for unterminated in ["\"é", "\"é\n\""] {
            assert_eq!(lex(FileId(0), unterminated).unwrap_err()[0].code, "E105");
        }
    }
}
