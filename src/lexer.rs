use crate::diagnostics::{Diagnostic, FileId, Span};

#[derive(Debug, Clone, PartialEq)]
pub enum TokenKind {
    // Core keywords
    Define,
    Use,
    Import,
    Public,
    Let,
    Set,
    If,
    Otherwise,
    For,
    While,
    Stop,
    Skip,
    Match,
    When,
    Return,
    And,
    Or,
    Not,
    Is,
    True,
    False,

    // Identifiers and literals
    Ident(String),
    IntLit(i64),
    DecimalLit(f64),
    StringLit(String),
    StringStart(String),
    StringMid(String),
    StringEnd(String),

    // Punctuation & operators
    LBrace,
    RBrace,
    LParen,
    RParen,
    LBracket,
    RBracket,
    Colon,
    Comma,
    Dot,
    Semicolon,
    Assign,
    FatArrow,
    Plus,
    Minus,
    Star,
    Slash,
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
    /// Tracks brace depth inside active string interpolation expressions.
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
        let mut tokens = Vec::new();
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
                    self.pos += 1;
                    tokens.push(self.tok(TokenKind::Colon, start, self.pos, newline_before));
                }
                b',' => {
                    self.pos += 1;
                    tokens.push(self.tok(TokenKind::Comma, start, self.pos, newline_before));
                }
                b'.' => {
                    self.pos += 1;
                    tokens.push(self.tok(TokenKind::Dot, start, self.pos, newline_before));
                }
                b';' => {
                    self.pos += 1;
                    tokens.push(self.tok(TokenKind::Semicolon, start, self.pos, newline_before));
                }
                b'=' => {
                    if self.peek_byte(1) == Some(b'>') {
                        self.pos += 2;
                        tokens.push(self.tok(TokenKind::FatArrow, start, self.pos, newline_before));
                    } else {
                        self.pos += 1;
                        tokens.push(self.tok(TokenKind::Assign, start, self.pos, newline_before));
                    }
                }
                b'+' => {
                    self.pos += 1;
                    tokens.push(self.tok(TokenKind::Plus, start, self.pos, newline_before));
                }
                b'-' => {
                    self.pos += 1;
                    tokens.push(self.tok(TokenKind::Minus, start, self.pos, newline_before));
                }
                b'*' => {
                    self.pos += 1;
                    tokens.push(self.tok(TokenKind::Star, start, self.pos, newline_before));
                }
                b'/' => {
                    self.pos += 1;
                    tokens.push(self.tok(TokenKind::Slash, start, self.pos, newline_before));
                }
                b'%' => {
                    self.pos += 1;
                    tokens.push(self.tok(TokenKind::Percent, start, self.pos, newline_before));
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
            let ch = self.src[self.pos..].chars().next()?;
            match ch {
                '"' => {
                    self.pos += 1;
                    return Some((out, false));
                }
                '{' => {
                    self.pos += 1;
                    return Some((out, true));
                }
                '\\' => {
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
                        '\\' => out.push('\\'),
                        '"' => out.push('"'),
                        '{' => out.push('{'),
                        '}' => out.push('}'),
                        other => {
                            self.diagnostics.push(Diagnostic::error(
                                "E104",
                                format!("Unknown escape sequence '\\{}'", other),
                                Span::new(self.file, esc_start, self.pos),
                            ));
                        }
                    }
                }
                '\n' => {
                    self.diagnostics.push(Diagnostic::error(
                        "E105",
                        "Unterminated text literal",
                        Span::new(self.file, start, self.pos),
                    ));
                    return None;
                }
                other => {
                    out.push(other);
                    self.pos += other.len_utf8();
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
        let cleaned = raw.replace('_', "");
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
            "define" => TokenKind::Define,
            "use" => TokenKind::Use,
            "import" => TokenKind::Import,
            "public" => TokenKind::Public,
            "let" => TokenKind::Let,
            "set" => TokenKind::Set,
            "if" => TokenKind::If,
            "otherwise" => TokenKind::Otherwise,
            "for" => TokenKind::For,
            "while" => TokenKind::While,
            "stop" => TokenKind::Stop,
            "skip" => TokenKind::Skip,
            "match" => TokenKind::Match,
            "when" => TokenKind::When,
            "return" => TokenKind::Return,
            "and" => TokenKind::And,
            "or" => TokenKind::Or,
            "not" => TokenKind::Not,
            "is" => TokenKind::Is,
            "true" => TokenKind::True,
            "false" => TokenKind::False,
            _ => TokenKind::Ident(text.to_string()),
        };
        self.tok(kind, start, self.pos, newline_before)
    }
}
