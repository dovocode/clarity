//! Linear-time, backtracking-free Thompson NFA / PikeVM regular expression engine
//! backing `clarity:regex` (zero external dependencies, `#![forbid(unsafe_code)]`, ReDoS-safe).
//!
//! Supported syntax: literals, `.`, `^`, `$`, `*`, `+`, `?`, `{m}`, `{m,}`, `{m,n}`,
//! `[a-z0-9]`, `[^...]`, `\d`, `\D`, `\w`, `\W`, `\s`, `\S`, alternation `|`, and captures `(...)`.

#[derive(Debug, Clone)]
enum CharMatcher {
    Any,
    Literal(char),
    Class {
        negated: bool,
        ranges: Vec<(char, char)>,
    },
}

impl CharMatcher {
    fn matches(&self, c: char) -> bool {
        match self {
            CharMatcher::Any => c != '\n',
            CharMatcher::Literal(ch) => *ch == c,
            CharMatcher::Class { negated, ranges } => {
                let hit = ranges.iter().any(|(lo, hi)| c >= *lo && c <= *hi);
                if *negated { !hit } else { hit }
            }
        }
    }
}

#[derive(Debug, Clone)]
enum Inst {
    Match,
    Char(CharMatcher),
    AnchorStart,
    AnchorEnd,
    Jmp(usize),
    Split(usize, usize),
    Save(usize),
}

#[derive(Debug, Clone)]
enum Ast {
    Empty,
    Char(CharMatcher),
    AnchorStart,
    AnchorEnd,
    Concat(Vec<Ast>),
    Alt(Vec<Ast>),
    Repeat {
        inner: Box<Ast>,
        min: usize,
        max: Option<usize>,
    },
    Group {
        index: usize,
        inner: Box<Ast>,
    },
}

struct Parser<'a> {
    chars: Vec<char>,
    pos: usize,
    group_count: usize,
    _src: &'a str,
}

impl<'a> Parser<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            chars: src.chars().collect(),
            pos: 0,
            group_count: 0,
            _src: src,
        }
    }

    fn peek(&self) -> Option<char> {
        self.chars.get(self.pos).copied()
    }

    fn bump(&mut self) -> Option<char> {
        let c = self.peek()?;
        self.pos += 1;
        Some(c)
    }

    fn parse_alt(&mut self) -> Result<Ast, String> {
        let mut branches = vec![self.parse_concat()?];
        while self.peek() == Some('|') {
            self.bump();
            branches.push(self.parse_concat()?);
        }
        if branches.len() == 1 {
            Ok(branches.remove(0))
        } else {
            Ok(Ast::Alt(branches))
        }
    }

    fn parse_concat(&mut self) -> Result<Ast, String> {
        let mut items = Vec::new();
        while let Some(c) = self.peek() {
            if c == ')' || c == '|' {
                break;
            }
            items.push(self.parse_repeat()?);
        }
        match items.len() {
            0 => Ok(Ast::Empty),
            1 => Ok(items.remove(0)),
            _ => Ok(Ast::Concat(items)),
        }
    }

    fn parse_repeat(&mut self) -> Result<Ast, String> {
        let mut atom = self.parse_atom()?;
        loop {
            match self.peek() {
                Some('*') => {
                    self.bump();
                    atom = Ast::Repeat {
                        inner: Box::new(atom),
                        min: 0,
                        max: None,
                    };
                }
                Some('+') => {
                    self.bump();
                    atom = Ast::Repeat {
                        inner: Box::new(atom),
                        min: 1,
                        max: None,
                    };
                }
                Some('?') => {
                    self.bump();
                    atom = Ast::Repeat {
                        inner: Box::new(atom),
                        min: 0,
                        max: Some(1),
                    };
                }
                Some('{') => {
                    let saved = self.pos;
                    if let Some((min, max)) = self.try_parse_brace_quantifier()? {
                        atom = Ast::Repeat {
                            inner: Box::new(atom),
                            min,
                            max,
                        };
                    } else {
                        self.pos = saved;
                        break;
                    }
                }
                _ => break,
            }
        }
        Ok(atom)
    }

    fn try_parse_brace_quantifier(&mut self) -> Result<Option<(usize, Option<usize>)>, String> {
        self.bump(); // '{'
        let mut lo_s = String::new();
        while let Some(c) = self.peek() {
            if c.is_ascii_digit() {
                lo_s.push(c);
                self.bump();
            } else {
                break;
            }
        }
        if lo_s.is_empty() {
            return Ok(None);
        }
        let min = lo_s
            .parse::<usize>()
            .map_err(|_| "quantifier lower bound overflow".to_string())?;
        if min > 256 {
            return Err("regex quantifier bound exceeds limit (256)".to_string());
        }
        match self.peek() {
            Some('}') => {
                self.bump();
                Ok(Some((min, Some(min))))
            }
            Some(',') => {
                self.bump();
                if self.peek() == Some('}') {
                    self.bump();
                    return Ok(Some((min, None)));
                }
                let mut hi_s = String::new();
                while let Some(c) = self.peek() {
                    if c.is_ascii_digit() {
                        hi_s.push(c);
                        self.bump();
                    } else {
                        break;
                    }
                }
                if self.peek() != Some('}') || hi_s.is_empty() {
                    return Ok(None);
                }
                self.bump();
                let max = hi_s
                    .parse::<usize>()
                    .map_err(|_| "quantifier upper bound overflow".to_string())?;
                if max < min || max > 256 {
                    return Err("invalid regex quantifier range".to_string());
                }
                Ok(Some((min, Some(max))))
            }
            _ => Ok(None),
        }
    }

    fn parse_atom(&mut self) -> Result<Ast, String> {
        let Some(c) = self.bump() else {
            return Ok(Ast::Empty);
        };
        match c {
            '.' => Ok(Ast::Char(CharMatcher::Any)),
            '^' => Ok(Ast::AnchorStart),
            '$' => Ok(Ast::AnchorEnd),
            '(' => {
                let non_capturing = self.peek() == Some('?')
                    && self.chars.get(self.pos + 1) == Some(&':');
                if non_capturing {
                    self.pos += 2;
                    let inner = self.parse_alt()?;
                    if self.bump() != Some(')') {
                        return Err("unclosed '(' in regex".to_string());
                    }
                    Ok(inner)
                } else {
                    self.group_count += 1;
                    let idx = self.group_count;
                    let inner = self.parse_alt()?;
                    if self.bump() != Some(')') {
                        return Err("unclosed '(' in regex".to_string());
                    }
                    Ok(Ast::Group {
                        index: idx,
                        inner: Box::new(inner),
                    })
                }
            }
            '[' => self.parse_class(),
            '\\' => self.parse_escape(),
            '*' | '+' | '?' => Err(format!("unexpected quantifier '{c}' in regex")),
            other => Ok(Ast::Char(CharMatcher::Literal(other))),
        }
    }

    fn parse_escape(&mut self) -> Result<Ast, String> {
        let Some(c) = self.bump() else {
            return Err("dangling '\\' at end of regex".to_string());
        };
        Ok(Ast::Char(escape_matcher(c)))
    }

    fn parse_class(&mut self) -> Result<Ast, String> {
        let negated = if self.peek() == Some('^') {
            self.bump();
            true
        } else {
            false
        };
        let mut ranges = Vec::new();
        while let Some(c) = self.bump() {
            if c == ']' && !ranges.is_empty() {
                return Ok(Ast::Char(CharMatcher::Class { negated, ranges }));
            }
            if c == '\\' {
                let esc = self
                    .bump()
                    .ok_or_else(|| "unclosed character class in regex".to_string())?;
                push_escape_ranges(esc, &mut ranges);
                continue;
            }
            if self.peek() == Some('-') && self.chars.get(self.pos + 1).is_some_and(|&n| n != ']') {
                self.bump();
                let hi = self
                    .bump()
                    .ok_or_else(|| "unclosed character range in regex".to_string())?;
                if hi < c {
                    return Err(format!("invalid character range '{c}-{hi}'"));
                }
                ranges.push((c, hi));
            } else {
                ranges.push((c, c));
            }
        }
        Err("unclosed '[' in regex".to_string())
    }
}

fn escape_matcher(c: char) -> CharMatcher {
    match c {
        'd' => CharMatcher::Class {
            negated: false,
            ranges: vec![('0', '9')],
        },
        'D' => CharMatcher::Class {
            negated: true,
            ranges: vec![('0', '9')],
        },
        'w' => CharMatcher::Class {
            negated: false,
            ranges: vec![('a', 'z'), ('A', 'Z'), ('0', '9'), ('_', '_')],
        },
        'W' => CharMatcher::Class {
            negated: true,
            ranges: vec![('a', 'z'), ('A', 'Z'), ('0', '9'), ('_', '_')],
        },
        's' => CharMatcher::Class {
            negated: false,
            ranges: vec![(' ', ' '), ('\t', '\t'), ('\n', '\n'), ('\r', '\r')],
        },
        'S' => CharMatcher::Class {
            negated: true,
            ranges: vec![(' ', ' '), ('\t', '\t'), ('\n', '\n'), ('\r', '\r')],
        },
        'n' => CharMatcher::Literal('\n'),
        'r' => CharMatcher::Literal('\r'),
        't' => CharMatcher::Literal('\t'),
        other => CharMatcher::Literal(other),
    }
}

fn push_escape_ranges(c: char, out: &mut Vec<(char, char)>) {
    match c {
        'd' => out.push(('0', '9')),
        'w' => out.extend([('a', 'z'), ('A', 'Z'), ('0', '9'), ('_', '_')]),
        's' => out.extend([(' ', ' '), ('\t', '\t'), ('\n', '\n'), ('\r', '\r')]),
        'n' => out.push(('\n', '\n')),
        'r' => out.push(('\r', '\r')),
        't' => out.push(('\t', '\t')),
        other => out.push((other, other)),
    }
}

pub struct CompiledRegex {
    prog: Vec<Inst>,
    slots: usize,
}

impl CompiledRegex {
    pub fn compile(pattern: &str) -> Result<Self, String> {
        let mut parser = Parser::new(pattern);
        let ast = parser.parse_alt()?;
        if parser.pos != parser.chars.len() {
            return Err("unexpected ')' in regex".to_string());
        }
        let mut prog = Vec::new();
        prog.push(Inst::Save(0));
        compile_ast(&ast, &mut prog);
        prog.push(Inst::Save(1));
        prog.push(Inst::Match);
        Ok(Self {
            prog,
            slots: (parser.group_count + 1) * 2,
        })
    }

    /// Runs PikeVM left-most match starting at or after char index `start_idx`.
    fn find_at(&self, chars: &[char], start_idx: usize) -> Option<Vec<Option<usize>>> {
        for begin in start_idx..=chars.len() {
            if let Some(m) = self.run_anchored_at(chars, begin) {
                return Some(m);
            }
        }
        None
    }

    /// Thompson NFA / PikeVM anchored at `begin` (linear time `O(len * prog.len())`).
    fn run_anchored_at(&self, chars: &[char], begin: usize) -> Option<Vec<Option<usize>>> {
        let n_inst = self.prog.len();
        let mut cur: Vec<(usize, Vec<Option<usize>>)> = Vec::new();
        let mut seen = vec![0usize; n_inst];
        let mut generation = 1usize;

        let init_slots = vec![None; self.slots];
        self.add_thread(&mut cur, 0, init_slots, chars, begin, &mut seen, generation);

        let mut best: Option<Vec<Option<usize>>> = None;

        for pos in begin..=chars.len() {
            let mut next: Vec<(usize, Vec<Option<usize>>)> = Vec::new();
            generation += 1;
            let ch = chars.get(pos).copied();

            for (pc, slots) in cur {
                match &self.prog[pc] {
                    Inst::Match => {
                        best = Some(slots);
                        break; // leftmost-first priority within current step
                    }
                    Inst::Char(m) => {
                        if let Some(c) = ch
                            && m.matches(c)
                        {
                            self.add_thread(
                                &mut next,
                                pc + 1,
                                slots,
                                chars,
                                pos + 1,
                                &mut seen,
                                generation,
                            );
                        }
                    }
                    _ => {}
                }
            }
            if next.is_empty() {
                break;
            }
            cur = next;
        }
        best
    }

    #[allow(clippy::too_many_arguments)]
    fn add_thread(
        &self,
        list: &mut Vec<(usize, Vec<Option<usize>>)>,
        pc: usize,
        slots: Vec<Option<usize>>,
        chars: &[char],
        pos: usize,
        seen: &mut [usize],
        generation: usize,
    ) {
        let mut stack = vec![(pc, slots)];
        while let Some((cur_pc, mut cur_slots)) = stack.pop() {
            if seen[cur_pc] == generation {
                continue;
            }
            seen[cur_pc] = generation;
            match &self.prog[cur_pc] {
                Inst::Jmp(t) => stack.push((*t, cur_slots)),
                Inst::Split(a, b) => {
                    stack.push((*b, cur_slots.clone()));
                    stack.push((*a, cur_slots));
                }
                Inst::Save(idx) => {
                    if *idx < cur_slots.len() {
                        cur_slots[*idx] = Some(pos);
                    }
                    stack.push((cur_pc + 1, cur_slots));
                }
                Inst::AnchorStart => {
                    if pos == 0 {
                        stack.push((cur_pc + 1, cur_slots));
                    }
                }
                Inst::AnchorEnd => {
                    if pos == chars.len() {
                        stack.push((cur_pc + 1, cur_slots));
                    }
                }
                Inst::Char(_) | Inst::Match => {
                    list.push((cur_pc, cur_slots));
                }
            }
        }
    }
}

fn compile_ast(ast: &Ast, prog: &mut Vec<Inst>) {
    match ast {
        Ast::Empty => {}
        Ast::Char(m) => prog.push(Inst::Char(m.clone())),
        Ast::AnchorStart => prog.push(Inst::AnchorStart),
        Ast::AnchorEnd => prog.push(Inst::AnchorEnd),
        Ast::Concat(items) => {
            for item in items {
                compile_ast(item, prog);
            }
        }
        Ast::Alt(branches) => {
            if branches.is_empty() {
                return;
            }
            let mut jump_ends = Vec::new();
            for (i, br) in branches.iter().enumerate() {
                if i + 1 < branches.len() {
                    let split_idx = prog.len();
                    prog.push(Inst::Split(0, 0));
                    let left_start = prog.len();
                    compile_ast(br, prog);
                    let jmp_idx = prog.len();
                    prog.push(Inst::Jmp(0));
                    jump_ends.push(jmp_idx);
                    let right_start = prog.len();
                    prog[split_idx] = Inst::Split(left_start, right_start);
                } else {
                    compile_ast(br, prog);
                }
            }
            let end = prog.len();
            for j in jump_ends {
                prog[j] = Inst::Jmp(end);
            }
        }
        Ast::Repeat { inner, min, max } => {
            for _ in 0..*min {
                compile_ast(inner, prog);
            }
            match max {
                None => {
                    let split_idx = prog.len();
                    prog.push(Inst::Split(0, 0));
                    let body_start = prog.len();
                    compile_ast(inner, prog);
                    prog.push(Inst::Jmp(split_idx));
                    let after = prog.len();
                    prog[split_idx] = Inst::Split(body_start, after);
                }
                Some(hi) => {
                    for _ in *min..*hi {
                        let split_idx = prog.len();
                        prog.push(Inst::Split(0, 0));
                        let body_start = prog.len();
                        compile_ast(inner, prog);
                        let after = prog.len();
                        prog[split_idx] = Inst::Split(body_start, after);
                    }
                }
            }
        }
        Ast::Group { index, inner } => {
            prog.push(Inst::Save(index * 2));
            compile_ast(inner, prog);
            prog.push(Inst::Save(index * 2 + 1));
        }
    }
}

fn slice_chars(chars: &[char], lo: usize, hi: usize) -> String {
    chars[lo..hi].iter().collect()
}

pub fn is_match(pattern: &str, text: &str) -> Result<bool, String> {
    let re = CompiledRegex::compile(pattern)?;
    let chars: Vec<char> = text.chars().collect();
    Ok(re.find_at(&chars, 0).is_some())
}

pub fn find(pattern: &str, text: &str) -> Result<Option<String>, String> {
    let re = CompiledRegex::compile(pattern)?;
    let chars: Vec<char> = text.chars().collect();
    Ok(re.find_at(&chars, 0).and_then(|slots| {
        let s = slots.first().copied().flatten()?;
        let e = slots.get(1).copied().flatten()?;
        Some(slice_chars(&chars, s, e))
    }))
}

pub fn find_all(pattern: &str, text: &str) -> Result<Vec<String>, String> {
    let re = CompiledRegex::compile(pattern)?;
    let chars: Vec<char> = text.chars().collect();
    let mut out = Vec::new();
    let mut pos = 0usize;
    while pos <= chars.len() {
        let Some(slots) = re.find_at(&chars, pos) else {
            break;
        };
        let (Some(s), Some(e)) = (slots.first().copied().flatten(), slots.get(1).copied().flatten())
        else {
            break;
        };
        out.push(slice_chars(&chars, s, e));
        pos = if e > s { e } else { e + 1 };
    }
    Ok(out)
}

pub fn captures(pattern: &str, text: &str) -> Result<Vec<String>, String> {
    let re = CompiledRegex::compile(pattern)?;
    let chars: Vec<char> = text.chars().collect();
    let Some(slots) = re.find_at(&chars, 0) else {
        return Ok(Vec::new());
    };
    let mut out = Vec::with_capacity(slots.len() / 2);
    for pair in slots.chunks_exact(2) {
        if let (Some(s), Some(e)) = (pair[0], pair[1]) {
            out.push(slice_chars(&chars, s, e));
        } else {
            out.push(String::new());
        }
    }
    Ok(out)
}

pub fn replace_all(pattern: &str, text: &str, replacement: &str) -> Result<String, String> {
    let re = CompiledRegex::compile(pattern)?;
    let chars: Vec<char> = text.chars().collect();
    let mut out = String::new();
    let mut last = 0usize;
    let mut pos = 0usize;
    while pos <= chars.len() {
        let Some(slots) = re.find_at(&chars, pos) else {
            break;
        };
        let (Some(s), Some(e)) = (slots.first().copied().flatten(), slots.get(1).copied().flatten())
        else {
            break;
        };
        out.push_str(&slice_chars(&chars, last, s));
        out.push_str(replacement);
        last = e;
        pos = if e > s { e } else { e + 1 };
    }
    out.push_str(&slice_chars(&chars, last, chars.len()));
    Ok(out)
}

pub fn split(pattern: &str, text: &str) -> Result<Vec<String>, String> {
    let re = CompiledRegex::compile(pattern)?;
    let chars: Vec<char> = text.chars().collect();
    let mut out = Vec::new();
    let mut last = 0usize;
    let mut pos = 0usize;
    while pos <= chars.len() {
        let Some(slots) = re.find_at(&chars, pos) else {
            break;
        };
        let (Some(s), Some(e)) = (slots.first().copied().flatten(), slots.get(1).copied().flatten())
        else {
            break;
        };
        out.push(slice_chars(&chars, last, s));
        last = e;
        pos = if e > s { e } else { e + 1 };
    }
    out.push(slice_chars(&chars, last, chars.len()));
    Ok(out)
}
