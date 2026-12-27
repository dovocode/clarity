//! Zero-dependency, `#![forbid(unsafe_code)]` Terminal UI (TUI) engine for `clarity:tui` and
//! interactive `clarity learn`.
//!
//! Provides composable widgets (`Panel`, `Column`, `Row`, `Text`, `Heading`, `Badge`, `Progress`,
//! `List`, `Tabs`, `Table`, `Input`, `Divider`, `Spacer`, `KeyHints`), deterministic plain-text
//! rendering for `clarity test` snapshots, full VT100/ANSI color rendering, raw TTY key input via
//! `stty` with RAII terminal restoration, and Elm-style `run_app` / headless `step_app`.

use std::io::{self, IsTerminal, Read, Write};
use std::process::{Command, Stdio};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TuiSize {
    pub width: i64,
    pub height: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TuiKeyEvent {
    pub key: String,
    pub ctrl: bool,
    pub alt: bool,
    pub width: i64,
    pub height: i64,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct TuiNode {
    pub kind: String,
    pub text: String,
    pub title: String,
    pub fg: String,
    pub bg: String,
    pub bold: bool,
    pub border: String,
    pub width: i64,
    pub height: i64,
    pub value: i64,
    pub max: i64,
    pub items: Vec<String>,
    pub headers: Vec<String>,
    pub rows: Vec<Vec<String>>,
    pub selected: i64,
    pub children: Vec<TuiNode>,
}

impl TuiNode {
    pub fn text(content: impl Into<String>) -> Self {
        Self {
            kind: "text".to_string(),
            text: content.into(),
            ..Default::default()
        }
    }

    pub fn styled_text(content: impl Into<String>, fg: impl Into<String>, bold: bool) -> Self {
        Self {
            kind: "text".to_string(),
            text: content.into(),
            fg: fg.into(),
            bold,
            ..Default::default()
        }
    }

    pub fn heading(title: impl Into<String>) -> Self {
        Self {
            kind: "heading".to_string(),
            text: title.into(),
            fg: "cyan".to_string(),
            bold: true,
            ..Default::default()
        }
    }

    pub fn badge(label: impl Into<String>, tone: impl Into<String>) -> Self {
        Self {
            kind: "badge".to_string(),
            text: label.into(),
            fg: tone.into(),
            bold: true,
            ..Default::default()
        }
    }

    pub fn divider() -> Self {
        Self {
            kind: "divider".to_string(),
            ..Default::default()
        }
    }

    pub fn spacer(lines: i64) -> Self {
        Self {
            kind: "spacer".to_string(),
            height: lines.max(1),
            ..Default::default()
        }
    }

    pub fn progress(label: impl Into<String>, value: i64, max: i64) -> Self {
        Self {
            kind: "progress".to_string(),
            text: label.into(),
            value,
            max: max.max(1),
            ..Default::default()
        }
    }

    pub fn list(items: Vec<String>, selected: i64) -> Self {
        Self {
            kind: "list".to_string(),
            items,
            selected,
            ..Default::default()
        }
    }

    pub fn tabs(items: Vec<String>, active: i64) -> Self {
        Self {
            kind: "tabs".to_string(),
            items,
            selected: active,
            ..Default::default()
        }
    }

    pub fn table(headers: Vec<String>, rows: Vec<Vec<String>>) -> Self {
        Self {
            kind: "table".to_string(),
            headers,
            rows,
            ..Default::default()
        }
    }

    pub fn input_box(
        label: impl Into<String>,
        value: impl Into<String>,
        placeholder: impl Into<String>,
        focused: bool,
    ) -> Self {
        Self {
            kind: "input".to_string(),
            title: label.into(),
            text: value.into(),
            fg: placeholder.into(),
            bold: focused,
            ..Default::default()
        }
    }

    pub fn panel(title: impl Into<String>, child: TuiNode) -> Self {
        Self {
            kind: "panel".to_string(),
            title: title.into(),
            border: "rounded".to_string(),
            children: vec![child],
            ..Default::default()
        }
    }

    pub fn column(children: Vec<TuiNode>) -> Self {
        Self {
            kind: "column".to_string(),
            children,
            ..Default::default()
        }
    }

    pub fn row(children: Vec<TuiNode>) -> Self {
        Self {
            kind: "row".to_string(),
            children,
            ..Default::default()
        }
    }

    pub fn key_hints(hints: Vec<String>) -> Self {
        Self {
            kind: "hints".to_string(),
            items: hints,
            ..Default::default()
        }
    }
}

pub fn terminal_size() -> TuiSize {
    if let (Ok(c), Ok(r)) = (std::env::var("COLUMNS"), std::env::var("LINES"))
        && let (Ok(w), Ok(h)) = (c.trim().parse::<i64>(), r.trim().parse::<i64>())
        && w > 0
        && h > 0
    {
        return TuiSize { width: w, height: h };
    }
    #[cfg(unix)]
    {
        if let Ok(out) = Command::new("stty")
            .arg("size")
            .stdin(Stdio::inherit())
            .stderr(Stdio::null())
            .output()
            && out.status.success()
        {
            let text = String::from_utf8_lossy(&out.stdout);
            let mut parts = text.split_whitespace();
            if let (Some(rows), Some(cols)) = (parts.next(), parts.next())
                && let (Ok(h), Ok(w)) = (rows.parse::<i64>(), cols.parse::<i64>())
                && w > 0
                && h > 0
            {
                return TuiSize { width: w, height: h };
            }
        }
    }
    TuiSize {
        width: 80,
        height: 24,
    }
}

pub fn is_interactive() -> bool {
    if std::env::var("CLARITY_TUI_HEADLESS")
        .map(|v| matches!(v.trim(), "1" | "true" | "TRUE" | "yes"))
        .unwrap_or(false)
    {
        return false;
    }
    io::stdin().is_terminal() && io::stdout().is_terminal()
}

pub fn clear_screen() {
    let mut out = io::stdout();
    let _ = write!(out, "\x1b[2J\x1b[H");
    let _ = out.flush();
}

pub fn draw(node: &TuiNode) {
    let sz = terminal_size();
    let frame = render_ansi(node, sz.width, sz.height);
    let mut out = io::stdout();
    if is_interactive() {
        let _ = write!(out, "\x1b[2J\x1b[H{frame}\n");
    } else {
        let _ = writeln!(out, "{frame}");
    }
    let _ = out.flush();
}

fn ansi_fg(name: &str) -> &'static str {
    match name.trim().to_ascii_lowercase().as_str() {
        "black" => "\x1b[30m",
        "red" | "danger" | "error" => "\x1b[31m",
        "green" | "success" | "ok" => "\x1b[32m",
        "yellow" | "warning" | "warn" => "\x1b[33m",
        "blue" | "primary" => "\x1b[34m",
        "magenta" | "purple" => "\x1b[35m",
        "cyan" | "info" => "\x1b[36m",
        "white" => "\x1b[37m",
        "gray" | "grey" | "muted" | "dim" | "neutral" => "\x1b[90m",
        _ => "",
    }
}

fn style_wrap(text: &str, fg: &str, bold: bool, ansi: bool) -> String {
    if !ansi {
        return text.to_string();
    }
    let fg_code = ansi_fg(fg);
    if fg_code.is_empty() && !bold {
        return text.to_string();
    }
    let bold_code = if bold { "\x1b[1m" } else { "" };
    format!("{bold_code}{fg_code}{text}\x1b[0m")
}

fn visible_len(s: &str) -> usize {
    let mut len = 0usize;
    let mut chars = s.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '\x1b' && chars.peek() == Some(&'[') {
            chars.next();
            for nc in chars.by_ref() {
                if ('@'..='~').contains(&nc) {
                    break;
                }
            }
        } else {
            len += 1;
        }
    }
    len
}

fn pad_right_visible(s: &str, width: usize) -> String {
    let vis = visible_len(s);
    if vis >= width {
        s.to_string()
    } else {
        format!("{}{}", s, " ".repeat(width - vis))
    }
}

fn truncate_plain(s: &str, max_w: usize) -> String {
    let count = s.chars().count();
    if count <= max_w {
        return s.to_string();
    }
    if max_w <= 1 {
        return s.chars().take(max_w).collect();
    }
    let mut out: String = s.chars().take(max_w - 1).collect();
    out.push('…');
    out
}

fn wrap_plain(s: &str, max_w: usize) -> Vec<String> {
    if max_w == 0 {
        return vec![String::new()];
    }
    let mut out = Vec::new();
    for raw_line in s.split('\n') {
        if raw_line.is_empty() {
            out.push(String::new());
            continue;
        }
        let mut cur = String::new();
        let mut cur_len = 0usize;
        for word in raw_line.split_whitespace() {
            let wlen = word.chars().count();
            if cur_len == 0 {
                if wlen <= max_w {
                    cur.push_str(word);
                    cur_len = wlen;
                } else {
                    let mut rem = word;
                    while !rem.is_empty() {
                        let chunk: String = rem.chars().take(max_w).collect();
                        let bytes = chunk.len();
                        out.push(chunk);
                        rem = &rem[bytes..];
                    }
                }
            } else if cur_len + 1 + wlen <= max_w {
                cur.push(' ');
                cur.push_str(word);
                cur_len += 1 + wlen;
            } else {
                out.push(cur);
                cur = word.to_string();
                cur_len = wlen;
            }
        }
        if !cur.is_empty() {
            out.push(cur);
        }
    }
    if out.is_empty() {
        out.push(String::new());
    }
    out
}

fn render_lines(node: &TuiNode, width: usize, ansi: bool) -> Vec<String> {
    let w = width.max(12);
    match node.kind.as_str() {
        "text" => wrap_plain(&node.text, w)
            .into_iter()
            .map(|line| style_wrap(&line, &node.fg, node.bold, ansi))
            .collect(),
        "heading" => {
            let title = truncate_plain(&node.text, w);
            let underline = "─".repeat(title.chars().count().min(w));
            vec![
                style_wrap(&title, "cyan", true, ansi),
                style_wrap(&underline, "gray", false, ansi),
            ]
        }
        "badge" => {
            let tag = format!("[ {} ]", node.text);
            let tone = if node.fg.is_empty() {
                "info"
            } else {
                &node.fg
            };
            vec![style_wrap(&tag, tone, true, ansi)]
        }
        "divider" => {
            let line = "─".repeat(w);
            vec![style_wrap(&line, "gray", false, ansi)]
        }
        "spacer" => vec![String::new(); node.height.clamp(1, 16) as usize],
        "progress" => {
            let max = node.max.max(1);
            let val = node.value.clamp(0, max);
            let pct = (val * 100) / max;
            let prefix = if node.text.is_empty() {
                String::new()
            } else {
                format!("{} ", node.text)
            };
            let suffix = format!(" {:>3}% ({}/{})", pct, val, max);
            let bar_w = w
                .saturating_sub(prefix.chars().count() + suffix.chars().count() + 2)
                .clamp(6, 40);
            let filled = ((val as usize) * bar_w) / (max as usize);
            let empty = bar_w.saturating_sub(filled);
            let bar_filled = style_wrap(&"█".repeat(filled), "green", false, ansi);
            let bar_empty = style_wrap(&"░".repeat(empty), "gray", false, ansi);
            vec![format!("{prefix}[{bar_filled}{bar_empty}]{suffix}")]
        }
        "list" => {
            if node.items.is_empty() {
                return vec![style_wrap("(empty)", "gray", false, ansi)];
            }
            node.items
                .iter()
                .enumerate()
                .map(|(idx, item)| {
                    let is_sel = idx as i64 == node.selected;
                    let prefix = if is_sel { "▸ " } else { "  " };
                    let text = truncate_plain(item, w.saturating_sub(2));
                    let line = format!("{prefix}{text}");
                    if is_sel {
                        style_wrap(&line, "cyan", true, ansi)
                    } else {
                        line
                    }
                })
                .collect()
        }
        "tabs" => {
            let parts: Vec<String> = node
                .items
                .iter()
                .enumerate()
                .map(|(idx, item)| {
                    if idx as i64 == node.selected {
                        style_wrap(&format!("[ {item} ]"), "cyan", true, ansi)
                    } else {
                        style_wrap(&format!("  {item}  "), "gray", false, ansi)
                    }
                })
                .collect();
            vec![parts.join(" ")]
        }
        "table" => {
            let col_count = node
                .headers
                .len()
                .max(node.rows.iter().map(Vec::len).max().unwrap_or(0));
            if col_count == 0 {
                return vec![style_wrap("(empty table)", "gray", false, ansi)];
            }
            let mut widths = vec![1usize; col_count];
            for (i, h) in node.headers.iter().enumerate() {
                widths[i] = widths[i].max(h.chars().count());
            }
            for row in &node.rows {
                for (i, cell) in row.iter().enumerate() {
                    if i < col_count {
                        widths[i] = widths[i].max(cell.chars().count());
                    }
                }
            }
            let sep_overhead = 3 * col_count.saturating_sub(1);
            let avail = w.saturating_sub(sep_overhead).max(col_count);
            let total: usize = widths.iter().sum();
            if total > avail {
                let per_col = (avail / col_count).max(3);
                for cw in &mut widths {
                    *cw = (*cw).min(per_col);
                }
            }
            let mut out = Vec::new();
            if !node.headers.is_empty() {
                let hdr = (0..col_count)
                    .map(|i| {
                        let cell = node.headers.get(i).map(String::as_str).unwrap_or("");
                        let cut = truncate_plain(cell, widths[i]);
                        pad_right_visible(&cut, widths[i])
                    })
                    .collect::<Vec<_>>()
                    .join(" │ ");
                out.push(style_wrap(&hdr, "cyan", true, ansi));
                let rule = widths
                    .iter()
                    .map(|cw| "─".repeat(*cw))
                    .collect::<Vec<_>>()
                    .join("─┼─");
                out.push(style_wrap(&rule, "gray", false, ansi));
            }
            for row in &node.rows {
                let line = (0..col_count)
                    .map(|i| {
                        let cell = row.get(i).map(String::as_str).unwrap_or("");
                        let cut = truncate_plain(cell, widths[i]);
                        pad_right_visible(&cut, widths[i])
                    })
                    .collect::<Vec<_>>()
                    .join(" │ ");
                out.push(line);
            }
            out
        }
        "input" => {
            let label = if node.title.is_empty() {
                String::new()
            } else {
                format!("{}: ", node.title)
            };
            let inner = if node.text.is_empty() {
                style_wrap(&node.fg, "gray", false, ansi)
            } else if node.bold {
                format!("{}▏", node.text)
            } else {
                node.text.clone()
            };
            let border_tone = if node.bold { "cyan" } else { "gray" };
            let box_w = w.saturating_sub(label.chars().count() + 2).max(8);
            let padded = pad_right_visible(&inner, box_w);
            let left = style_wrap("[", border_tone, node.bold, ansi);
            let right = style_wrap("]", border_tone, node.bold, ansi);
            vec![format!("{label}{left}{padded}{right}")]
        }
        "panel" => {
            let inner_w = w.saturating_sub(4).max(8);
            let mut body_lines = Vec::new();
            for child in &node.children {
                body_lines.extend(render_lines(child, inner_w, ansi));
            }
            if body_lines.is_empty() {
                body_lines.push(String::new());
            }
            let title_text = if node.title.is_empty() {
                String::new()
            } else {
                format!(" {} ", truncate_plain(&node.title, inner_w))
            };
            let title_len = title_text.chars().count();
            let dash_right = (inner_w + 2).saturating_sub(title_len + 1);
            let top = if title_text.is_empty() {
                format!("╭{}╮", "─".repeat(inner_w + 2))
            } else {
                format!(
                    "╭─{}{}╮",
                    style_wrap(&title_text, "cyan", true, ansi),
                    "─".repeat(dash_right)
                )
            };
            let bottom = format!("╰{}╯", "─".repeat(inner_w + 2));
            let mut out = Vec::with_capacity(body_lines.len() + 2);
            out.push(top);
            for line in body_lines {
                out.push(format!("│ {} │", pad_right_visible(&line, inner_w)));
            }
            out.push(bottom);
            out
        }
        "column" => {
            let mut out = Vec::new();
            for child in &node.children {
                out.extend(render_lines(child, w, ansi));
            }
            out
        }
        "row" => {
            if node.children.is_empty() {
                return Vec::new();
            }
            let n = node.children.len();
            let gap = 2usize;
            let total_gap = gap * n.saturating_sub(1);
            let col_w = w.saturating_sub(total_gap).max(n * 6) / n;
            let rendered: Vec<Vec<String>> = node
                .children
                .iter()
                .map(|c| render_lines(c, col_w, ansi))
                .collect();
            let max_h = rendered.iter().map(Vec::len).max().unwrap_or(0);
            let mut out = Vec::with_capacity(max_h);
            for r in 0..max_h {
                let mut row_line = String::new();
                for (ci, col) in rendered.iter().enumerate() {
                    if ci > 0 {
                        row_line.push_str("  ");
                    }
                    let cell = col.get(r).map(String::as_str).unwrap_or("");
                    row_line.push_str(&pad_right_visible(cell, col_w));
                }
                out.push(row_line.trim_end().to_string());
            }
            out
        }
        "hints" => {
            let line = node.items.join("  ·  ");
            vec![style_wrap(&truncate_plain(&line, w), "gray", false, ansi)]
        }
        _ => vec![node.text.clone()],
    }
}

pub fn render_text(node: &TuiNode, width: i64, height: i64) -> String {
    let w = width.clamp(12, 400) as usize;
    let h = height.clamp(1, 500) as usize;
    let mut lines = render_lines(node, w, false);
    if lines.len() > h {
        lines.truncate(h);
    }
    lines.join("\n")
}

pub fn render_ansi(node: &TuiNode, width: i64, height: i64) -> String {
    let w = width.clamp(12, 400) as usize;
    let h = height.clamp(1, 500) as usize;
    let mut lines = render_lines(node, w, true);
    if lines.len() > h {
        lines.truncate(h);
    }
    lines.join("\n")
}

struct RawModeGuard {
    saved_stty: Option<String>,
}

impl RawModeGuard {
    fn enter() -> Self {
        #[cfg(unix)]
        {
            if !is_interactive() {
                return Self { saved_stty: None };
            }
            let saved = Command::new("stty")
                .arg("-g")
                .stdin(Stdio::inherit())
                .stderr(Stdio::null())
                .output()
                .ok()
                .filter(|o| o.status.success())
                .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string());
            if saved.is_some() {
                let _ = Command::new("stty")
                    .args(["raw", "-echo", "min", "1", "time", "0"])
                    .stdin(Stdio::inherit())
                    .stderr(Stdio::null())
                    .status();
            }
            Self { saved_stty: saved }
        }
        #[cfg(not(unix))]
        {
            Self { saved_stty: None }
        }
    }
}

impl Drop for RawModeGuard {
    fn drop(&mut self) {
        #[cfg(unix)]
        if let Some(ref saved) = self.saved_stty {
            let _ = Command::new("stty")
                .arg(saved)
                .stdin(Stdio::inherit())
                .stderr(Stdio::null())
                .status();
        }
    }
}

pub fn read_key() -> TuiKeyEvent {
    let sz = terminal_size();
    if !is_interactive() {
        let mut line = String::new();
        let n = io::stdin().read_line(&mut line).unwrap_or(0);
        if n == 0 {
            return TuiKeyEvent {
                key: "Eof".to_string(),
                ctrl: false,
                alt: false,
                width: sz.width,
                height: sz.height,
            };
        }
        let trimmed = line.trim_end_matches(['\r', '\n']);
        let key = if trimmed.is_empty() {
            "Enter".to_string()
        } else {
            trimmed.to_string()
        };
        return TuiKeyEvent {
            key,
            ctrl: false,
            alt: false,
            width: sz.width,
            height: sz.height,
        };
    }

    let _guard = RawModeGuard::enter();
    let mut stdin = io::stdin().lock();
    let mut b = [0u8; 1];
    if stdin.read(&mut b).unwrap_or(0) == 0 {
        return TuiKeyEvent {
            key: "Eof".to_string(),
            ctrl: false,
            alt: false,
            width: sz.width,
            height: sz.height,
        };
    }
    match b[0] {
        3 => TuiKeyEvent {
            key: "c".to_string(),
            ctrl: true,
            alt: false,
            width: sz.width,
            height: sz.height,
        },
        4 => TuiKeyEvent {
            key: "d".to_string(),
            ctrl: true,
            alt: false,
            width: sz.width,
            height: sz.height,
        },
        9 => TuiKeyEvent {
            key: "Tab".to_string(),
            ctrl: false,
            alt: false,
            width: sz.width,
            height: sz.height,
        },
        10 | 13 => TuiKeyEvent {
            key: "Enter".to_string(),
            ctrl: false,
            alt: false,
            width: sz.width,
            height: sz.height,
        },
        8 | 127 => TuiKeyEvent {
            key: "Backspace".to_string(),
            ctrl: false,
            alt: false,
            width: sz.width,
            height: sz.height,
        },
        27 => {
            let mut seq = [0u8; 2];
            if stdin.read(&mut seq[0..1]).unwrap_or(0) == 1 && seq[0] == b'[' {
                if stdin.read(&mut seq[1..2]).unwrap_or(0) == 1 {
                    let key = match seq[1] {
                        b'A' => "Up",
                        b'B' => "Down",
                        b'C' => "Right",
                        b'D' => "Left",
                        b'H' => "Home",
                        b'F' => "End",
                        _ => "Esc",
                    };
                    return TuiKeyEvent {
                        key: key.to_string(),
                        ctrl: false,
                        alt: false,
                        width: sz.width,
                        height: sz.height,
                    };
                }
            }
            TuiKeyEvent {
                key: "Esc".to_string(),
                ctrl: false,
                alt: false,
                width: sz.width,
                height: sz.height,
            }
        }
        byte if byte < 32 => TuiKeyEvent {
            key: ((byte + b'a' - 1) as char).to_string(),
            ctrl: true,
            alt: false,
            width: sz.width,
            height: sz.height,
        },
        byte => TuiKeyEvent {
            key: (byte as char).to_string(),
            ctrl: false,
            alt: false,
            width: sz.width,
            height: sz.height,
        },
    }
}

/// Runs an Elm-style interactive TUI event loop with a shared mutable context.
pub fn run_app_ctx<C, S, V, U>(
    ctx: &mut C,
    mut state: S,
    mut view: V,
    mut update: U,
) -> Result<(), String>
where
    V: FnMut(&mut C, &S) -> Result<TuiNode, String>,
    U: FnMut(&mut C, S, TuiKeyEvent) -> Result<Option<S>, String>,
{
    let interactive = is_interactive();
    if interactive {
        let mut out = io::stdout();
        let _ = write!(out, "\x1b[?1049h\x1b[?25l");
        let _ = out.flush();
    }
    let result = loop {
        let node = match view(ctx, &state) {
            Ok(n) => n,
            Err(e) => break Err(e),
        };
        draw(&node);
        if !interactive {
            break Ok(());
        }
        let ev = read_key();
        if (ev.ctrl && ev.key == "c") || ev.key == "Eof" {
            break Ok(());
        }
        match update(ctx, state, ev) {
            Ok(Some(next)) => state = next,
            Ok(None) => break Ok(()),
            Err(e) => break Err(e),
        }
    };
    if interactive {
        let mut out = io::stdout();
        let _ = write!(out, "\x1b[?25h\x1b[?1049l");
        let _ = out.flush();
    }
    result
}

/// Runs an Elm-style interactive TUI event loop until `update` returns `None` or Ctrl+C / EOF.
pub fn run_app<S, V, U>(state: S, mut view: V, mut update: U) -> Result<(), String>
where
    V: FnMut(&S) -> Result<TuiNode, String>,
    U: FnMut(S, TuiKeyEvent) -> Result<Option<S>, String>,
{
    run_app_ctx(&mut (), state, |_, s| view(s), |_, s, ev| update(s, ev))
}

/// Deterministic headless TUI simulation with a shared mutable context.
pub fn step_app_ctx<C, S: Clone, V, U>(
    ctx: &mut C,
    mut state: S,
    events: Vec<TuiKeyEvent>,
    mut view: V,
    mut update: U,
) -> Result<TuiNode, String>
where
    V: FnMut(&mut C, &S) -> Result<TuiNode, String>,
    U: FnMut(&mut C, S, TuiKeyEvent) -> Result<Option<S>, String>,
{
    for ev in events {
        match update(ctx, state.clone(), ev)? {
            Some(next) => state = next,
            None => return view(ctx, &state),
        }
    }
    view(ctx, &state)
}

/// Deterministic headless TUI simulation for `clarity test`.
pub fn step_app<S: Clone, V, U>(
    state: S,
    events: Vec<TuiKeyEvent>,
    mut view: V,
    mut update: U,
) -> Result<TuiNode, String>
where
    V: FnMut(&S) -> Result<TuiNode, String>,
    U: FnMut(S, TuiKeyEvent) -> Result<Option<S>, String>,
{
    step_app_ctx(
        &mut (),
        state,
        events,
        |_, s| view(s),
        |_, s, ev| update(s, ev),
    )
}
