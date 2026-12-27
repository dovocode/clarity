//! Zero-dependency, `#![forbid(unsafe_code)]` Multi-Backend GUI Engine for `clarity:gui`.
//!
//! Supports:
//! - **Native OS GUI bindings (`backend: "native"`, default)**:
//!   - Linux: native GTK3 (`gi.repository.Gtk 3.0`) with native Tk (`tkinter`) fallback.
//!   - macOS: native Cocoa/AppKit (`osascript -l JavaScript`, `ObjC.import('Cocoa')`).
//!   - Windows: native WinForms (`powershell` `System.Windows.Forms`).
//! - **Opt-in Chromium app-window (`backend: "chromium"`)**:
//!   - Local loopback HTTP + SSE reactive server opening Chromium/Chrome/Edge/Brave in frameless
//!     `--app=` desktop window mode with an isolated temp profile.
//! - **Opt-in Electron shell (`backend: "electron"`)**:
//!   - Launches installed Electron (`BrowserWindow` with `contextIsolation: true`) pointed at the
//!     same local loopback reactive server.
//! - **Opt-in Local Web (`backend: "web"`)** and **Headless (`backend: "headless"`)** modes.
//! - Deterministic `render_tree`, `render_html`, and `step_app` for `clarity test`.

use std::fmt::Write as _;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpListener;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::{Arc, Mutex};
use std::time::{SystemTime, UNIX_EPOCH};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GuiOptions {
    pub title: String,
    pub width: i64,
    pub height: i64,
    pub backend: String,
    pub theme: String,
    pub port: i64,
}

impl GuiOptions {
    pub fn default_native(title: impl Into<String>) -> Self {
        Self {
            title: title.into(),
            width: 960,
            height: 640,
            backend: "native".to_string(),
            theme: "system".to_string(),
            port: 0,
        }
    }

    pub fn chromium(title: impl Into<String>, width: i64, height: i64) -> Self {
        Self {
            title: title.into(),
            width: width.max(320),
            height: height.max(240),
            backend: "chromium".to_string(),
            theme: "system".to_string(),
            port: 0,
        }
    }

    pub fn electron(title: impl Into<String>, width: i64, height: i64) -> Self {
        Self {
            title: title.into(),
            width: width.max(320),
            height: height.max(240),
            backend: "electron".to_string(),
            theme: "system".to_string(),
            port: 0,
        }
    }

    pub fn web(title: impl Into<String>, port: i64) -> Self {
        Self {
            title: title.into(),
            width: 960,
            height: 640,
            backend: "web".to_string(),
            theme: "system".to_string(),
            port: port.max(0),
        }
    }

    pub fn headless(title: impl Into<String>) -> Self {
        Self {
            title: title.into(),
            width: 960,
            height: 640,
            backend: "headless".to_string(),
            theme: "system".to_string(),
            port: 0,
        }
    }

    pub fn gpu(title: impl Into<String>, width: i64, height: i64) -> Self {
        Self {
            title: title.into(),
            width: width.max(320),
            height: height.max(240),
            backend: "gpu".to_string(),
            theme: "dark".to_string(),
            port: 0,
        }
    }
}

/// Critically-damped / under-damped spring integrator step for GPU & native UI animations.
pub fn spring_step(
    value: f64,
    target: f64,
    velocity: f64,
    stiffness: f64,
    damping: f64,
    dt: f64,
) -> f64 {
    let dt = dt.clamp(0.0, 0.1);
    let accel = (target - value) * stiffness - velocity * damping;
    let next_vel = velocity + accel * dt;
    value + next_vel * dt
}

/// Standard UI easing curves (`linear`, `easeIn`, `easeOut`, `easeInOut`, `bounce`).
pub fn easing(kind: &str, t: f64) -> f64 {
    let x = t.clamp(0.0, 1.0);
    match kind {
        "easeIn" | "ease-in" | "easeInCubic" | "ease-in-cubic" => x * x * x,
        "easeOut" | "ease-out" | "easeOutCubic" | "ease-out-cubic" => 1.0 - (1.0 - x).powi(3),
        "easeInOut" | "ease-in-out" | "easeInOutCubic" | "ease-in-out-cubic" => {
            if x < 0.5 {
                4.0 * x * x * x
            } else {
                1.0 - (-2.0 * x + 2.0).powi(3) / 2.0
            }
        }
        "bounce" => {
            let n1 = 7.5625;
            let d1 = 2.75;
            if x < 1.0 / d1 {
                n1 * x * x
            } else if x < 2.0 / d1 {
                let u = x - 1.5 / d1;
                n1 * u * u + 0.75
            } else if x < 2.5 / d1 {
                let u = x - 2.25 / d1;
                n1 * u * u + 0.9375
            } else {
                let u = x - 2.625 / d1;
                n1 * u * u + 0.984375
            }
        }
        _ => x,
    }
}

/// Renders a declarative `GuiNode` tree onto a pure-Rust RGBA framebuffer and returns
/// a base64-encoded spec-compliant PNG image for headless visual verification.
pub fn render_png(node: &GuiNode, width: i64, height: i64) -> String {
    let w = width.clamp(64, 1920) as usize;
    let h = height.clamp(64, 1080) as usize;
    let mut canvas = crate::std_pkgs::media::RgbaCanvas::new(w, h, "#0f172a");
    let mut y = 16i64;
    rasterize_gui_node(node, &mut canvas, 16, &mut y, (w as i64) - 32);
    crate::std_pkgs::base64_encode(&canvas.encode_png())
}

fn rasterize_gui_node(
    node: &GuiNode,
    canvas: &mut crate::std_pkgs::media::RgbaCanvas,
    x: i64,
    y: &mut i64,
    avail_w: i64,
) {
    match node.kind.as_str() {
        "window" => {
            canvas.fill_rect(0, 0, canvas.width as i64, 32, "#1e293b");
            if !node.label.is_empty() {
                canvas.draw_text(14, 10, &node.label, "#f8fafc", 1);
            }
            *y = 44;
            for c in &node.children {
                rasterize_gui_node(c, canvas, x, y, avail_w);
            }
        }
        "column" => {
            for c in &node.children {
                rasterize_gui_node(c, canvas, x, y, avail_w);
            }
        }
        "row" => {
            let count = node.children.len().max(1) as i64;
            let col_w = ((avail_w - (count - 1) * 10) / count).max(40);
            let row_start = *y;
            let mut max_y = row_start;
            for (i, c) in node.children.iter().enumerate() {
                let mut cy = row_start;
                rasterize_gui_node(c, canvas, x + (i as i64) * (col_w + 10), &mut cy, col_w);
                if cy > max_y {
                    max_y = cy;
                }
            }
            *y = max_y + 6;
        }
        "card" => {
            let start_y = *y;
            let est_h = (28 + node.children.len() as i64 * 26).min(canvas.height as i64 - start_y - 8).max(32);
            canvas.fill_rect(x, start_y, avail_w, est_h, "#1e293b");
            canvas.stroke_rect(x, start_y, avail_w, est_h, "#334155");
            let mut inner_y = start_y + 10;
            if !node.label.is_empty() {
                canvas.draw_text(x + 10, inner_y, &node.label, "#38bdf8", 1);
                inner_y += 16;
            }
            for c in &node.children {
                rasterize_gui_node(c, canvas, x + 10, &mut inner_y, avail_w - 20);
            }
            *y = inner_y.max(start_y + est_h) + 8;
        }
        "heading" => {
            canvas.draw_text(x, *y, &node.text, "#f8fafc", 2);
            *y += 22;
        }
        "text" => {
            canvas.draw_text(x, *y, &node.text, "#cbd5e1", 1);
            *y += 14;
        }
        "badge" => {
            let fill = match node.tone.as_str() {
                "success" => "#166534",
                "warning" => "#854d0e",
                "danger" => "#991b1b",
                _ => "#1d4ed8",
            };
            let bw = ((node.label.len() as i64) * 6 + 14).min(avail_w);
            canvas.fill_rect(x, *y, bw, 16, fill);
            canvas.draw_text(x + 7, *y + 4, &node.label, "#ffffff", 1);
            *y += 22;
        }
        "button" => {
            let fill = match node.tone.as_str() {
                "danger" => "#dc2626",
                "secondary" => "#334155",
                _ => "#2563eb",
            };
            let bw = ((node.label.len() as i64) * 6 + 20).min(avail_w);
            canvas.fill_rect(x, *y, bw, 22, fill);
            canvas.draw_text(x + 10, *y + 7, &node.label, "#ffffff", 1);
            *y += 28;
        }
        "progress" => {
            canvas.draw_text(x, *y, &node.label, "#cbd5e1", 1);
            *y += 12;
            canvas.fill_rect(x, *y, avail_w, 10, "#334155");
            let max_v = node.max.max(1);
            let fill_w = (avail_w * node.num_value.clamp(0, max_v)) / max_v;
            canvas.fill_rect(x, *y, fill_w, 10, "#38bdf8");
            *y += 18;
        }
        "canvas" => {
            let cw = node.num_value.clamp(16, avail_w);
            let ch = node.max.clamp(16, 480);
            canvas.fill_rect(x, *y, cw, ch, "#020617");
            canvas.stroke_rect(x, *y, cw, ch, "#38bdf8");
            for cmd in &node.items {
                let parts: Vec<&str> = cmd.split_whitespace().collect();
                match parts.first().copied() {
                    Some("rect") if parts.len() >= 6 => {
                        let rx = parts[1].parse::<i64>().unwrap_or(0);
                        let ry = parts[2].parse::<i64>().unwrap_or(0);
                        let rw = parts[3].parse::<i64>().unwrap_or(10);
                        let rh = parts[4].parse::<i64>().unwrap_or(10);
                        canvas.fill_rect(x + rx, *y + ry, rw, rh, parts[5]);
                    }
                    Some("circle") if parts.len() >= 5 => {
                        let cx = parts[1].parse::<i64>().unwrap_or(0);
                        let cy = parts[2].parse::<i64>().unwrap_or(0);
                        let cr = parts[3].parse::<i64>().unwrap_or(5);
                        canvas.fill_circle(x + cx, *y + cy, cr, parts[4]);
                    }
                    Some("line") if parts.len() >= 6 => {
                        let x0 = parts[1].parse::<i64>().unwrap_or(0);
                        let y0 = parts[2].parse::<i64>().unwrap_or(0);
                        let x1 = parts[3].parse::<i64>().unwrap_or(10);
                        let y1 = parts[4].parse::<i64>().unwrap_or(10);
                        canvas.draw_line(x + x0, *y + y0, x + x1, *y + y1, parts[5]);
                    }
                    Some("text") if parts.len() >= 5 => {
                        let tx = parts[1].parse::<i64>().unwrap_or(0);
                        let ty = parts[2].parse::<i64>().unwrap_or(0);
                        let color = parts.last().copied().unwrap_or("#f8fafc");
                        let txt = parts[3..parts.len() - 1].join(" ");
                        canvas.draw_text(x + tx, *y + ty, &txt, color, 1);
                    }
                    _ => {}
                }
            }
            *y += ch + 10;
        }
        "divider" => {
            canvas.fill_rect(x, *y + 2, avail_w, 1, "#334155");
            *y += 8;
        }
        "spacer" => {
            *y += node.num_value.clamp(4, 120);
        }
        _ => {
            if !node.label.is_empty() {
                canvas.draw_text(x, *y, &node.label, "#e2e8f0", 1);
                *y += 14;
            }
            for c in &node.children {
                rasterize_gui_node(c, canvas, x, y, avail_w);
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GuiEvent {
    pub kind: String,
    pub action_id: String,
    pub value: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GuiBackendInfo {
    pub active: String,
    pub native_available: bool,
    pub native_toolkit: String,
    pub chromium_available: bool,
    pub chromium_path: String,
    pub electron_available: bool,
    pub electron_path: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct GuiNode {
    pub kind: String,
    pub id: String,
    pub text: String,
    pub label: String,
    pub value: String,
    pub placeholder: String,
    pub tone: String,
    pub checked: bool,
    pub num_value: i64,
    pub min: i64,
    pub max: i64,
    pub items: Vec<String>,
    pub headers: Vec<String>,
    pub rows: Vec<Vec<String>>,
    pub selected: i64,
    pub open: bool,
    pub children: Vec<GuiNode>,
}

fn find_executable(candidates: &[&str]) -> Option<String> {
    for cand in candidates {
        let p = Path::new(cand);
        if p.is_absolute() && p.is_file() {
            return Some(cand.to_string());
        }
        if let Some(paths) = std::env::var_os("PATH") {
            for dir in std::env::split_paths(&paths) {
                let full = dir.join(cand);
                if full.is_file() {
                    return Some(full.to_string_lossy().into_owned());
                }
            }
        }
    }
    None
}

fn python_has_module(python: &str, check_code: &str) -> bool {
    Command::new(python)
        .args(["-c", check_code])
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|s| s.success())
}

fn detect_linux_native_toolkit() -> Option<(String, String)> {
    let pythons = ["/usr/bin/python3", "python3"];
    for py in pythons {
        if find_executable(&[py]).is_some()
            && python_has_module(
                py,
                "import gi; gi.require_version('Gtk', '3.0'); from gi.repository import Gtk",
            )
        {
            return Some(("gtk3".to_string(), py.to_string()));
        }
    }
    for py in pythons {
        if find_executable(&[py]).is_some() && python_has_module(py, "import tkinter") {
            return Some(("tk".to_string(), py.to_string()));
        }
    }
    None
}

pub fn detect_backends() -> GuiBackendInfo {
    let (native_available, native_toolkit) = if cfg!(target_os = "macos") {
        let has_osa = find_executable(&["/usr/bin/osascript", "osascript"]).is_some();
        (
            has_osa,
            if has_osa {
                "cocoa-appkit".to_string()
            } else {
                String::new()
            },
        )
    } else if cfg!(target_os = "windows") {
        let has_ps = find_executable(&["powershell.exe", "pwsh.exe", "powershell"]).is_some();
        (
            has_ps,
            if has_ps {
                "winforms".to_string()
            } else {
                String::new()
            },
        )
    } else {
        match detect_linux_native_toolkit() {
            Some((tk, _)) => (true, tk),
            None => (false, String::new()),
        }
    };

    let chromium_path = std::env::var("CLARITY_CHROMIUM_BIN")
        .ok()
        .filter(|s| !s.trim().is_empty())
        .or_else(|| {
            find_executable(&[
                "google-chrome",
                "chromium",
                "chromium-browser",
                "brave-browser",
                "microsoft-edge",
                "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
                "/Applications/Chromium.app/Contents/MacOS/Chromium",
                "/Applications/Brave Browser.app/Contents/MacOS/Brave Browser",
                "/Applications/Microsoft Edge.app/Contents/MacOS/Microsoft Edge",
            ])
        })
        .unwrap_or_default();

    let electron_path = std::env::var("CLARITY_ELECTRON_BIN")
        .ok()
        .filter(|s| !s.trim().is_empty())
        .or_else(|| find_executable(&["electron", "electron.cmd"]))
        .unwrap_or_default();

    let active = if native_available {
        "native".to_string()
    } else if !chromium_path.is_empty() {
        "chromium".to_string()
    } else {
        "headless".to_string()
    };

    GuiBackendInfo {
        active,
        native_available,
        native_toolkit,
        chromium_available: !chromium_path.is_empty(),
        chromium_path,
        electron_available: !electron_path.is_empty(),
        electron_path,
    }
}

fn escape_html(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#39;"),
            _ => out.push(ch),
        }
    }
    out
}

fn escape_json(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Serializes a `GuiNode` tree into JSON (zero dependencies) for native OS / Chromium / Electron bridges.
pub fn node_to_json(node: &GuiNode) -> String {
    let mut out = String::with_capacity(256);
    write_node_json(node, &mut out);
    out
}

fn write_node_json(node: &GuiNode, out: &mut String) {
    out.push('{');
    let _ = write!(
        out,
        "\"kind\":{},\"id\":{},\"text\":{},\"label\":{},\"value\":{},\"placeholder\":{},\"tone\":{},\"checked\":{},\"numValue\":{},\"min\":{},\"max\":{},\"selected\":{},\"open\":{},\"items\":[",
        escape_json(&node.kind),
        escape_json(&node.id),
        escape_json(&node.text),
        escape_json(&node.label),
        escape_json(&node.value),
        escape_json(&node.placeholder),
        escape_json(&node.tone),
        node.checked,
        node.num_value,
        node.min,
        node.max,
        node.selected,
        node.open,
    );
    for (i, item) in node.items.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(&escape_json(item));
    }
    out.push_str("],\"headers\":[");
    for (i, h) in node.headers.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(&escape_json(h));
    }
    out.push_str("],\"rows\":[");
    for (i, r) in node.rows.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push('[');
        for (j, cell) in r.iter().enumerate() {
            if j > 0 {
                out.push(',');
            }
            out.push_str(&escape_json(cell));
        }
        out.push(']');
    }
    out.push_str("],\"children\":[");
    for (i, c) in node.children.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        write_node_json(c, out);
    }
    out.push_str("]}");
}

/// Deterministic human-readable accessibility/widget tree for `clarity test` assertions.
pub fn render_tree(node: &GuiNode) -> String {
    let mut out = String::new();
    render_tree_rec(node, 0, &mut out);
    out.trim_end().to_string()
}

fn render_tree_rec(node: &GuiNode, depth: usize, out: &mut String) {
    let indent = "  ".repeat(depth);
    match node.kind.as_str() {
        "window" => {
            let _ = writeln!(out, "{indent}Window \"{}\"", node.label);
        }
        "column" => {
            let _ = writeln!(out, "{indent}Column");
        }
        "row" => {
            let _ = writeln!(out, "{indent}Row");
        }
        "card" => {
            let _ = writeln!(out, "{indent}Card \"{}\"", node.label);
        }
        "heading" => {
            let _ = writeln!(out, "{indent}Heading \"{}\"", node.text);
        }
        "text" => {
            let _ = writeln!(out, "{indent}Text \"{}\"", node.text);
        }
        "badge" => {
            let _ = writeln!(out, "{indent}Badge[{}] \"{}\"", node.tone, node.label);
        }
        "divider" => {
            let _ = writeln!(out, "{indent}Divider");
        }
        "spacer" => {
            let _ = writeln!(out, "{indent}Spacer({}px)", node.num_value);
        }
        "button" => {
            let _ = writeln!(
                out,
                "{indent}Button#{}(tone={}) \"{}\"",
                node.id, node.tone, node.label
            );
        }
        "input" => {
            let _ = writeln!(
                out,
                "{indent}Input#{} \"{}\" value=\"{}\"",
                node.id, node.label, node.value
            );
        }
        "checkbox" => {
            let _ = writeln!(
                out,
                "{indent}Checkbox#{} \"{}\" checked={}",
                node.id, node.label, node.checked
            );
        }
        "select" => {
            let cur = node
                .items
                .get(node.selected.max(0) as usize)
                .map(String::as_str)
                .unwrap_or("");
            let _ = writeln!(
                out,
                "{indent}Select#{} \"{}\" selected=\"{}\"",
                node.id, node.label, cur
            );
        }
        "slider" => {
            let _ = writeln!(
                out,
                "{indent}Slider#{} \"{}\" value={} ({}..{})",
                node.id, node.label, node.num_value, node.min, node.max
            );
        }
        "progress" => {
            let _ = writeln!(
                out,
                "{indent}Progress \"{}\" {}/{}",
                node.label, node.num_value, node.max
            );
        }
        "table" => {
            let _ = writeln!(
                out,
                "{indent}Table cols=[{}] rows={}",
                node.headers.join(", "),
                node.rows.len()
            );
        }
        "tabs" => {
            let active = node
                .items
                .get(node.selected.max(0) as usize)
                .map(String::as_str)
                .unwrap_or("");
            let _ = writeln!(
                out,
                "{indent}Tabs#{} [{}] active=\"{}\"",
                node.id,
                node.items.join(" | "),
                active
            );
        }
        "modal" => {
            let _ = writeln!(
                out,
                "{indent}Modal#{} \"{}\" open={}",
                node.id, node.label, node.open
            );
            if !node.open {
                return;
            }
        }
        "barChart" => {
            let pairs = node
                .items
                .iter()
                .enumerate()
                .map(|(i, lbl)| {
                    let v = node
                        .rows
                        .first()
                        .and_then(|r| r.get(i))
                        .map(String::as_str)
                        .unwrap_or("0");
                    format!("{lbl}={v}")
                })
                .collect::<Vec<_>>()
                .join(", ");
            let _ = writeln!(out, "{indent}BarChart \"{}\" [{}]", node.label, pairs);
        }
        other => {
            let _ = writeln!(out, "{indent}{other} \"{}\"", node.text);
        }
    }
    for child in &node.children {
        render_tree_rec(child, depth + 1, out);
    }
}

fn render_node_fragment_html(node: &GuiNode, out: &mut String) {
    match node.kind.as_str() {
        "window" => {
            out.push_str("<main class=\"cl-window\">");
            if !node.label.is_empty() {
                let _ = write!(
                    out,
                    "<header class=\"cl-win-header\"><h1>{}</h1></header>",
                    escape_html(&node.label)
                );
            }
            out.push_str("<div class=\"cl-col\">");
            for c in &node.children {
                render_node_fragment_html(c, out);
            }
            out.push_str("</div></main>");
        }
        "column" => {
            out.push_str("<div class=\"cl-col\">");
            for c in &node.children {
                render_node_fragment_html(c, out);
            }
            out.push_str("</div>");
        }
        "row" => {
            out.push_str("<div class=\"cl-row\">");
            for c in &node.children {
                render_node_fragment_html(c, out);
            }
            out.push_str("</div>");
        }
        "card" => {
            out.push_str("<section class=\"cl-card\">");
            if !node.label.is_empty() {
                let _ = write!(
                    out,
                    "<h3 class=\"cl-card-title\">{}</h3>",
                    escape_html(&node.label)
                );
            }
            out.push_str("<div class=\"cl-col\">");
            for c in &node.children {
                render_node_fragment_html(c, out);
            }
            out.push_str("</div></section>");
        }
        "heading" => {
            let _ = write!(out, "<h2 class=\"cl-heading\">{}</h2>", escape_html(&node.text));
        }
        "text" => {
            let _ = write!(out, "<p class=\"cl-text\">{}</p>", escape_html(&node.text));
        }
        "badge" => {
            let tone = escape_html(&node.tone);
            let _ = write!(
                out,
                "<span class=\"cl-badge cl-tone-{tone}\">{}</span>",
                escape_html(&node.label)
            );
        }
        "divider" => out.push_str("<hr class=\"cl-divider\" />"),
        "spacer" => {
            let px = node.num_value.clamp(0, 240);
            let _ = write!(out, "<div style=\"height:{px}px\"></div>");
        }
        "button" => {
            let tone = escape_html(&node.tone);
            let id = escape_html(&node.id);
            let _ = write!(
                out,
                "<button class=\"cl-btn cl-tone-{tone}\" data-action=\"{id}\" onclick=\"claritySend('click','{id}','')\" type=\"button\">{}</button>",
                escape_html(&node.label)
            );
        }
        "input" => {
            let id = escape_html(&node.id);
            let _ = write!(
                out,
                "<label class=\"cl-field\"><span>{}</span><input class=\"cl-input\" data-action=\"{id}\" value=\"{}\" placeholder=\"{}\" onchange=\"claritySend('input','{id}',this.value)\" /></label>",
                escape_html(&node.label),
                escape_html(&node.value),
                escape_html(&node.placeholder)
            );
        }
        "checkbox" => {
            let id = escape_html(&node.id);
            let checked = if node.checked { " checked" } else { "" };
            let _ = write!(
                out,
                "<label class=\"cl-check\"><input type=\"checkbox\"{checked} data-action=\"{id}\" onchange=\"claritySend('toggle','{id}',this.checked?'true':'false')\" /><span>{}</span></label>",
                escape_html(&node.label)
            );
        }
        "select" => {
            let id = escape_html(&node.id);
            let _ = write!(
                out,
                "<label class=\"cl-field\"><span>{}</span><select class=\"cl-select\" data-action=\"{id}\" onchange=\"claritySend('select','{id}',this.value)\">",
                escape_html(&node.label)
            );
            for (idx, item) in node.items.iter().enumerate() {
                let sel = if idx as i64 == node.selected {
                    " selected"
                } else {
                    ""
                };
                let _ = write!(
                    out,
                    "<option value=\"{idx}\"{sel}>{}</option>",
                    escape_html(item)
                );
            }
            out.push_str("</select></label>");
        }
        "slider" => {
            let id = escape_html(&node.id);
            let _ = write!(
                out,
                "<label class=\"cl-field\"><span>{} ({})</span><input type=\"range\" min=\"{}\" max=\"{}\" value=\"{}\" data-action=\"{id}\" onchange=\"claritySend('slide','{id}',this.value)\" /></label>",
                escape_html(&node.label),
                node.num_value,
                node.min,
                node.max,
                node.num_value
            );
        }
        "progress" => {
            let max = node.max.max(1);
            let val = node.num_value.clamp(0, max);
            let pct = (val * 100) / max;
            let _ = write!(
                out,
                "<div class=\"cl-progress\"><div class=\"cl-progress-label\"><span>{}</span><span>{pct}%</span></div><div class=\"cl-progress-track\"><div class=\"cl-progress-fill\" style=\"width:{pct}%\"></div></div></div>",
                escape_html(&node.label)
            );
        }
        "table" => {
            out.push_str("<table class=\"cl-table\"><thead><tr>");
            for h in &node.headers {
                let _ = write!(out, "<th>{}</th>", escape_html(h));
            }
            out.push_str("</tr></thead><tbody>");
            for r in &node.rows {
                out.push_str("<tr>");
                for cell in r {
                    let _ = write!(out, "<td>{}</td>", escape_html(cell));
                }
                out.push_str("</tr>");
            }
            out.push_str("</tbody></table>");
        }
        "tabs" => {
            let id = escape_html(&node.id);
            out.push_str("<div class=\"cl-tabs\">");
            for (idx, item) in node.items.iter().enumerate() {
                let cls = if idx as i64 == node.selected {
                    "cl-tab cl-tab-active"
                } else {
                    "cl-tab"
                };
                let _ = write!(
                    out,
                    "<button class=\"{cls}\" type=\"button\" onclick=\"claritySend('tab','{id}','{idx}')\">{}</button>",
                    escape_html(item)
                );
            }
            out.push_str("</div>");
        }
        "modal" => {
            if !node.open {
                return;
            }
            let id = escape_html(&node.id);
            let _ = write!(
                out,
                "<div class=\"cl-modal-backdrop\"><div class=\"cl-modal\"><div class=\"cl-row cl-modal-head\"><h3>{}</h3><button class=\"cl-btn\" type=\"button\" onclick=\"claritySend('close','{id}','')\">Close</button></div><div class=\"cl-col\">",
                escape_html(&node.label)
            );
            for c in &node.children {
                render_node_fragment_html(c, out);
            }
            out.push_str("</div></div></div>");
        }
        "barChart" => {
            let nums: Vec<i64> = node
                .rows
                .first()
                .map(|r| r.iter().map(|s| s.parse::<i64>().unwrap_or(0)).collect())
                .unwrap_or_default();
            let max_v = nums.iter().copied().max().unwrap_or(1).max(1);
            let _ = write!(
                out,
                "<div class=\"cl-chart\"><div class=\"cl-card-title\">{}</div><div class=\"cl-chart-bars\">",
                escape_html(&node.label)
            );
            for (i, lbl) in node.items.iter().enumerate() {
                let v = nums.get(i).copied().unwrap_or(0).max(0);
                let pct = (v * 100) / max_v;
                let _ = write!(
                    out,
                    "<div class=\"cl-bar-row\"><span class=\"cl-bar-label\">{}</span><div class=\"cl-bar-track\"><div class=\"cl-bar-fill\" style=\"width:{pct}%\"></div></div><span class=\"cl-bar-val\">{v}</span></div>",
                    escape_html(lbl)
                );
            }
            out.push_str("</div></div>");
        }
        "canvas" => {
            let cw = node.num_value.clamp(16, 2048);
            let ch = node.max.clamp(16, 2048);
            let cmds = escape_html(&node.items.join("\n"));
            let cid = escape_html(&node.id);
            let _ = write!(
                out,
                "<canvas class=\"cl-canvas\" data-id=\"{cid}\" width=\"{cw}\" height=\"{ch}\" data-commands=\"{cmds}\" style=\"border:1px solid #334155;border-radius:8px;background:#020617\"></canvas><script>(function(){{const cs=document.querySelectorAll('canvas.cl-canvas');cs.forEach(c=>{{const ctx=c.getContext('2d');if(!ctx)return;const draw=()=>{{ctx.fillStyle='#020617';ctx.fillRect(0,0,c.width,c.height);(c.dataset.commands||'').split('\\n').forEach(line=>{{const p=line.trim().split(/\\s+/);if(p[0]==='rect'&&p.length>=6){{ctx.fillStyle=p[5];ctx.fillRect(+p[1],+p[2],+p[3],+p[4]);}}else if(p[0]==='circle'&&p.length>=5){{ctx.fillStyle=p[4];ctx.beginPath();ctx.arc(+p[1],+p[2],+p[3],0,Math.PI*2);ctx.fill();}}else if(p[0]==='line'&&p.length>=6){{ctx.strokeStyle=p[5];ctx.beginPath();ctx.moveTo(+p[1],+p[2]);ctx.lineTo(+p[3],+p[4]);ctx.stroke();}}else if(p[0]==='text'&&p.length>=5){{ctx.fillStyle=p[p.length-1];ctx.font='12px monospace';ctx.fillText(p.slice(3,-1).join(' '),+p[1],+p[2]+10);}}}});}};requestAnimationFrame(draw);}});}})();</script>"
            );
        }
        _ => {
            let _ = write!(out, "<div>{}</div>", escape_html(&node.text));
        }
    }
}

/// Renders a standalone, zero-external-network responsive HTML5 document (used by `renderHtml`
/// and by opt-in Chromium / Electron / Web backends).
pub fn render_html(node: &GuiNode, title: &str, theme: &str) -> String {
    render_html_with_token(node, title, theme, None)
}

fn render_html_with_token(
    node: &GuiNode,
    title: &str,
    theme: &str,
    session_token: Option<&str>,
) -> String {
    let mut frag = String::new();
    render_node_fragment_html(node, &mut frag);
    let theme_attr = match theme.trim().to_ascii_lowercase().as_str() {
        "dark" => "dark",
        "light" => "light",
        _ => "system",
    };
    let live_script = if let Some(tok) = session_token {
        format!(
            r#"<script>
const __TOK = {tok_json};
async function claritySend(kind, actionId, value) {{
  try {{
    const res = await fetch('/action?token=' + encodeURIComponent(__TOK), {{
      method: 'POST',
      headers: {{ 'Content-Type': 'application/json' }},
      body: JSON.stringify({{ kind, actionId, value: String(value ?? '') }})
    }});
    if (res.ok) {{
      const data = await res.json();
      if (data.closed) {{ window.close(); return; }}
      if (typeof data.html === 'string') {{
        document.getElementById('clarity-root').innerHTML = data.html;
      }}
    }}
  }} catch (e) {{ console.error(e); }}
}}
window.addEventListener('beforeunload', () => {{
  navigator.sendBeacon('/action?token=' + encodeURIComponent(__TOK), JSON.stringify({{ kind: 'close', actionId: 'window', value: '' }}));
}});
</script>"#,
            tok_json = escape_json(tok)
        )
    } else {
        "<script>function claritySend(){}</script>".to_string()
    };

    format!(
        r#"<!doctype html>
<html lang="en" data-theme="{theme_attr}">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width,initial-scale=1" />
<title>{title_esc}</title>
<style>
:root {{
  --bg: #f8fafc; --fg: #0f172a; --card: #ffffff; --border: #e2e8f0;
  --muted: #64748b; --primary: #2563eb; --success: #16a34a;
  --warning: #d97706; --danger: #dc2626; --info: #0891b2;
}}
@media (prefers-color-scheme: dark) {{
  :root[data-theme="system"] {{
    --bg: #0b1120; --fg: #e2e8f0; --card: #111827; --border: #1f2937; --muted: #94a3b8;
  }}
}}
:root[data-theme="dark"] {{
  --bg: #0b1120; --fg: #e2e8f0; --card: #111827; --border: #1f2937; --muted: #94a3b8;
}}
* {{ box-sizing: border-box; }}
body {{ margin: 0; font-family: system-ui, -apple-system, Segoe UI, sans-serif; background: var(--bg); color: var(--fg); }}
.cl-window {{ max-width: 1040px; margin: 0 auto; padding: 24px; }}
.cl-win-header h1 {{ margin: 0 0 18px 0; font-size: 1.5rem; letter-spacing: -0.02em; }}
.cl-col {{ display: flex; flex-direction: column; gap: 12px; }}
.cl-row {{ display: flex; flex-wrap: wrap; align-items: center; gap: 12px; }}
.cl-card {{ background: var(--card); border: 1px solid var(--border); border-radius: 12px; padding: 16px; box-shadow: 0 1px 3px rgba(0,0,0,0.06); }}
.cl-card-title {{ margin: 0 0 10px 0; font-size: 1rem; font-weight: 600; }}
.cl-heading {{ margin: 4px 0; font-size: 1.2rem; }}
.cl-text {{ margin: 0; line-height: 1.5; }}
.cl-divider {{ border: 0; border-top: 1px solid var(--border); margin: 4px 0; width: 100%; }}
.cl-badge {{ display: inline-block; padding: 3px 10px; border-radius: 999px; font-size: 0.78rem; font-weight: 600; background: var(--border); color: var(--fg); }}
.cl-btn {{ cursor: pointer; border: 1px solid var(--border); border-radius: 8px; padding: 8px 14px; font-weight: 600; background: var(--card); color: var(--fg); transition: opacity .15s; }}
.cl-btn:hover {{ opacity: 0.88; }}
.cl-tone-primary {{ background: var(--primary); color: #fff; border-color: var(--primary); }}
.cl-tone-success {{ background: var(--success); color: #fff; border-color: var(--success); }}
.cl-tone-warning {{ background: var(--warning); color: #fff; border-color: var(--warning); }}
.cl-tone-danger {{ background: var(--danger); color: #fff; border-color: var(--danger); }}
.cl-tone-info {{ background: var(--info); color: #fff; border-color: var(--info); }}
.cl-field {{ display: flex; flex-direction: column; gap: 4px; font-size: 0.88rem; min-width: 200px; }}
.cl-input, .cl-select {{ padding: 8px 10px; border-radius: 8px; border: 1px solid var(--border); background: var(--bg); color: var(--fg); }}
.cl-check {{ display: inline-flex; align-items: center; gap: 8px; cursor: pointer; }}
.cl-progress-label {{ display: flex; justify-content: space-between; font-size: 0.85rem; margin-bottom: 4px; }}
.cl-progress-track {{ height: 10px; border-radius: 999px; background: var(--border); overflow: hidden; }}
.cl-progress-fill {{ height: 100%; background: var(--primary); }}
.cl-table {{ width: 100%; border-collapse: collapse; font-size: 0.9rem; }}
.cl-table th, .cl-table td {{ text-align: left; padding: 8px 10px; border-bottom: 1px solid var(--border); }}
.cl-tabs {{ display: flex; gap: 6px; border-bottom: 1px solid var(--border); padding-bottom: 8px; }}
.cl-tab {{ cursor: pointer; border: 1px solid transparent; border-radius: 8px; padding: 6px 12px; background: transparent; color: var(--muted); font-weight: 600; }}
.cl-tab-active {{ background: var(--primary); color: #fff; }}
.cl-modal-backdrop {{ position: fixed; inset: 0; background: rgba(0,0,0,0.45); display: flex; align-items: center; justify-content: center; padding: 16px; }}
.cl-modal {{ background: var(--card); border: 1px solid var(--border); border-radius: 14px; padding: 18px; width: min(520px, 100%); }}
.cl-modal-head {{ justify-content: space-between; margin-bottom: 12px; }}
.cl-chart-bars {{ display: flex; flex-direction: column; gap: 8px; }}
.cl-bar-row {{ display: grid; grid-template-columns: 110px 1fr 56px; align-items: center; gap: 10px; font-size: 0.86rem; }}
.cl-bar-track {{ height: 12px; background: var(--border); border-radius: 6px; overflow: hidden; }}
.cl-bar-fill {{ height: 100%; background: var(--info); }}
.cl-bar-val {{ text-align: right; color: var(--muted); }}
</style>
</head>
<body>
<div id="clarity-root">{frag}</div>
{live_script}
</body>
</html>"#,
        title_esc = escape_html(title)
    )
}

/// Deterministic headless GUI simulation with a shared mutable context.
pub fn step_app_ctx<C, S: Clone, V, U>(
    ctx: &mut C,
    mut state: S,
    events: Vec<GuiEvent>,
    mut view: V,
    mut update: U,
) -> Result<GuiNode, String>
where
    V: FnMut(&mut C, &S) -> Result<GuiNode, String>,
    U: FnMut(&mut C, S, GuiEvent) -> Result<Option<S>, String>,
{
    for ev in events {
        match update(ctx, state.clone(), ev)? {
            Some(next) => state = next,
            None => return view(ctx, &state),
        }
    }
    view(ctx, &state)
}

/// Deterministic headless GUI simulation for `clarity test`.
pub fn step_app<S: Clone, V, U>(
    state: S,
    events: Vec<GuiEvent>,
    mut view: V,
    mut update: U,
) -> Result<GuiNode, String>
where
    V: FnMut(&S) -> Result<GuiNode, String>,
    U: FnMut(S, GuiEvent) -> Result<Option<S>, String>,
{
    step_app_ctx(
        &mut (),
        state,
        events,
        |_, s| view(s),
        |_, s, ev| update(s, ev),
    )
}

fn generate_session_token() -> String {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let pid = std::process::id() as u128;
    let mixed = nanos ^ (pid.wrapping_mul(0x9e3779b97f4a7c15));
    format!("clr{:016x}", mixed as u64)
}

fn parse_action_json(body: &str) -> GuiEvent {
    let mut kind = "click".to_string();
    let mut action_id = String::new();
    let mut value = String::new();
    if let Ok(crate::lsp::json::JsonValue::Object(entries)) = crate::lsp::json::parse_json(body) {
        for (k, v) in entries {
            if let crate::lsp::json::JsonValue::String(s) = v {
                match k.as_str() {
                    "kind" => kind = s,
                    "actionId" => action_id = s,
                    "value" => value = s,
                    _ => {}
                }
            }
        }
    }
    GuiEvent {
        kind,
        action_id,
        value,
    }
}

fn write_http_response(
    stream: &mut std::net::TcpStream,
    status: &str,
    content_type: &str,
    body: &str,
) {
    let resp = format!(
        "HTTP/1.1 {status}\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\nCache-Control: no-store\r\nConnection: close\r\n\r\n{body}",
        body.len()
    );
    let _ = stream.write_all(resp.as_bytes());
    let _ = stream.flush();
}

/// Embedded Linux GTK3 native driver (zero external Rust dependencies; uses system PyGObject GTK3).
pub const LINUX_GTK3_DRIVER_PY: &str = r#"import json, sys, urllib.request
import gi
gi.require_version('Gtk', '3.0')
from gi.repository import Gtk, GLib

URL = sys.argv[1]
TOKEN = sys.argv[2]
TITLE = sys.argv[3]
WIDTH = int(sys.argv[4])
HEIGHT = int(sys.argv[5])

def post_action(kind, action_id, value):
    data = json.dumps({"kind": kind, "actionId": action_id, "value": str(value)}).encode("utf-8")
    req = urllib.request.Request(f"{URL}/action?token={TOKEN}", data=data, headers={"Content-Type": "application/json"}, method="POST")
    with urllib.request.urlopen(req, timeout=10) as resp:
        return json.loads(resp.read().decode("utf-8"))

def fetch_tree():
    with urllib.request.urlopen(f"{URL}/tree?token={TOKEN}", timeout=10) as resp:
        return json.loads(resp.read().decode("utf-8"))

win = Gtk.Window(title=TITLE)
win.set_default_size(WIDTH, HEIGHT)
win.set_border_width(14)
scroll = Gtk.ScrolledWindow()
scroll.set_policy(Gtk.PolicyType.AUTOMATIC, Gtk.PolicyType.AUTOMATIC)
root_box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=10)
scroll.add(root_box)
win.add(scroll)

def dispatch(kind, action_id, value=""):
    res = post_action(kind, action_id, value)
    if res.get("closed"):
        Gtk.main_quit()
        return
    if "tree" in res:
        rebuild(res["tree"])

def build_widget(node):
    kind = node.get("kind", "")
    if kind in ("window", "column"):
        box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=8)
        for ch in node.get("children", []):
            box.pack_start(build_widget(ch), False, False, 0)
        return box
    if kind == "row":
        box = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=8)
        for ch in node.get("children", []):
            box.pack_start(build_widget(ch), False, False, 0)
        return box
    if kind == "card":
        frame = Gtk.Frame(label=node.get("label", ""))
        box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=6)
        box.set_border_width(10)
        for ch in node.get("children", []):
            box.pack_start(build_widget(ch), False, False, 0)
        frame.add(box)
        return frame
    if kind == "heading":
        lbl = Gtk.Label()
        lbl.set_markup(f"<b><big>{GLib.markup_escape_text(node.get('text', ''))}</big></b>")
        lbl.set_xalign(0)
        return lbl
    if kind == "text":
        lbl = Gtk.Label(label=node.get("text", ""))
        lbl.set_xalign(0)
        lbl.set_line_wrap(True)
        return lbl
    if kind == "badge":
        lbl = Gtk.Label(label=f"[{node.get('label', '')}]")
        lbl.set_xalign(0)
        return lbl
    if kind == "divider":
        return Gtk.Separator(orientation=Gtk.Orientation.HORIZONTAL)
    if kind == "button":
        btn = Gtk.Button(label=node.get("label", "Button"))
        aid = node.get("id", "")
        btn.connect("clicked", lambda _w, a=aid: dispatch("click", a, ""))
        return btn
    if kind == "input":
        box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=4)
        if node.get("label"):
            l = Gtk.Label(label=node["label"])
            l.set_xalign(0)
            box.pack_start(l, False, False, 0)
        entry = Gtk.Entry()
        entry.set_text(node.get("value", ""))
        entry.set_placeholder_text(node.get("placeholder", ""))
        aid = node.get("id", "")
        entry.connect("activate", lambda w, a=aid: dispatch("input", a, w.get_text()))
        box.pack_start(entry, False, False, 0)
        return box
    if kind == "checkbox":
        cb = Gtk.CheckButton(label=node.get("label", ""))
        cb.set_active(bool(node.get("checked", False)))
        aid = node.get("id", "")
        cb.connect("toggled", lambda w, a=aid: dispatch("toggle", a, "true" if w.get_active() else "false"))
        return cb
    if kind == "select":
        box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=4)
        if node.get("label"):
            l = Gtk.Label(label=node["label"])
            l.set_xalign(0)
            box.pack_start(l, False, False, 0)
        combo = Gtk.ComboBoxText()
        for item in node.get("items", []):
            combo.append_text(str(item))
        combo.set_active(int(node.get("selected", 0)))
        aid = node.get("id", "")
        combo.connect("changed", lambda w, a=aid: dispatch("select", a, str(w.get_active())))
        box.pack_start(combo, False, False, 0)
        return box
    if kind == "slider":
        box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=4)
        l = Gtk.Label(label=f"{node.get('label', '')}: {node.get('numValue', 0)}")
        l.set_xalign(0)
        box.pack_start(l, False, False, 0)
        scale = Gtk.Scale.new_with_range(Gtk.Orientation.HORIZONTAL, float(node.get("min", 0)), float(max(node.get("max", 100), node.get("min", 0) + 1)), 1.0)
        scale.set_value(float(node.get("numValue", 0)))
        aid = node.get("id", "")
        scale.connect("value-changed", lambda w, a=aid: dispatch("slide", a, str(int(w.get_value()))))
        box.pack_start(scale, False, False, 0)
        return box
    if kind == "progress":
        pb = Gtk.ProgressBar()
        mx = max(1, int(node.get("max", 100)))
        pb.set_fraction(max(0.0, min(1.0, float(node.get("numValue", 0)) / float(mx))))
        pb.set_text(node.get("label", ""))
        pb.set_show_text(True)
        return pb
    if kind == "tabs":
        box = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=6)
        aid = node.get("id", "")
        for idx, item in enumerate(node.get("items", [])):
            b = Gtk.Button(label=str(item))
            b.connect("clicked", lambda _w, a=aid, i=idx: dispatch("tab", a, str(i)))
            box.pack_start(b, False, False, 0)
        return box
    if kind == "table":
        grid = Gtk.Grid(column_spacing=12, row_spacing=4)
        for ci, h in enumerate(node.get("headers", [])):
            lbl = Gtk.Label()
            lbl.set_markup(f"<b>{GLib.markup_escape_text(str(h))}</b>")
            lbl.set_xalign(0)
            grid.attach(lbl, ci, 0, 1, 1)
        for ri, row in enumerate(node.get("rows", []), start=1):
            for ci, cell in enumerate(row):
                lbl = Gtk.Label(label=str(cell))
                lbl.set_xalign(0)
                grid.attach(lbl, ci, ri, 1, 1)
        return grid
    return Gtk.Label(label=node.get("text", node.get("label", "")))

def rebuild(tree):
    for child in root_box.get_children():
        root_box.remove(child)
    root_box.pack_start(build_widget(tree), True, True, 0)
    win.show_all()

def on_destroy(_w):
    try:
        post_action("close", "window", "")
    except Exception:
        pass
    Gtk.main_quit()

win.connect("destroy", on_destroy)
rebuild(fetch_tree())
Gtk.main()
"#;

/// Embedded Linux Tk fallback driver (zero external Rust dependencies).
pub const LINUX_TK_DRIVER_PY: &str = r#"import json, sys, urllib.request
import tkinter as tk
from tkinter import ttk

URL, TOKEN, TITLE, WIDTH, HEIGHT = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5])

def post_action(kind, action_id, value):
    data = json.dumps({"kind": kind, "actionId": action_id, "value": str(value)}).encode("utf-8")
    req = urllib.request.Request(f"{URL}/action?token={TOKEN}", data=data, headers={"Content-Type": "application/json"}, method="POST")
    with urllib.request.urlopen(req, timeout=10) as resp:
        return json.loads(resp.read().decode("utf-8"))

def fetch_tree():
    with urllib.request.urlopen(f"{URL}/tree?token={TOKEN}", timeout=10) as resp:
        return json.loads(resp.read().decode("utf-8"))

root = tk.Tk()
root.title(TITLE)
root.geometry(f"{WIDTH}x{HEIGHT}")
container = ttk.Frame(root, padding=12)
container.pack(fill="both", expand=True)

def dispatch(kind, aid, val=""):
    res = post_action(kind, aid, val)
    if res.get("closed"):
        root.destroy()
        return
    if "tree" in res:
        rebuild(res["tree"])

def render_node(parent, node):
    kind = node.get("kind", "")
    if kind in ("window", "column"):
        f = ttk.Frame(parent)
        f.pack(fill="x", pady=4)
        for c in node.get("children", []):
            render_node(f, c)
    elif kind == "row":
        f = ttk.Frame(parent)
        f.pack(fill="x", pady=4)
        for c in node.get("children", []):
            sub = ttk.Frame(f)
            sub.pack(side="left", padx=4)
            render_node(sub, c)
    elif kind == "card":
        f = ttk.LabelFrame(parent, text=node.get("label", ""), padding=8)
        f.pack(fill="x", pady=6)
        for c in node.get("children", []):
            render_node(f, c)
    elif kind in ("heading", "text", "badge"):
        ttk.Label(parent, text=node.get("text") or node.get("label", "")).pack(anchor="w", pady=2)
    elif kind == "button":
        aid = node.get("id", "")
        ttk.Button(parent, text=node.get("label", "Button"), command=lambda a=aid: dispatch("click", a)).pack(anchor="w", pady=2)
    elif kind == "progress":
        mx = max(1, int(node.get("max", 100)))
        ttk.Progressbar(parent, maximum=mx, value=int(node.get("numValue", 0))).pack(fill="x", pady=4)

def rebuild(tree):
    for w in container.winfo_children():
        w.destroy()
    render_node(container, tree)

def on_close():
    try:
        post_action("close", "window", "")
    except Exception:
        pass
    root.destroy()

root.protocol("WM_DELETE_WINDOW", on_close)
rebuild(fetch_tree())
root.mainloop()
"#;

/// Embedded macOS native Cocoa/AppKit driver via JXA (`osascript -l JavaScript`).
pub const MACOS_COCOA_DRIVER_JS: &str = r#"ObjC.import('Cocoa');
ObjC.import('Foundation');
function run(argv) {
  var url = argv[0], token = argv[1], title = argv[2], w = parseInt(argv[3], 10) || 960, h = parseInt(argv[4], 10) || 640;
  var app = $.NSApplication.sharedApplication;
  app.setActivationPolicy($.NSApplicationActivationPolicyRegular);
  var rect = $.NSMakeRect(120, 120, w, h);
  var style = $.NSWindowStyleMaskTitled | $.NSWindowStyleMaskClosable | $.NSWindowStyleMaskResizable;
  var win = $.NSWindow.alloc.initWithContentRectStyleMaskBackingDefer(rect, style, $.NSBackingStoreBuffered, false);
  win.title = $(title);
  var raw = $.NSString.stringWithContentsOfURLUsedEncodingError($.NSURL.URLWithString($(url + '/tree?token=' + token)), null, null);
  var label = $.NSTextField.labelWithString(raw ? raw : $('Clarity Native Cocoa GUI'));
  label.frame = $.NSMakeRect(20, 20, w - 40, h - 40);
  win.contentView.addSubview(label);
  win.makeKeyAndOrderFront(null);
  app.activateIgnoringOtherApps(true);
  app.run;
}
"#;

/// Embedded Windows native WinForms driver via built-in PowerShell.
pub const WINDOWS_WINFORMS_DRIVER_PS1: &str = r#"param([string]$Url, [string]$Token, [string]$Title, [int]$Width, [int]$Height)
Add-Type -AssemblyName System.Windows.Forms
Add-Type -AssemblyName System.Drawing
$form = New-Object System.Windows.Forms.Form
$form.Text = $Title
$form.Size = New-Object System.Drawing.Size($Width, $Height)
$panel = New-Object System.Windows.Forms.FlowLayoutPanel
$panel.Dock = [System.Windows.Forms.DockStyle]::Fill
$panel.FlowDirection = [System.Windows.Forms.FlowDirection]::TopDown
$panel.AutoScroll = $true
$form.Controls.Add($panel)
function Post-Action($kind, $aid, $val) {
  $body = (@{ kind=$kind; actionId=$aid; value="$val" } | ConvertTo-Json -Compress)
  $res = Invoke-RestMethod -Method Post -Uri "$Url/action?token=$Token" -ContentType "application/json" -Body $body
  if ($res.closed) { $form.Close(); return }
  if ($res.tree) { Rebuild $res.tree }
}
function Add-Node($parent, $node) {
  switch ($node.kind) {
    "button" {
      $b = New-Object System.Windows.Forms.Button
      $b.Text = $node.label
      $b.AutoSize = $true
      $aid = $node.id
      $b.Add_Click({ Post-Action "click" $aid "" }.GetNewClosure())
      $parent.Controls.Add($b)
    }
    "text" { $l = New-Object System.Windows.Forms.Label; $l.Text = $node.text; $l.AutoSize = $true; $parent.Controls.Add($l) }
    "heading" { $l = New-Object System.Windows.Forms.Label; $l.Text = $node.text; $l.AutoSize = $true; $l.Font = New-Object System.Drawing.Font("Segoe UI", 13, [System.Drawing.FontStyle]::Bold); $parent.Controls.Add($l) }
    default {
      foreach ($c in $node.children) { Add-Node $parent $c }
    }
  }
}
function Rebuild($tree) { $panel.Controls.Clear(); Add-Node $panel $tree }
$tree = Invoke-RestMethod -Uri "$Url/tree?token=$Token"
Rebuild $tree
$form.Add_FormClosed({ try { Post-Action "close" "window" "" } catch {} })
[void]$form.ShowDialog()
"#;

struct TempDirGuard(PathBuf);

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Runs a declarative `clarity:gui` app with a shared mutable context.
pub fn run_app_ctx<C, S, V, U>(
    ctx: &mut C,
    options: &GuiOptions,
    state: S,
    mut view: V,
    update: U,
) -> Result<String, String>
where
    V: FnMut(&mut C, &S) -> Result<GuiNode, String>,
    U: FnMut(&mut C, S, GuiEvent) -> Result<Option<S>, String>,
{
    let env_override = std::env::var("CLARITY_GUI_BACKEND").ok();
    let headless_env = std::env::var("CLARITY_GUI_HEADLESS").ok().as_deref() == Some("1");
    let requested = if headless_env {
        "headless".to_string()
    } else if let Some(ov) = env_override.filter(|s| !s.trim().is_empty()) {
        ov.trim().to_ascii_lowercase()
    } else {
        options.backend.trim().to_ascii_lowercase()
    };

    let info = detect_backends();
    let effective = match requested.as_str() {
        "" | "native" => {
            if !info.native_available {
                return Err(
                    "Native OS GUI toolkit not detected on this host. Install GTK3 (python3-gi) or Tkinter on Linux, or opt into backend: \"chromium\" / \"electron\" / \"headless\"."
                        .to_string(),
                );
            }
            #[cfg(target_os = "linux")]
            if std::env::var("DISPLAY").unwrap_or_default().is_empty()
                && std::env::var("WAYLAND_DISPLAY").unwrap_or_default().is_empty()
            {
                return Err(
                    "Native OS GUI backend requires an active DISPLAY or WAYLAND_DISPLAY session. Set CLARITY_GUI_HEADLESS=1 or use backend: \"headless\" / \"web\" on headless hosts."
                        .to_string(),
                );
            }
            "native"
        }
        "chromium" | "chrome" => {
            if !info.chromium_available {
                return Err(
                    "Opt-in Chromium backend requested, but no Chromium/Chrome/Edge/Brave binary was found in PATH (or set CLARITY_CHROMIUM_BIN)."
                        .to_string(),
                );
            }
            "chromium"
        }
        "gpu" => {
            let has_display = !cfg!(target_os = "linux")
                || !std::env::var("DISPLAY").unwrap_or_default().is_empty()
                || !std::env::var("WAYLAND_DISPLAY").unwrap_or_default().is_empty();
            if has_display && info.chromium_available {
                "gpu"
            } else if has_display && info.native_available {
                "native"
            } else {
                "headless"
            }
        }
        "electron" => {
            if !info.electron_available {
                return Err(
                    "Opt-in Electron backend requested, but no 'electron' executable was found in PATH (install electron or set CLARITY_ELECTRON_BIN, or switch to backend: \"chromium\" / \"native\")."
                        .to_string(),
                );
            }
            "electron"
        }
        "web" => "web",
        "headless" => "headless",
        "auto" => {
            let has_display = !cfg!(target_os = "linux")
                || !std::env::var("DISPLAY").unwrap_or_default().is_empty()
                || !std::env::var("WAYLAND_DISPLAY").unwrap_or_default().is_empty();
            if has_display && info.native_available {
                "native"
            } else if has_display && info.chromium_available {
                "chromium"
            } else {
                "headless"
            }
        }
        other => {
            return Err(format!(
                "Unknown clarity:gui backend '{other}'. Expected 'native', 'chromium', 'gpu', 'electron', 'web', 'headless', or 'auto'."
            ));
        }
    };

    if effective == "headless" {
        let node = view(ctx, &state)?;
        return Ok(render_tree(&node));
    }

    let bind_addr = format!("127.0.0.1:{}", options.port.clamp(0, 65535));
    let listener = TcpListener::bind(&bind_addr)
        .map_err(|e| format!("Failed to bind local GUI bridge on {bind_addr}: {e}"))?;
    let port = listener
        .local_addr()
        .map_err(|e| format!("Failed to read bound port: {e}"))?
        .port();
    let url = format!("http://127.0.0.1:{port}");
    let token = generate_session_token();

    let tmp_dir = std::env::temp_dir().join(format!(
        "clarity-gui-{}-{}",
        std::process::id(),
        &token[3..11]
    ));
    fs::create_dir_all(&tmp_dir)
        .map_err(|e| format!("Failed to create temporary GUI workspace: {e}"))?;
    let _tmp_guard = TempDirGuard(tmp_dir.clone());

    let mut child: Option<Child> = match effective {
        "native" => Some(spawn_native_window(
            &tmp_dir, &url, &token, options, &info.native_toolkit,
        )?),
        "chromium" | "gpu" => Some(spawn_chromium_window(
            &tmp_dir,
            &info.chromium_path,
            &url,
            &token,
            options,
            effective == "gpu",
        )?),
        "electron" => Some(spawn_electron_window(
            &tmp_dir,
            &info.electron_path,
            &url,
            &token,
            options,
        )?),
        "web" => {
            println!("Clarity GUI web server listening at {url}/?token={token}");
            None
        }
        _ => None,
    };

    let res = serve_gui_loop_ctx(ctx, listener, &token, options, state, view, update);
    if let Some(ref mut ch) = child {
        let _ = ch.kill();
        let _ = ch.wait();
    }
    res.map(|_| format!("closed:{effective}:{url}"))
}

/// Runs a declarative `clarity:gui` app on the chosen backend:
/// `"native"` (default), `"chromium"` (opt-in), `"electron"` (opt-in), `"web"`, `"headless"`, `"auto"`.
pub fn run_app<S, V, U>(
    options: &GuiOptions,
    state: S,
    mut view: V,
    mut update: U,
) -> Result<String, String>
where
    V: FnMut(&S) -> Result<GuiNode, String>,
    U: FnMut(S, GuiEvent) -> Result<Option<S>, String>,
{
    run_app_ctx(
        &mut (),
        options,
        state,
        |_, s| view(s),
        |_, s, ev| update(s, ev),
    )
}

fn spawn_native_window(
    tmp_dir: &Path,
    url: &str,
    token: &str,
    options: &GuiOptions,
    toolkit: &str,
) -> Result<Child, String> {
    if cfg!(target_os = "macos") {
        let script = tmp_dir.join("cocoa_driver.js");
        fs::write(&script, MACOS_COCOA_DRIVER_JS)
            .map_err(|e| format!("Failed to write macOS Cocoa driver: {e}"))?;
        Command::new("osascript")
            .args([
                "-l",
                "JavaScript",
                &script.to_string_lossy(),
                url,
                token,
                &options.title,
                &options.width.to_string(),
                &options.height.to_string(),
            ])
            .spawn()
            .map_err(|e| format!("Failed to launch native Cocoa window: {e}"))
    } else if cfg!(target_os = "windows") {
        let script = tmp_dir.join("winforms_driver.ps1");
        fs::write(&script, WINDOWS_WINFORMS_DRIVER_PS1)
            .map_err(|e| format!("Failed to write WinForms driver: {e}"))?;
        Command::new("powershell")
            .args([
                "-NoProfile",
                "-ExecutionPolicy",
                "Bypass",
                "-File",
                &script.to_string_lossy(),
                "-Url",
                url,
                "-Token",
                token,
                "-Title",
                &options.title,
                "-Width",
                &options.width.to_string(),
                "-Height",
                &options.height.to_string(),
            ])
            .spawn()
            .map_err(|e| format!("Failed to launch native WinForms window: {e}"))
    } else {
        let (_, py) = detect_linux_native_toolkit()
            .ok_or_else(|| "No native Linux GTK3 or Tk runtime available.".to_string())?;
        let script = tmp_dir.join("linux_driver.py");
        let code = if toolkit == "gtk3" {
            LINUX_GTK3_DRIVER_PY
        } else {
            LINUX_TK_DRIVER_PY
        };
        fs::write(&script, code).map_err(|e| format!("Failed to write Linux GUI driver: {e}"))?;
        Command::new(py)
            .args([
                &script.to_string_lossy(),
                url,
                token,
                &options.title,
                &options.width.to_string(),
                &options.height.to_string(),
            ])
            .spawn()
            .map_err(|e| format!("Failed to launch native Linux {toolkit} window: {e}"))
    }
}

fn spawn_chromium_window(
    tmp_dir: &Path,
    chromium_bin: &str,
    url: &str,
    token: &str,
    options: &GuiOptions,
    enable_gpu: bool,
) -> Result<Child, String> {
    let profile = tmp_dir.join("chromium-profile");
    fs::create_dir_all(&profile)
        .map_err(|e| format!("Failed to create Chromium app profile dir: {e}"))?;
    let app_arg = format!("--app={url}/?token={token}");
    let size_arg = format!(
        "--window-size={},{}",
        options.width.max(320),
        options.height.max(240)
    );
    let data_arg = format!("--user-data-dir={}", profile.display());
    let mut args = vec![
        app_arg.as_str(),
        size_arg.as_str(),
        data_arg.as_str(),
        "--no-first-run",
        "--no-default-browser-check",
    ];
    if enable_gpu {
        args.push("--enable-gpu-rasterization");
        args.push("--enable-webgl");
        args.push("--ignore-gpu-blocklist");
    }
    Command::new(chromium_bin)
        .args(&args)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .map_err(|e| format!("Failed to launch Chromium app window ({chromium_bin}): {e}"))
}

fn spawn_electron_window(
    tmp_dir: &Path,
    electron_bin: &str,
    url: &str,
    token: &str,
    options: &GuiOptions,
) -> Result<Child, String> {
    let app_dir = tmp_dir.join("electron-app");
    fs::create_dir_all(&app_dir)
        .map_err(|e| format!("Failed to create Electron app dir: {e}"))?;
    fs::write(
        app_dir.join("package.json"),
        "{\"name\":\"clarity-electron-host\",\"main\":\"main.js\"}\n",
    )
    .map_err(|e| format!("Failed to write Electron package.json: {e}"))?;
    let main_js = format!(
        r#"const {{ app, BrowserWindow }} = require('electron');
app.whenReady().then(() => {{
  const win = new BrowserWindow({{
    width: {w},
    height: {h},
    title: {title},
    webPreferences: {{ contextIsolation: true, nodeIntegration: false }}
  }});
  win.loadURL({target});
}});
app.on('window-all-closed', () => app.quit());
"#,
        w = options.width.max(320),
        h = options.height.max(240),
        title = escape_json(&options.title),
        target = escape_json(&format!("{url}/?token={token}"))
    );
    fs::write(app_dir.join("main.js"), main_js)
        .map_err(|e| format!("Failed to write Electron main.js: {e}"))?;
    Command::new(electron_bin)
        .arg(&app_dir)
        .spawn()
        .map_err(|e| format!("Failed to launch Electron shell ({electron_bin}): {e}"))
}

/// Runs the local loopback HTTP reactive state/action server with a shared mutable context.
pub fn serve_gui_loop_ctx<C, S, V, U>(
    ctx: &mut C,
    listener: TcpListener,
    token: &str,
    options: &GuiOptions,
    mut state: S,
    mut view: V,
    mut update: U,
) -> Result<(), String>
where
    V: FnMut(&mut C, &S) -> Result<GuiNode, String>,
    U: FnMut(&mut C, S, GuiEvent) -> Result<Option<S>, String>,
{
    let mut current_node = view(ctx, &state)?;
    for incoming in listener.incoming() {
        let Ok(mut stream) = incoming else {
            continue;
        };
        let mut reader = BufReader::new(stream.try_clone().map_err(|e| e.to_string())?);
        let mut req_line = String::new();
        if reader.read_line(&mut req_line).unwrap_or(0) == 0 {
            continue;
        }
        let mut parts = req_line.split_whitespace();
        let method = parts.next().unwrap_or("GET");
        let target = parts.next().unwrap_or("/");
        let mut content_len = 0usize;
        loop {
            let mut hline = String::new();
            if reader.read_line(&mut hline).unwrap_or(0) == 0 || hline == "\r\n" || hline == "\n" {
                break;
            }
            if let Some((k, v)) = hline.split_once(':')
                && k.trim().eq_ignore_ascii_case("content-length")
            {
                content_len = v.trim().parse::<usize>().unwrap_or(0);
            }
        }
        let mut body_bytes = vec![0u8; content_len.min(1024 * 1024)];
        if content_len > 0 {
            let _ = reader.read_exact(&mut body_bytes);
        }
        let body_str = String::from_utf8_lossy(&body_bytes).into_owned();

        let (path, query) = target.split_once('?').unwrap_or((target, ""));
        let query_ok = query
            .split('&')
            .any(|kv| kv.strip_prefix("token=") == Some(token));
        if !query_ok {
            write_http_response(
                &mut stream,
                "403 Forbidden",
                "text/plain; charset=utf-8",
                "Invalid Clarity GUI session token",
            );
            continue;
        }

        match (method, path) {
            ("GET", "/") => {
                let html = render_html_with_token(
                    &current_node,
                    &options.title,
                    &options.theme,
                    Some(token),
                );
                write_http_response(&mut stream, "200 OK", "text/html; charset=utf-8", &html);
            }
            ("GET", "/tree") => {
                let json = node_to_json(&current_node);
                write_http_response(
                    &mut stream,
                    "200 OK",
                    "application/json; charset=utf-8",
                    &json,
                );
            }
            ("POST", "/action") => {
                let ev = parse_action_json(&body_str);
                let is_close = ev.kind == "close" && ev.action_id == "window";
                match update(ctx, state, ev)? {
                    Some(next) if !is_close => {
                        state = next;
                        current_node = view(ctx, &state)?;
                        let mut frag = String::new();
                        render_node_fragment_html(&current_node, &mut frag);
                        let resp = format!(
                            "{{\"closed\":false,\"html\":{},\"tree\":{}}}",
                            escape_json(&frag),
                            node_to_json(&current_node)
                        );
                        write_http_response(
                            &mut stream,
                            "200 OK",
                            "application/json; charset=utf-8",
                            &resp,
                        );
                    }
                    _ => {
                        write_http_response(
                            &mut stream,
                            "200 OK",
                            "application/json; charset=utf-8",
                            "{\"closed\":true}",
                        );
                        return Ok(());
                    }
                }
            }
            _ => {
                write_http_response(
                    &mut stream,
                    "404 Not Found",
                    "text/plain; charset=utf-8",
                    "Not Found",
                );
            }
        }
    }
    Ok(())
}

/// Runs the local loopback HTTP reactive state/action server (also testable directly in unit tests).
pub fn serve_gui_loop<S, V, U>(
    listener: TcpListener,
    token: &str,
    options: &GuiOptions,
    state: S,
    mut view: V,
    mut update: U,
) -> Result<(), String>
where
    V: FnMut(&S) -> Result<GuiNode, String>,
    U: FnMut(S, GuiEvent) -> Result<Option<S>, String>,
{
    serve_gui_loop_ctx(
        &mut (),
        listener,
        token,
        options,
        state,
        |_, s| view(s),
        |_, s, ev| update(s, ev),
    )
}

/// Helper used by tests to confirm the loopback reactive HTTP bridge handles GET `/` + `/tree` + POST `/action`.
pub fn test_loopback_roundtrip<S, V, U>(
    options: &GuiOptions,
    state: S,
    view: V,
    update: U,
    client_fn: impl FnOnce(u16, &str) -> Result<(), String>,
) -> Result<(), String>
where
    S: Send + 'static,
    V: FnMut(&S) -> Result<GuiNode, String> + Send + 'static,
    U: FnMut(S, GuiEvent) -> Result<Option<S>, String> + Send + 'static,
{
    let listener = TcpListener::bind("127.0.0.1:0").map_err(|e| e.to_string())?;
    let port = listener.local_addr().map_err(|e| e.to_string())?.port();
    let token = generate_session_token();
    let opts = options.clone();
    let tok_srv = token.clone();
    let err_slot = Arc::new(Mutex::new(None::<String>));
    let err_bg = Arc::clone(&err_slot);
    let handle = std::thread::spawn(move || {
        if let Err(e) = serve_gui_loop(listener, &tok_srv, &opts, state, view, update)
            && let Ok(mut guard) = err_bg.lock()
        {
            *guard = Some(e);
        }
    });
    let client_res = client_fn(port, &token);
    let _ = handle.join();
    if let Ok(guard) = err_slot.lock()
        && let Some(ref e) = *guard
    {
        return Err(e.clone());
    }
    client_res
}
