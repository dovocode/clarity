//! Zero-dependency media primitives (`clarity:media`):
//! RGBA raster canvas with built-in 5x7 font, spec-compliant PNG & SVG encoders,
//! 16-bit PCM RIFF WAV synthesizer, WCAG color utilities, and math functions.

use std::collections::BTreeMap;
use std::sync::atomic::{AtomicI64, Ordering};
use std::sync::{Mutex, OnceLock};

use crate::lsp::json::JsonValue;
use crate::std_pkgs::compress::zlib_compress;
use crate::std_pkgs::json::format_json;
use crate::std_pkgs::{base64_encode, crc32};

static NEXT_IMAGE_ID: AtomicI64 = AtomicI64::new(1);
static IMAGES: OnceLock<Mutex<BTreeMap<i64, RgbaCanvas>>> = OnceLock::new();

fn images() -> &'static Mutex<BTreeMap<i64, RgbaCanvas>> {
    IMAGES.get_or_init(|| Mutex::new(BTreeMap::new()))
}

#[derive(Debug, Clone)]
pub struct RgbaCanvas {
    pub width: usize,
    pub height: usize,
    pub pixels: Vec<u8>,
    svg_shapes: Vec<String>,
    bg_hex: String,
}

impl RgbaCanvas {
    pub fn new(width: usize, height: usize, bg_hex: &str) -> Self {
        let w = width.clamp(1, 2048);
        let h = height.clamp(1, 2048);
        let rgba = parse_hex_rgba(bg_hex);
        let mut pixels = vec![0u8; w * h * 4];
        for px in pixels.chunks_exact_mut(4) {
            px.copy_from_slice(&rgba);
        }
        Self {
            width: w,
            height: h,
            pixels,
            svg_shapes: Vec::new(),
            bg_hex: bg_hex.to_string(),
        }
    }

    pub fn set_pixel(&mut self, x: i64, y: i64, rgba: [u8; 4]) {
        if x < 0 || y < 0 || x as usize >= self.width || y as usize >= self.height {
            return;
        }
        let idx = ((y as usize) * self.width + (x as usize)) * 4;
        if rgba[3] == 255 {
            self.pixels[idx..idx + 4].copy_from_slice(&rgba);
        } else if rgba[3] > 0 {
            let a = rgba[3] as f32 / 255.0;
            let inv = 1.0 - a;
            for c in 0..3 {
                self.pixels[idx + c] =
                    (rgba[c] as f32 * a + self.pixels[idx + c] as f32 * inv).round() as u8;
            }
            self.pixels[idx + 3] = 255;
        }
    }

    pub fn fill_rect(&mut self, x: i64, y: i64, w: i64, h: i64, hex: &str) {
        let rgba = parse_hex_rgba(hex);
        for py in y..(y + h) {
            for px in x..(x + w) {
                self.set_pixel(px, py, rgba);
            }
        }
        self.svg_shapes.push(format!(
            r#"<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{hex}" />"#
        ));
    }

    pub fn stroke_rect(&mut self, x: i64, y: i64, w: i64, h: i64, hex: &str) {
        let rgba = parse_hex_rgba(hex);
        for px in x..(x + w) {
            self.set_pixel(px, y, rgba);
            self.set_pixel(px, y + h - 1, rgba);
        }
        for py in y..(y + h) {
            self.set_pixel(x, py, rgba);
            self.set_pixel(x + w - 1, py, rgba);
        }
        self.svg_shapes.push(format!(
            r#"<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="none" stroke="{hex}" stroke-width="1" />"#
        ));
    }

    pub fn draw_line(&mut self, mut x0: i64, mut y0: i64, x1: i64, y1: i64, hex: &str) {
        let rgba = parse_hex_rgba(hex);
        let sx0 = x0;
        let sy0 = y0;
        let dx = (x1 - x0).abs();
        let sx = if x0 < x1 { 1 } else { -1 };
        let dy = -(y1 - y0).abs();
        let sy = if y0 < y1 { 1 } else { -1 };
        let mut err = dx + dy;
        loop {
            self.set_pixel(x0, y0, rgba);
            if x0 == x1 && y0 == y1 {
                break;
            }
            let e2 = 2 * err;
            if e2 >= dy {
                err += dy;
                x0 += sx;
            }
            if e2 <= dx {
                err += dx;
                y0 += sy;
            }
        }
        self.svg_shapes.push(format!(
            r#"<line x1="{sx0}" y1="{sy0}" x2="{x1}" y2="{y1}" stroke="{hex}" stroke-width="1" />"#
        ));
    }

    pub fn fill_circle(&mut self, cx: i64, cy: i64, radius: i64, hex: &str) {
        let rgba = parse_hex_rgba(hex);
        let r2 = radius * radius;
        for dy in -radius..=radius {
            for dx in -radius..=radius {
                if dx * dx + dy * dy <= r2 {
                    self.set_pixel(cx + dx, cy + dy, rgba);
                }
            }
        }
        self.svg_shapes.push(format!(
            r#"<circle cx="{cx}" cy="{cy}" r="{radius}" fill="{hex}" />"#
        ));
    }

    pub fn draw_text(&mut self, x: i64, y: i64, text: &str, hex: &str, scale: i64) {
        let sc = scale.clamp(1, 8);
        let rgba = parse_hex_rgba(hex);
        let mut cursor_x = x;
        for ch in text.chars() {
            let glyph = glyph_5x7(ch);
            for (row, bits) in glyph.iter().enumerate() {
                for col in 0..5 {
                    if (bits >> (4 - col)) & 1 == 1 {
                        for sy in 0..sc {
                            for sx in 0..sc {
                                self.set_pixel(
                                    cursor_x + col * sc + sx,
                                    y + (row as i64) * sc + sy,
                                    rgba,
                                );
                            }
                        }
                    }
                }
            }
            cursor_x += 6 * sc;
        }
        let escaped = text
            .replace('&', "&amp;")
            .replace('<', "&lt;")
            .replace('>', "&gt;");
        self.svg_shapes.push(format!(
            r#"<text x="{x}" y="{}" fill="{hex}" font-family="monospace" font-size="{}">{escaped}</text>"#,
            y + 7 * sc,
            8 * sc
        ));
    }

    pub fn encode_png(&self) -> Vec<u8> {
        let mut out = Vec::new();
        // PNG 8-byte signature
        out.extend_from_slice(&[137, 80, 78, 71, 13, 10, 26, 10]);

        // IHDR: width, height, bit_depth=8, color_type=6 (RGBA), compression=0, filter=0, interlace=0
        let mut ihdr = Vec::with_capacity(13);
        ihdr.extend_from_slice(&(self.width as u32).to_be_bytes());
        ihdr.extend_from_slice(&(self.height as u32).to_be_bytes());
        ihdr.extend_from_slice(&[8, 6, 0, 0, 0]);
        write_png_chunk(&mut out, b"IHDR", &ihdr);

        // Scanlines: 1 filter byte (0 = None) + width * 4 RGBA bytes per row
        let row_bytes = self.width * 4;
        let mut raw = Vec::with_capacity(self.height * (1 + row_bytes));
        for y in 0..self.height {
            raw.push(0u8);
            let start = y * row_bytes;
            raw.extend_from_slice(&self.pixels[start..start + row_bytes]);
        }
        let idat = zlib_compress(&raw);
        write_png_chunk(&mut out, b"IDAT", &idat);
        write_png_chunk(&mut out, b"IEND", &[]);
        out
    }

    pub fn encode_svg(&self) -> String {
        let mut s = format!(
            r#"<svg xmlns="http://www.w3.org/2000/svg" width="{}" height="{}" viewBox="0 0 {} {}">"#,
            self.width, self.height, self.width, self.height
        );
        s.push_str(&format!(
            r#"<rect width="100%" height="100%" fill="{}" />"#,
            self.bg_hex
        ));
        for shape in &self.svg_shapes {
            s.push_str(shape);
        }
        s.push_str("</svg>");
        s
    }
}

fn write_png_chunk(out: &mut Vec<u8>, chunk_type: &[u8; 4], data: &[u8]) {
    out.extend_from_slice(&(data.len() as u32).to_be_bytes());
    out.extend_from_slice(chunk_type);
    out.extend_from_slice(data);
    let mut crc_input = Vec::with_capacity(4 + data.len());
    crc_input.extend_from_slice(chunk_type);
    crc_input.extend_from_slice(data);
    out.extend_from_slice(&crc32(&crc_input).to_be_bytes());
}

pub fn image_create(width: i64, height: i64, bg_hex: &str) -> i64 {
    let id = NEXT_IMAGE_ID.fetch_add(1, Ordering::SeqCst);
    let mut guard = images().lock().unwrap_or_else(|e| e.into_inner());
    guard.insert(
        id,
        RgbaCanvas::new(width.max(1) as usize, height.max(1) as usize, bg_hex),
    );
    id
}

pub fn image_fill_rect(handle: i64, x: i64, y: i64, w: i64, h: i64, hex: &str) -> bool {
    let mut guard = images().lock().unwrap_or_else(|e| e.into_inner());
    if let Some(c) = guard.get_mut(&handle) {
        c.fill_rect(x, y, w, h, hex);
        true
    } else {
        false
    }
}

pub fn image_draw_line(handle: i64, x0: i64, y0: i64, x1: i64, y1: i64, hex: &str) -> bool {
    let mut guard = images().lock().unwrap_or_else(|e| e.into_inner());
    if let Some(c) = guard.get_mut(&handle) {
        c.draw_line(x0, y0, x1, y1, hex);
        true
    } else {
        false
    }
}

pub fn image_fill_circle(handle: i64, cx: i64, cy: i64, r: i64, hex: &str) -> bool {
    let mut guard = images().lock().unwrap_or_else(|e| e.into_inner());
    if let Some(c) = guard.get_mut(&handle) {
        c.fill_circle(cx, cy, r, hex);
        true
    } else {
        false
    }
}

pub fn image_draw_text(handle: i64, x: i64, y: i64, text: &str, hex: &str, scale: i64) -> bool {
    let mut guard = images().lock().unwrap_or_else(|e| e.into_inner());
    if let Some(c) = guard.get_mut(&handle) {
        c.draw_text(x, y, text, hex, scale);
        true
    } else {
        false
    }
}

pub fn image_encode_png_b64(handle: i64) -> Result<String, String> {
    let guard = images().lock().unwrap_or_else(|e| e.into_inner());
    let canvas = guard
        .get(&handle)
        .ok_or_else(|| format!("unknown image handle {handle}"))?;
    Ok(base64_encode(&canvas.encode_png()))
}

pub fn image_encode_svg(handle: i64) -> Result<String, String> {
    let guard = images().lock().unwrap_or_else(|e| e.into_inner());
    let canvas = guard
        .get(&handle)
        .ok_or_else(|| format!("unknown image handle {handle}"))?;
    Ok(canvas.encode_svg())
}

pub fn image_close(handle: i64) -> bool {
    let mut guard = images().lock().unwrap_or_else(|e| e.into_inner());
    guard.remove(&handle).is_some()
}

// =========================================================================
// 16-bit PCM RIFF WAV synthesizer
// =========================================================================

pub fn audio_sine_wav_bytes(freq_hz: f64, duration_ms: i64, sample_rate: i64) -> Vec<u8> {
    synthesize_wav(freq_hz, duration_ms, sample_rate, false)
}

pub fn audio_square_wav_bytes(freq_hz: f64, duration_ms: i64, sample_rate: i64) -> Vec<u8> {
    synthesize_wav(freq_hz, duration_ms, sample_rate, true)
}

fn synthesize_wav(freq_hz: f64, duration_ms: i64, sample_rate: i64, square: bool) -> Vec<u8> {
    let sr = sample_rate.clamp(8000, 96000) as u32;
    let ms = duration_ms.clamp(1, 30_000) as u64;
    let num_samples = ((sr as u64 * ms) / 1000).max(1) as usize;
    let data_bytes = (num_samples * 2) as u32;
    let mut out = Vec::with_capacity(44 + data_bytes as usize);
    out.extend_from_slice(b"RIFF");
    out.extend_from_slice(&(36 + data_bytes).to_le_bytes());
    out.extend_from_slice(b"WAVE");
    out.extend_from_slice(b"fmt ");
    out.extend_from_slice(&16u32.to_le_bytes()); // PCM chunk size
    out.extend_from_slice(&1u16.to_le_bytes()); // PCM format
    out.extend_from_slice(&1u16.to_le_bytes()); // Mono
    out.extend_from_slice(&sr.to_le_bytes());
    out.extend_from_slice(&(sr * 2).to_le_bytes()); // byte rate
    out.extend_from_slice(&2u16.to_le_bytes()); // block align
    out.extend_from_slice(&16u16.to_le_bytes()); // bits per sample
    out.extend_from_slice(b"data");
    out.extend_from_slice(&data_bytes.to_le_bytes());
    let amp = 0.5 * i16::MAX as f64;
    for i in 0..num_samples {
        let t = i as f64 / sr as f64;
        let phase = (2.0 * std::f64::consts::PI * freq_hz * t).sin();
        let sample = if square {
            if phase >= 0.0 { amp } else { -amp }
        } else {
            phase * amp
        };
        out.extend_from_slice(&(sample as i16).to_le_bytes());
    }
    out
}

pub fn audio_sine_wav_b64(freq_hz: f64, duration_ms: i64, sample_rate: i64) -> String {
    base64_encode(&audio_sine_wav_bytes(freq_hz, duration_ms, sample_rate))
}

pub fn audio_square_wav_b64(freq_hz: f64, duration_ms: i64, sample_rate: i64) -> String {
    base64_encode(&audio_square_wav_bytes(freq_hz, duration_ms, sample_rate))
}

// =========================================================================
// Color utilities
// =========================================================================

pub fn parse_hex_rgba(hex: &str) -> [u8; 4] {
    let s = hex.trim().trim_start_matches('#');
    let bytes = s.as_bytes();
    let hex_byte = |hi: u8, lo: u8| -> u8 {
        let n = |b: u8| match b {
            b'0'..=b'9' => b - b'0',
            b'a'..=b'f' => b - b'a' + 10,
            b'A'..=b'F' => b - b'A' + 10,
            _ => 0,
        };
        (n(hi) << 4) | n(lo)
    };
    match bytes.len() {
        3 => [
            hex_byte(bytes[0], bytes[0]),
            hex_byte(bytes[1], bytes[1]),
            hex_byte(bytes[2], bytes[2]),
            255,
        ],
        6 => [
            hex_byte(bytes[0], bytes[1]),
            hex_byte(bytes[2], bytes[3]),
            hex_byte(bytes[4], bytes[5]),
            255,
        ],
        8 => [
            hex_byte(bytes[0], bytes[1]),
            hex_byte(bytes[2], bytes[3]),
            hex_byte(bytes[4], bytes[5]),
            hex_byte(bytes[6], bytes[7]),
        ],
        _ => [24, 24, 27, 255],
    }
}

pub fn rgb_to_hex(r: i64, g: i64, b: i64) -> String {
    format!(
        "#{:02x}{:02x}{:02x}",
        r.clamp(0, 255),
        g.clamp(0, 255),
        b.clamp(0, 255)
    )
}

pub fn hex_to_rgb_json(hex: &str) -> String {
    let [r, g, b, a] = parse_hex_rgba(hex);
    let obj = vec![
        ("r".to_string(), JsonValue::Int(r as i64)),
        ("g".to_string(), JsonValue::Int(g as i64)),
        ("b".to_string(), JsonValue::Int(b as i64)),
        ("a".to_string(), JsonValue::Int(a as i64)),
    ];
    format_json(&JsonValue::Object(obj))
}

pub fn hsl_to_hex(h: f64, s: f64, l: f64) -> String {
    let h = ((h % 360.0) + 360.0) % 360.0;
    let s = s.clamp(0.0, 1.0);
    let l = l.clamp(0.0, 1.0);
    let c = (1.0 - (2.0 * l - 1.0).abs()) * s;
    let x = c * (1.0 - ((h / 60.0) % 2.0 - 1.0).abs());
    let m = l - c / 2.0;
    let (r1, g1, b1) = match h as i32 {
        0..=59 => (c, x, 0.0),
        60..=119 => (x, c, 0.0),
        120..=179 => (0.0, c, x),
        180..=239 => (0.0, x, c),
        240..=299 => (x, 0.0, c),
        _ => (c, 0.0, x),
    };
    rgb_to_hex(
        ((r1 + m) * 255.0).round() as i64,
        ((g1 + m) * 255.0).round() as i64,
        ((b1 + m) * 255.0).round() as i64,
    )
}

pub fn blend_hex(a: &str, b: &str, t: f64) -> String {
    let ca = parse_hex_rgba(a);
    let cb = parse_hex_rgba(b);
    let t = t.clamp(0.0, 1.0);
    let lerp = |u: u8, v: u8| ((u as f64) * (1.0 - t) + (v as f64) * t).round() as i64;
    rgb_to_hex(lerp(ca[0], cb[0]), lerp(ca[1], cb[1]), lerp(ca[2], cb[2]))
}

pub fn contrast_ratio(a: &str, b: &str) -> f64 {
    let lum = |hex: &str| {
        let [r, g, b, _] = parse_hex_rgba(hex);
        let lin = |u: u8| {
            let v = u as f64 / 255.0;
            if v <= 0.03928 {
                v / 12.92
            } else {
                ((v + 0.055) / 1.055).powf(2.4)
            }
        };
        0.2126 * lin(r) + 0.7152 * lin(g) + 0.0722 * lin(b)
    };
    let la = lum(a);
    let lb = lum(b);
    let (hi, lo) = if la > lb { (la, lb) } else { (lb, la) };
    (hi + 0.05) / (lo + 0.05)
}

// =========================================================================
// Crisp built-in 5x7 ASCII bitmap font
// =========================================================================

fn glyph_5x7(ch: char) -> [u8; 7] {
    match ch.to_ascii_uppercase() {
        'A' => [0b01110, 0b10001, 0b10001, 0b11111, 0b10001, 0b10001, 0b10001],
        'B' => [0b11110, 0b10001, 0b10001, 0b11110, 0b10001, 0b10001, 0b11110],
        'C' => [0b01110, 0b10001, 0b10000, 0b10000, 0b10000, 0b10001, 0b01110],
        'D' => [0b11110, 0b10001, 0b10001, 0b10001, 0b10001, 0b10001, 0b11110],
        'E' => [0b11111, 0b10000, 0b10000, 0b11110, 0b10000, 0b10000, 0b11111],
        'F' => [0b11111, 0b10000, 0b10000, 0b11110, 0b10000, 0b10000, 0b10000],
        'G' => [0b01110, 0b10001, 0b10000, 0b10111, 0b10001, 0b10001, 0b01111],
        'H' => [0b10001, 0b10001, 0b10001, 0b11111, 0b10001, 0b10001, 0b10001],
        'I' => [0b01110, 0b00100, 0b00100, 0b00100, 0b00100, 0b00100, 0b01110],
        'J' => [0b00111, 0b00010, 0b00010, 0b00010, 0b10010, 0b10010, 0b01100],
        'K' => [0b10001, 0b10010, 0b10100, 0b11000, 0b10100, 0b10010, 0b10001],
        'L' => [0b10000, 0b10000, 0b10000, 0b10000, 0b10000, 0b10000, 0b11111],
        'M' => [0b10001, 0b11011, 0b10101, 0b10101, 0b10001, 0b10001, 0b10001],
        'N' => [0b10001, 0b11001, 0b10101, 0b10011, 0b10001, 0b10001, 0b10001],
        'O' => [0b01110, 0b10001, 0b10001, 0b10001, 0b10001, 0b10001, 0b01110],
        'P' => [0b11110, 0b10001, 0b10001, 0b11110, 0b10000, 0b10000, 0b10000],
        'Q' => [0b01110, 0b10001, 0b10001, 0b10001, 0b10101, 0b10010, 0b01101],
        'R' => [0b11110, 0b10001, 0b10001, 0b11110, 0b10100, 0b10010, 0b10001],
        'S' => [0b01111, 0b10000, 0b10000, 0b01110, 0b00001, 0b00001, 0b11110],
        'T' => [0b11111, 0b00100, 0b00100, 0b00100, 0b00100, 0b00100, 0b00100],
        'U' => [0b10001, 0b10001, 0b10001, 0b10001, 0b10001, 0b10001, 0b01110],
        'V' => [0b10001, 0b10001, 0b10001, 0b10001, 0b10001, 0b01010, 0b00100],
        'W' => [0b10001, 0b10001, 0b10001, 0b10101, 0b10101, 0b11011, 0b10001],
        'X' => [0b10001, 0b10001, 0b01010, 0b00100, 0b01010, 0b10001, 0b10001],
        'Y' => [0b10001, 0b10001, 0b01010, 0b00100, 0b00100, 0b00100, 0b00100],
        'Z' => [0b11111, 0b00001, 0b00010, 0b00100, 0b01000, 0b10000, 0b11111],
        '0' => [0b01110, 0b10001, 0b10011, 0b10101, 0b11001, 0b10001, 0b01110],
        '1' => [0b00100, 0b01100, 0b00100, 0b00100, 0b00100, 0b00100, 0b01110],
        '2' => [0b01110, 0b10001, 0b00001, 0b00110, 0b01000, 0b10000, 0b11111],
        '3' => [0b11110, 0b00001, 0b00001, 0b01110, 0b00001, 0b00001, 0b11110],
        '4' => [0b00010, 0b00110, 0b01010, 0b10010, 0b11111, 0b00010, 0b00010],
        '5' => [0b11111, 0b10000, 0b11110, 0b00001, 0b00001, 0b10001, 0b01110],
        '6' => [0b01110, 0b10000, 0b11110, 0b10001, 0b10001, 0b10001, 0b01110],
        '7' => [0b11111, 0b00001, 0b00010, 0b00100, 0b01000, 0b01000, 0b01000],
        '8' => [0b01110, 0b10001, 0b10001, 0b01110, 0b10001, 0b10001, 0b01110],
        '9' => [0b01110, 0b10001, 0b10001, 0b01111, 0b00001, 0b00010, 0b01100],
        ':' => [0b00000, 0b00100, 0b00100, 0b00000, 0b00100, 0b00100, 0b00000],
        '.' => [0b00000, 0b00000, 0b00000, 0b00000, 0b00000, 0b00100, 0b00100],
        '-' => [0b00000, 0b00000, 0b00000, 0b11111, 0b00000, 0b00000, 0b00000],
        '+' => [0b00000, 0b00100, 0b00100, 0b11111, 0b00100, 0b00100, 0b00000],
        '/' => [0b00001, 0b00010, 0b00100, 0b00100, 0b01000, 0b10000, 0b00000],
        '!' => [0b00100, 0b00100, 0b00100, 0b00100, 0b00100, 0b00000, 0b00100],
        ' ' => [0; 7],
        _ => [0b11111, 0b10001, 0b10001, 0b10001, 0b10001, 0b10001, 0b11111],
    }
}
