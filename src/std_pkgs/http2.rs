//! Pure-Rust, zero-dependency, `#![forbid(unsafe_code)]` RFC 9113 HTTP/2 binary framing
//! and RFC 7541 HPACK header compression engine (`clarity:http` & `clarity:grpc`).

use std::collections::{BTreeMap, VecDeque};
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::OnceLock;
use std::time::Duration;

use crate::lsp::json::{JsonValue, parse_json};
use crate::std_pkgs::json::format_json;
use crate::std_pkgs::tls::{
    CipherPolicy, ServerIdentity, TlsStream, TlsVerifyMode, split_https_authority,
};
pub use crate::std_pkgs::tls::drain_and_close;
use crate::std_pkgs::x509::CertKey;
use crate::std_pkgs::{base64_decode, base64_encode};

pub const H2_PREFACE: &[u8] = b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n";

pub const FRAME_DATA: u8 = 0x0;
pub const FRAME_HEADERS: u8 = 0x1;
pub const FRAME_RST_STREAM: u8 = 0x3;
pub const FRAME_SETTINGS: u8 = 0x4;
pub const FRAME_PING: u8 = 0x6;
pub const FRAME_GOAWAY: u8 = 0x7;
pub const FRAME_WINDOW_UPDATE: u8 = 0x8;
pub const FRAME_CONTINUATION: u8 = 0x9;

pub const FLAG_END_STREAM: u8 = 0x1;
pub const FLAG_ACK: u8 = 0x1;
pub const FLAG_END_HEADERS: u8 = 0x4;
pub const FLAG_PADDED: u8 = 0x8;
pub const FLAG_PRIORITY: u8 = 0x20;

/// RFC 9113 §6.5.2 defaults, which apply until the peer's SETTINGS arrive.
const DEFAULT_MAX_FRAME_SIZE: usize = 16_384;
const DEFAULT_WINDOW_SIZE: i64 = 65_535;
const MAX_HEADER_BLOCK: usize = 1024 * 1024;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct H2Frame {
    pub frame_type: u8,
    pub flags: u8,
    pub stream_id: u32,
    pub payload: Vec<u8>,
}

impl H2Frame {
    pub fn encode(&self) -> Vec<u8> {
        let len = self.payload.len();
        let mut out = Vec::with_capacity(9 + len);
        out.push(((len >> 16) & 0xff) as u8);
        out.push(((len >> 8) & 0xff) as u8);
        out.push((len & 0xff) as u8);
        out.push(self.frame_type);
        out.push(self.flags);
        out.extend_from_slice(&(self.stream_id & 0x7fff_ffff).to_be_bytes());
        out.extend_from_slice(&self.payload);
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<(Self, usize), String> {
        if bytes.len() < 9 {
            return Err("truncated HTTP/2 frame header".to_string());
        }
        let len = ((bytes[0] as usize) << 16) | ((bytes[1] as usize) << 8) | (bytes[2] as usize);
        if bytes.len() < 9 + len {
            return Err("truncated HTTP/2 frame payload".to_string());
        }
        let frame_type = bytes[3];
        let flags = bytes[4];
        let stream_id =
            u32::from_be_bytes([bytes[5], bytes[6], bytes[7], bytes[8]]) & 0x7fff_ffff;
        Ok((
            Self {
                frame_type,
                flags,
                stream_id,
                payload: bytes[9..9 + len].to_vec(),
            },
            9 + len,
        ))
    }

    pub fn read_from<R: Read>(stream: &mut R) -> Result<Self, String> {
        let mut hdr = [0u8; 9];
        stream
            .read_exact(&mut hdr)
            .map_err(|e| format!("h2 read header failed: {e}"))?;
        let len = ((hdr[0] as usize) << 16) | ((hdr[1] as usize) << 8) | (hdr[2] as usize);
        if len > 16 * 1024 * 1024 {
            return Err(format!("h2 frame length {len} exceeds maximum"));
        }
        let mut payload = vec![0u8; len];
        if len > 0 {
            stream
                .read_exact(&mut payload)
                .map_err(|e| format!("h2 read payload failed: {e}"))?;
        }
        let stream_id = u32::from_be_bytes([hdr[5], hdr[6], hdr[7], hdr[8]]) & 0x7fff_ffff;
        Ok(Self {
            frame_type: hdr[3],
            flags: hdr[4],
            stream_id,
            payload,
        })
    }

    pub fn write_to<W: Write>(&self, stream: &mut W) -> Result<(), String> {
        stream
            .write_all(&self.encode())
            .map_err(|e| format!("h2 write frame failed: {e}"))
    }

    fn has(&self, flag: u8) -> bool {
        self.flags & flag != 0
    }

    /// The DATA or HEADERS payload without padding and priority fields.
    fn content(&self) -> Result<&[u8], String> {
        let malformed = || "malformed HTTP/2 frame padding".to_string();
        let mut content = self.payload.as_slice();
        if self.has(FLAG_PADDED) {
            let (pad_len, rest) = content.split_first().ok_or_else(malformed)?;
            let end = rest
                .len()
                .checked_sub(*pad_len as usize)
                .ok_or_else(malformed)?;
            content = &rest[..end];
        }
        if self.frame_type == FRAME_HEADERS && self.has(FLAG_PRIORITY) {
            content = content.get(5..).ok_or_else(malformed)?;
        }
        Ok(content)
    }

    /// The complete header block that starts at this HEADERS frame. CONTINUATION frames must
    /// follow immediately (RFC 9113 §6.10), so they are read here.
    fn read_header_block<R: Read>(&self, stream: &mut R) -> Result<Vec<u8>, String> {
        let mut block = self.content()?.to_vec();
        let mut complete = self.has(FLAG_END_HEADERS);
        while !complete {
            let next = H2Frame::read_from(stream)?;
            if next.frame_type != FRAME_CONTINUATION || next.stream_id != self.stream_id {
                return Err("expected an HTTP/2 CONTINUATION frame".to_string());
            }
            block.extend_from_slice(&next.payload);
            if block.len() > MAX_HEADER_BLOCK {
                return Err("HTTP/2 header block is too large".to_string());
            }
            complete = next.has(FLAG_END_HEADERS);
        }
        Ok(block)
    }

    /// Answers SETTINGS and PING frames. Returns false for any other frame.
    fn acknowledge<W: Write>(&self, stream: &mut W) -> Result<bool, String> {
        let payload = match self.frame_type {
            FRAME_SETTINGS => Vec::new(),
            FRAME_PING => self.payload.clone(),
            _ => return Ok(false),
        };
        if !self.has(FLAG_ACK) {
            H2Frame {
                frame_type: self.frame_type,
                flags: FLAG_ACK,
                stream_id: 0,
                payload,
            }
            .write_to(stream)?;
            let _ = stream.flush();
        }
        Ok(true)
    }
}

// ============================================================================
// RFC 7541 HPACK Static Table + Encoder / Decoder
// ============================================================================

const HPACK_STATIC: [(&str, &str); 61] = [
    (":authority", ""),
    (":method", "GET"),
    (":method", "POST"),
    (":path", "/"),
    (":path", "/index.html"),
    (":scheme", "http"),
    (":scheme", "https"),
    (":status", "200"),
    (":status", "204"),
    (":status", "206"),
    (":status", "304"),
    (":status", "400"),
    (":status", "404"),
    (":status", "500"),
    ("accept-charset", ""),
    ("accept-encoding", "gzip, deflate"),
    ("accept-language", ""),
    ("accept-ranges", ""),
    ("accept", ""),
    ("access-control-allow-origin", ""),
    ("age", ""),
    ("allow", ""),
    ("authorization", ""),
    ("cache-control", ""),
    ("content-disposition", ""),
    ("content-encoding", ""),
    ("content-language", ""),
    ("content-length", ""),
    ("content-location", ""),
    ("content-range", ""),
    ("content-type", ""),
    ("cookie", ""),
    ("date", ""),
    ("etag", ""),
    ("expect", ""),
    ("expires", ""),
    ("from", ""),
    ("host", ""),
    ("if-match", ""),
    ("if-modified-since", ""),
    ("if-none-match", ""),
    ("if-range", ""),
    ("if-unmodified-since", ""),
    ("last-modified", ""),
    ("link", ""),
    ("location", ""),
    ("max-forwards", ""),
    ("proxy-authenticate", ""),
    ("proxy-authorization", ""),
    ("range", ""),
    ("referer", ""),
    ("refresh", ""),
    ("retry-after", ""),
    ("server", ""),
    ("set-cookie", ""),
    ("strict-transport-security", ""),
    ("transfer-encoding", ""),
    ("user-agent", ""),
    ("vary", ""),
    ("via", ""),
    ("www-authenticate", ""),
];

fn encode_hpack_int(out: &mut Vec<u8>, prefix_bits: u8, prefix_mask: u8, value: usize) {
    let max_prefix = (1usize << prefix_bits) - 1;
    if value < max_prefix {
        out.push(prefix_mask | (value as u8));
    } else {
        out.push(prefix_mask | (max_prefix as u8));
        let mut rem = value - max_prefix;
        while rem >= 128 {
            out.push(((rem & 0x7f) as u8) | 0x80);
            rem >>= 7;
        }
        out.push(rem as u8);
    }
}

fn decode_hpack_int(buf: &[u8], pos: &mut usize, prefix_bits: u8) -> Result<usize, String> {
    if *pos >= buf.len() {
        return Err("truncated HPACK integer".to_string());
    }
    let max_prefix = (1usize << prefix_bits) - 1;
    let mut val = (buf[*pos] as usize) & max_prefix;
    *pos += 1;
    if val < max_prefix {
        return Ok(val);
    }
    let mut shift = 0usize;
    loop {
        if *pos >= buf.len() {
            return Err("truncated HPACK varint".to_string());
        }
        let b = buf[*pos] as usize;
        *pos += 1;
        val += (b & 0x7f) << shift;
        if (b & 0x80) == 0 {
            return Ok(val);
        }
        shift += 7;
        if shift > 28 {
            return Err("HPACK integer overflow".to_string());
        }
    }
}

fn encode_hpack_str(out: &mut Vec<u8>, s: &str) {
    encode_hpack_int(out, 7, 0x00, s.len());
    out.extend_from_slice(s.as_bytes());
}

fn decode_hpack_str(buf: &[u8], pos: &mut usize) -> Result<String, String> {
    if *pos >= buf.len() {
        return Err("truncated HPACK string".to_string());
    }
    let huffman = (buf[*pos] & 0x80) != 0;
    let len = decode_hpack_int(buf, pos, 7)?;
    if *pos + len > buf.len() {
        return Err("truncated HPACK string payload".to_string());
    }
    let raw = &buf[*pos..*pos + len];
    *pos += len;
    if huffman {
        return Ok(String::from_utf8_lossy(&decode_huffman(raw)?).into_owned());
    }
    Ok(String::from_utf8_lossy(raw).into_owned())
}

/// RFC 7541 Appendix B code lengths for symbols 0-255 and EOS (256). The code is canonical, so
/// the codes follow from the lengths.
const HUFFMAN_CODE_LENGTHS: [u8; 257] = [
    13, 23, 28, 28, 28, 28, 28, 28, 28, 24, 30, 28, 28, 30, 28, 28,
    28, 28, 28, 28, 28, 28, 30, 28, 28, 28, 28, 28, 28, 28, 28, 28,
    6, 10, 10, 12, 13, 6, 8, 11, 10, 10, 8, 11, 8, 6, 6, 6,
    5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 7, 8, 15, 6, 12, 10,
    13, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
    7, 7, 7, 7, 7, 7, 7, 7, 8, 7, 8, 13, 19, 13, 14, 6,
    15, 5, 6, 5, 6, 5, 6, 6, 6, 5, 7, 7, 6, 6, 6, 5,
    6, 7, 6, 5, 5, 6, 7, 7, 7, 7, 7, 15, 11, 14, 13, 28,
    20, 22, 20, 20, 22, 22, 22, 23, 22, 23, 23, 23, 23, 23, 24, 23,
    24, 24, 22, 23, 24, 23, 23, 23, 23, 21, 22, 23, 22, 23, 23, 24,
    22, 21, 20, 22, 22, 23, 23, 21, 23, 22, 22, 24, 21, 22, 23, 23,
    21, 21, 22, 21, 23, 22, 23, 23, 20, 22, 22, 22, 23, 22, 22, 23,
    26, 26, 20, 19, 22, 23, 22, 25, 26, 26, 26, 27, 27, 26, 24, 25,
    19, 21, 26, 27, 27, 26, 27, 24, 21, 21, 26, 26, 28, 27, 27, 27,
    20, 24, 20, 21, 22, 21, 21, 23, 22, 22, 25, 25, 24, 24, 26, 23,
    26, 27, 26, 26, 27, 27, 27, 27, 27, 28, 27, 27, 27, 27, 27, 26,
    30,
];

/// Maps `(code length, code)` to its symbol.
fn huffman_symbols() -> &'static BTreeMap<(u8, u32), u16> {
    static SYMBOLS: OnceLock<BTreeMap<(u8, u32), u16>> = OnceLock::new();
    SYMBOLS.get_or_init(|| {
        let mut by_length: Vec<(u8, u16)> = HUFFMAN_CODE_LENGTHS
            .iter()
            .enumerate()
            .map(|(symbol, &len)| (len, symbol as u16))
            .collect();
        by_length.sort_unstable();
        let mut symbols = BTreeMap::new();
        let mut code = 0u32;
        let mut previous_len = by_length[0].0;
        for (len, symbol) in by_length {
            code <<= len - previous_len;
            symbols.insert((len, code), symbol);
            code += 1;
            previous_len = len;
        }
        symbols
    })
}

fn decode_huffman(raw: &[u8]) -> Result<Vec<u8>, String> {
    let symbols = huffman_symbols();
    let mut out = Vec::with_capacity(raw.len() * 2);
    let (mut code, mut len) = (0u32, 0u8);
    for byte in raw {
        for shift in (0..8).rev() {
            code = (code << 1) | ((byte >> shift) & 1) as u32;
            len += 1;
            if let Some(&symbol) = symbols.get(&(len, code)) {
                let byte = u8::try_from(symbol)
                    .map_err(|_| "HPACK Huffman string contains EOS".to_string())?;
                out.push(byte);
                (code, len) = (0, 0);
            } else if len >= 30 {
                return Err("invalid HPACK Huffman code".to_string());
            }
        }
    }
    // Padding is at most 7 bits, all ones.
    if len > 7 || code != (1u32 << len) - 1 {
        return Err("invalid HPACK Huffman padding".to_string());
    }
    Ok(out)
}

pub fn hpack_encode(headers: &[(String, String)]) -> Vec<u8> {
    let mut out = Vec::new();
    for (k, v) in headers {
        let lk = k.to_ascii_lowercase();
        if let Some(idx) = HPACK_STATIC
            .iter()
            .position(|&(sk, sv)| sk == lk && sv == v.as_str())
        {
            encode_hpack_int(&mut out, 7, 0x80, idx + 1);
        } else if let Some(idx) = HPACK_STATIC.iter().position(|&(sk, _)| sk == lk) {
            encode_hpack_int(&mut out, 4, 0x00, idx + 1);
            encode_hpack_str(&mut out, v);
        } else {
            out.push(0x00);
            encode_hpack_str(&mut out, &lk);
            encode_hpack_str(&mut out, v);
        }
    }
    out
}

/// Decodes one self-contained header block. Connections must keep an [`HpackDecoder`] instead.
pub fn hpack_decode(buf: &[u8]) -> Result<Vec<(String, String)>, String> {
    HpackDecoder::default().decode(buf)
}

/// HPACK decoding state for one direction of a connection.
pub struct HpackDecoder {
    /// Newest entry first.
    dynamic: VecDeque<(String, String)>,
    size: usize,
    max_size: usize,
}

impl Default for HpackDecoder {
    fn default() -> Self {
        Self {
            dynamic: VecDeque::new(),
            size: 0,
            max_size: Self::TABLE_SIZE_LIMIT,
        }
    }
}

impl HpackDecoder {
    /// The default SETTINGS_HEADER_TABLE_SIZE, which this implementation never changes.
    const TABLE_SIZE_LIMIT: usize = 4096;

    fn entry_size(entry: &(String, String)) -> usize {
        entry.0.len() + entry.1.len() + 32
    }

    fn lookup(&self, idx: usize) -> Result<(String, String), String> {
        if let Some((k, v)) = idx.checked_sub(1).and_then(|i| HPACK_STATIC.get(i)) {
            return Ok((k.to_string(), v.to_string()));
        }
        idx.checked_sub(HPACK_STATIC.len() + 1)
            .and_then(|i| self.dynamic.get(i))
            .cloned()
            .ok_or_else(|| format!("HPACK index {idx} out of range"))
    }

    fn evict(&mut self) {
        while self.size > self.max_size
            && let Some(oldest) = self.dynamic.pop_back()
        {
            self.size -= Self::entry_size(&oldest);
        }
    }

    fn literal(
        &self,
        buf: &[u8],
        pos: &mut usize,
        prefix_bits: u8,
    ) -> Result<(String, String), String> {
        let name = match decode_hpack_int(buf, pos, prefix_bits)? {
            0 => decode_hpack_str(buf, pos)?,
            idx => self.lookup(idx)?.0,
        };
        Ok((name, decode_hpack_str(buf, pos)?))
    }

    pub fn decode(&mut self, buf: &[u8]) -> Result<Vec<(String, String)>, String> {
        let mut pos = 0usize;
        let mut out = Vec::new();
        while pos < buf.len() {
            let b = buf[pos];
            if b & 0x80 != 0 {
                let idx = decode_hpack_int(buf, &mut pos, 7)?;
                out.push(self.lookup(idx)?);
            } else if b & 0xc0 == 0x40 {
                let entry = self.literal(buf, &mut pos, 6)?;
                self.size += Self::entry_size(&entry);
                self.dynamic.push_front(entry.clone());
                self.evict();
                out.push(entry);
            } else if b & 0xe0 == 0x20 {
                let max_size = decode_hpack_int(buf, &mut pos, 5)?;
                if max_size > Self::TABLE_SIZE_LIMIT {
                    return Err(format!("HPACK table size {max_size} exceeds the limit"));
                }
                self.max_size = max_size;
                self.evict();
            } else {
                out.push(self.literal(buf, &mut pos, 4)?);
            }
        }
        Ok(out)
    }
}

pub fn h2_frame_encode_b64(frame_type: i64, flags: i64, stream_id: i64, payload_b64: &str) -> Result<String, String> {
    let payload = if payload_b64.is_empty() {
        Vec::new()
    } else {
        base64_decode(payload_b64)?
    };
    let f = H2Frame {
        frame_type: frame_type as u8,
        flags: flags as u8,
        stream_id: stream_id.max(0) as u32,
        payload,
    };
    Ok(base64_encode(&f.encode()))
}

pub fn h2_frame_decode_json(frame_b64: &str) -> Result<String, String> {
    let raw = base64_decode(frame_b64)?;
    let (f, _) = H2Frame::decode(&raw)?;
    Ok(format_json(&JsonValue::Object(vec![
        ("type".to_string(), JsonValue::Int(f.frame_type as i64)),
        ("flags".to_string(), JsonValue::Int(f.flags as i64)),
        ("streamId".to_string(), JsonValue::Int(f.stream_id as i64)),
        (
            "payloadB64".to_string(),
            JsonValue::String(base64_encode(&f.payload)),
        ),
    ])))
}

pub fn hpack_encode_json(headers_json: &str) -> Result<String, String> {
    let val = parse_json(headers_json)?;
    let JsonValue::Object(fields) = val else {
        return Err("hpackEncode expects a JSON object of headers".to_string());
    };
    let pairs: Vec<(String, String)> = fields
        .into_iter()
        .map(|(k, v)| {
            let sv = match v {
                JsonValue::String(s) => s,
                other => format_json(&other),
            };
            (k, sv)
        })
        .collect();
    Ok(base64_encode(&hpack_encode(&pairs)))
}

pub fn hpack_decode_json(block_b64: &str) -> Result<String, String> {
    let raw = base64_decode(block_b64)?;
    let pairs = hpack_decode(&raw)?;
    let obj = pairs
        .into_iter()
        .map(|(k, v)| (k, JsonValue::String(v)))
        .collect();
    Ok(format_json(&JsonValue::Object(obj)))
}

// ============================================================================
// Live HTTP/2 Cleartext (`h2c`) Multiplexed Server & Client
// ============================================================================

/// Starts a real HTTP/2 (`h2c`) binary-framed server backed by a `clarity:http` router handle.
pub fn h2_server_start(router_id: i64, addr: &str, max_streams: i64) -> Result<String, String> {
    let listener = TcpListener::bind(addr)
        .map_err(|e| format!("failed to bind HTTP/2 server on {addr}: {e}"))?;
    let local = listener
        .local_addr()
        .map_err(|e| format!("h2 local_addr failed: {e}"))?;
    let limit = max_streams.max(1) as usize;
    std::thread::spawn(move || {
        let mut served = 0usize;
        for incoming in listener.incoming() {
            let Ok(mut stream) = incoming else { break };
            let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
            serve_h2_connection(&mut stream, router_id, &mut served, limit);
            drain_and_close(&mut stream);
            if served >= limit {
                break;
            }
        }
    });
    Ok(local.to_string())
}

fn serve_h2_connection<S: Read + Write>(
    stream: &mut S,
    router_id: i64,
    served: &mut usize,
    limit: usize,
) {
    let mut preface = [0u8; 24];
    if stream.read_exact(&mut preface).is_err() || preface != H2_PREFACE {
        return;
    }
    let _ = H2Frame {
        frame_type: FRAME_SETTINGS,
        flags: 0,
        stream_id: 0,
        payload: Vec::new(),
    }
    .write_to(stream);
    let _ = stream.flush();

    let mut decoder = HpackDecoder::default();
    let mut pending: BTreeMap<u32, (Vec<(String, String)>, Vec<u8>)> = BTreeMap::new();
    while *served < limit {
        let Ok(frame) = H2Frame::read_from(stream) else {
            break;
        };
        match frame.acknowledge(stream) {
            Ok(false) => {}
            Ok(true) => continue,
            Err(_) => break,
        }
        match frame.frame_type {
            FRAME_HEADERS => {
                let headers = frame
                    .read_header_block(stream)
                    .and_then(|block| decoder.decode(&block));
                let Ok(headers) = headers else { break };
                pending.entry(frame.stream_id).or_default().0.extend(headers);
            }
            FRAME_DATA => {
                let Ok(content) = frame.content() else { break };
                let entry = pending.entry(frame.stream_id).or_default();
                entry.1.extend_from_slice(content);
                if replenish_window(stream, &frame).is_err() {
                    break;
                }
            }
            FRAME_GOAWAY => break,
            _ => continue,
        }
        if frame.has(FLAG_END_STREAM) {
            let (headers, body) = pending.remove(&frame.stream_id).unwrap_or_default();
            dispatch_h2_stream(stream, router_id, frame.stream_id, &headers, &body);
            *served += 1;
        }
    }
}

/// Returns the flow-control credit used by a DATA frame, for the connection and the stream.
fn replenish_window<W: Write>(stream: &mut W, frame: &H2Frame) -> Result<(), String> {
    if frame.payload.is_empty() {
        return Ok(());
    }
    let increment = (frame.payload.len() as u32).to_be_bytes().to_vec();
    let mut updates = vec![0];
    if !frame.has(FLAG_END_STREAM) {
        updates.push(frame.stream_id);
    }
    for stream_id in updates {
        H2Frame {
            frame_type: FRAME_WINDOW_UPDATE,
            flags: 0,
            stream_id,
            payload: increment.clone(),
        }
        .write_to(stream)?;
    }
    stream.flush().map_err(|e| format!("h2 flush failed: {e}"))
}

fn dispatch_h2_stream<W: Write>(
    stream: &mut W,
    router_id: i64,
    stream_id: u32,
    req_hdrs: &[(String, String)],
    body: &[u8],
) {
    let method = req_hdrs
        .iter()
        .find(|(k, _)| k == ":method")
        .map(|(_, v)| v.as_str())
        .unwrap_or("GET");
    let path = req_hdrs
        .iter()
        .find(|(k, _)| k == ":path")
        .map(|(_, v)| v.as_str())
        .unwrap_or("/");
    let body_str = String::from_utf8_lossy(body);
    let resp = crate::std_pkgs::http::router_dispatch(router_id, method, path, &body_str);
    let resp_hdrs = vec![
        (":status".to_string(), resp.status.to_string()),
        ("content-type".to_string(), resp.content_type),
    ];
    let _ = H2Frame {
        frame_type: FRAME_HEADERS,
        flags: FLAG_END_HEADERS,
        stream_id,
        payload: hpack_encode(&resp_hdrs),
    }
    .write_to(stream);
    let mut chunks = resp.body.as_bytes().chunks(DEFAULT_MAX_FRAME_SIZE).peekable();
    if chunks.peek().is_none() {
        let _ = write_data_frame(stream, stream_id, &[], true);
    }
    while let Some(chunk) = chunks.next() {
        let _ = write_data_frame(stream, stream_id, chunk, chunks.peek().is_none());
    }
    let _ = stream.flush();
}

fn write_data_frame<W: Write>(
    stream: &mut W,
    stream_id: u32,
    data: &[u8],
    end_stream: bool,
) -> Result<(), String> {
    H2Frame {
        frame_type: FRAME_DATA,
        flags: if end_stream { FLAG_END_STREAM } else { 0 },
        stream_id,
        payload: data.to_vec(),
    }
    .write_to(stream)
}

/// Starts a real HTTP/2 over RFC 8446 TLS 1.3 (`h2` with ALPN `"h2"`) server
/// backed by a `clarity:http` router handle.
pub fn h2s_server_start(router_id: i64, addr: &str, max_streams: i64) -> Result<String, String> {
    serve_h2s(router_id, addr, max_streams, ServerIdentity::self_signed_localhost()?)
}

/// Starts an HTTP/2 TLS 1.3 server that presents `chain_der` (leaf first).
pub fn h2s_server_start_with_chain(
    router_id: i64,
    addr: &str,
    max_streams: i64,
    chain_der: Vec<Vec<u8>>,
    key_kind_and_seed: CertKey,
    prefer_aes_gcm: bool,
) -> Result<String, String> {
    let identity = ServerIdentity {
        chain_der,
        key: key_kind_and_seed,
        cipher_policy: CipherPolicy::from_prefer_aes_gcm(prefer_aes_gcm),
        client_cas: None,
    };
    serve_h2s(router_id, addr, max_streams, identity)
}

/// Starts an HTTP/2 over TLS 1.3 server that negotiates only `cipher_suite`: `0x1301`, `0x1302`,
/// or `0x1303`.
pub fn h2s_server_start_with_cipher(
    router_id: i64,
    addr: &str,
    max_streams: i64,
    chain_der: Vec<Vec<u8>>,
    key: CertKey,
    cipher_suite: u16,
) -> Result<String, String> {
    let identity = ServerIdentity {
        chain_der,
        key,
        cipher_policy: CipherPolicy::only_code(cipher_suite)?,
        client_cas: None,
    };
    serve_h2s(router_id, addr, max_streams, identity)
}

fn serve_h2s(
    router_id: i64,
    addr: &str,
    max_streams: i64,
    identity: ServerIdentity,
) -> Result<String, String> {
    let listener = TcpListener::bind(addr)
        .map_err(|e| format!("failed to bind HTTP/2 TLS server on {addr}: {e}"))?;
    let local = listener
        .local_addr()
        .map_err(|e| format!("h2s local_addr failed: {e}"))?;
    let limit = max_streams.max(1) as usize;
    std::thread::spawn(move || {
        let mut served = 0usize;
        for incoming in listener.incoming() {
            let Ok(tcp) = incoming else { break };
            if let Ok(mut tls) = TlsStream::accept_with_identity(tcp, &identity, Some("h2")) {
                serve_h2_connection(&mut tls, router_id, &mut served, limit);
                tls.finish_serving();
            }
            if served >= limit {
                break;
            }
        }
    });
    Ok(format!("https://{local}"))
}

/// The peer's SETTINGS values that limit what this client may send.
struct SendLimits {
    connection_window: i64,
    stream_window: i64,
    initial_window: i64,
    max_frame_size: usize,
}

impl SendLimits {
    fn apply_settings(&mut self, payload: &[u8]) {
        for setting in payload.chunks_exact(6) {
            let id = u16::from_be_bytes([setting[0], setting[1]]);
            let value = u32::from_be_bytes([setting[2], setting[3], setting[4], setting[5]]);
            match id {
                0x4 => {
                    // RFC 9113 §6.9.2: a new initial size adjusts open streams by the difference.
                    self.stream_window += value as i64 - self.initial_window;
                    self.initial_window = value as i64;
                }
                0x5 => self.max_frame_size = (value as usize).max(DEFAULT_MAX_FRAME_SIZE),
                _ => {}
            }
        }
    }

    fn apply_window_update(&mut self, frame: &H2Frame) {
        let Ok(bytes) = <[u8; 4]>::try_from(frame.payload.as_slice()) else {
            return;
        };
        let increment = (u32::from_be_bytes(bytes) & 0x7fff_ffff) as i64;
        match frame.stream_id {
            0 => self.connection_window += increment,
            1 => self.stream_window += increment,
            _ => {}
        }
    }

    /// Sends as much of `body` as flow control allows and returns the rest.
    fn send<'a, W: Write>(&mut self, stream: &mut W, mut body: &'a [u8]) -> Result<&'a [u8], String> {
        while !body.is_empty() {
            let window = self.connection_window.min(self.stream_window);
            if window <= 0 {
                break;
            }
            let len = body.len().min(self.max_frame_size).min(window as usize);
            let (chunk, rest) = body.split_at(len);
            write_data_frame(stream, 1, chunk, rest.is_empty())?;
            self.connection_window -= len as i64;
            self.stream_window -= len as i64;
            body = rest;
        }
        let _ = stream.flush();
        Ok(body)
    }
}

/// The big-endian u32 at `offset` in a control frame, or 0 when it is missing.
fn control_u32(frame: &H2Frame, offset: usize) -> u32 {
    frame
        .payload
        .get(offset..offset + 4)
        .map_or(0, |b| u32::from_be_bytes([b[0], b[1], b[2], b[3]]))
}

/// Sends one request on stream 1 and reads its response.
fn h2_exchange_on_stream<S: Read + Write>(
    stream: &mut S,
    scheme: &str,
    authority: &str,
    method: &str,
    path: &str,
    headers_json: &str,
    body: &str,
    alpn: Option<&str>,
) -> Result<String, String> {
    stream
        .write_all(H2_PREFACE)
        .map_err(|e| format!("h2 preface write failed: {e}"))?;
    H2Frame {
        frame_type: FRAME_SETTINGS,
        flags: 0,
        stream_id: 0,
        payload: vec![0, 2, 0, 0, 0, 0], // SETTINGS_ENABLE_PUSH = 0
    }
    .write_to(stream)?;

    let mut hdrs = vec![
        (":method".to_string(), method.to_ascii_uppercase()),
        (":scheme".to_string(), scheme.to_string()),
        (":authority".to_string(), authority.to_string()),
        (":path".to_string(), path.to_string()),
    ];
    if !headers_json.trim().is_empty()
        && let Ok(JsonValue::Object(hmap)) = parse_json(headers_json)
    {
        for (k, v) in hmap {
            let sv = match v {
                JsonValue::String(s) => s,
                other => format_json(&other),
            };
            hdrs.push((k.to_ascii_lowercase(), sv));
        }
    }
    let has_body = !body.is_empty();
    H2Frame {
        frame_type: FRAME_HEADERS,
        flags: FLAG_END_HEADERS | if has_body { 0 } else { FLAG_END_STREAM },
        stream_id: 1,
        payload: hpack_encode(&hdrs),
    }
    .write_to(stream)?;
    let mut limits = SendLimits {
        connection_window: DEFAULT_WINDOW_SIZE,
        stream_window: DEFAULT_WINDOW_SIZE,
        initial_window: DEFAULT_WINDOW_SIZE,
        max_frame_size: DEFAULT_MAX_FRAME_SIZE,
    };
    let mut unsent = limits.send(stream, body.as_bytes())?;

    let mut decoder = HpackDecoder::default();
    let mut resp_headers: Vec<(String, String)> = Vec::new();
    let mut resp_body: Vec<u8> = Vec::new();
    loop {
        let frame = H2Frame::read_from(stream)?;
        if frame.frame_type == FRAME_SETTINGS && !frame.has(FLAG_ACK) {
            limits.apply_settings(&frame.payload);
        }
        if frame.acknowledge(stream)? {
            unsent = limits.send(stream, unsent)?;
            continue;
        }
        match frame.frame_type {
            FRAME_WINDOW_UPDATE => {
                limits.apply_window_update(&frame);
                unsent = limits.send(stream, unsent)?;
            }
            FRAME_HEADERS => {
                // Every block updates the shared HPACK table, including those we ignore.
                let headers = decoder.decode(&frame.read_header_block(stream)?)?;
                // Skip interim responses such as 103 Early Hints.
                let interim = headers
                    .iter()
                    .any(|(k, v)| k == ":status" && v.starts_with('1'));
                if frame.stream_id == 1 && !interim {
                    resp_headers.extend(headers);
                }
            }
            FRAME_DATA if frame.stream_id == 1 => {
                resp_body.extend_from_slice(frame.content()?);
                replenish_window(stream, &frame)?;
            }
            FRAME_RST_STREAM if frame.stream_id == 1 => {
                return Err(format!("h2 stream reset by peer ({})", control_u32(&frame, 0)));
            }
            FRAME_GOAWAY => {
                let last_stream = control_u32(&frame, 0) & 0x7fff_ffff;
                let error = control_u32(&frame, 4);
                if error != 0 || last_stream < 1 {
                    return Err(format!("h2 connection closed by peer ({error})"));
                }
            }
            _ => {}
        }
        let ends_response = matches!(frame.frame_type, FRAME_HEADERS | FRAME_DATA);
        if ends_response && frame.stream_id == 1 && frame.has(FLAG_END_STREAM) {
            break;
        }
    }

    let status = resp_headers
        .iter()
        .find(|(k, _)| k == ":status")
        .and_then(|(_, v)| v.parse::<i64>().ok())
        .unwrap_or(0);
    let hdr_obj = resp_headers
        .into_iter()
        .filter(|(k, _)| !k.starts_with(':'))
        .map(|(k, v)| (k, JsonValue::String(v)))
        .collect();
    let mut fields = vec![("status".to_string(), JsonValue::Int(status))];
    if let Some(proto) = alpn {
        fields.push(("alpn".to_string(), JsonValue::String(proto.to_string())));
    }
    fields.push(("headers".to_string(), JsonValue::Object(hdr_obj)));
    fields.push((
        "body".to_string(),
        JsonValue::String(String::from_utf8_lossy(&resp_body).into_owned()),
    ));
    Ok(format_json(&JsonValue::Object(fields)))
}

/// Sends a real HTTP/2 over RFC 8446 TLS 1.3 (`h2` with ALPN `"h2"`) request and returns
/// `{"status":200,"alpn":"h2","headers":{...},"body":"..."}`. Hosts other than loopback are
/// verified against the operating system's root CAs.
pub fn h2s_request_json(
    addr: &str,
    method: &str,
    path: &str,
    headers_json: &str,
    body: &str,
) -> Result<String, String> {
    let mode = TlsVerifyMode::LoopbackOrSystemCa;
    h2s_request_with_mode(addr, method, path, headers_json, body, &mode)
}

/// Like [`h2s_request_json`], but verifies every host, including loopback. Uses `ca_pem` when it
/// is not blank, otherwise the operating system's root CAs.
pub fn h2s_request_verified_json(
    addr: &str,
    method: &str,
    path: &str,
    headers_json: &str,
    body: &str,
    ca_pem: &str,
) -> Result<String, String> {
    let mode = TlsVerifyMode::from_ca_pem(ca_pem);
    h2s_request_with_mode(addr, method, path, headers_json, body, &mode)
}

fn h2s_request_with_mode(
    addr: &str,
    method: &str,
    path: &str,
    headers_json: &str,
    body: &str,
    mode: &TlsVerifyMode,
) -> Result<String, String> {
    let authority = addr
        .strip_prefix("https://")
        .unwrap_or(addr)
        .trim_end_matches('/');
    let (host, port) = split_https_authority(authority)?;
    let mut tls = TlsStream::connect_with_mode(host, port, Some("h2"), mode)?;
    if tls.negotiated_alpn() != Some("h2") {
        return Err(format!("server at {authority} did not negotiate HTTP/2"));
    }
    let res = h2_exchange_on_stream(
        &mut tls,
        "https",
        authority,
        method,
        path,
        headers_json,
        body,
        Some("h2"),
    );
    tls.close_notify();
    res
}

/// Sends a real HTTP/2 (`h2c`) request over TCP and returns `{"status":200,"headers":{...},"body":"..."}`.
pub fn h2_request_json(
    addr: &str,
    method: &str,
    path: &str,
    headers_json: &str,
    body: &str,
) -> Result<String, String> {
    let authority = addr
        .strip_prefix("http://")
        .unwrap_or(addr)
        .trim_end_matches('/');
    let mut stream = TcpStream::connect(authority)
        .map_err(|e| format!("h2 connect to {authority} failed: {e}"))?;
    let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
    let _ = stream.set_write_timeout(Some(Duration::from_secs(5)));
    h2_exchange_on_stream(&mut stream, "http", authority, method, path, headers_json, body, None)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hpack_and_h2_frame_round_trip() {
        let hdrs = vec![
            (":method".to_string(), "POST".to_string()),
            (":path".to_string(), "/Greeter/SayHello".to_string()),
            ("content-type".to_string(), "application/grpc".to_string()),
            ("x-clarity".to_string(), "v1".to_string()),
        ];
        let enc = hpack_encode(&hdrs);
        let dec = hpack_decode(&enc).unwrap();
        assert_eq!(dec, hdrs);

        let f = H2Frame {
            frame_type: FRAME_HEADERS,
            flags: FLAG_END_HEADERS,
            stream_id: 1,
            payload: enc,
        };
        let wire = f.encode();
        let (decoded, consumed) = H2Frame::decode(&wire).unwrap();
        assert_eq!(consumed, wire.len());
        assert_eq!(decoded, f);
    }

    #[test]
    fn h2_over_tls13_alpn_h2_round_trip() {
        let router = crate::std_pkgs::http::router_new();
        assert!(crate::std_pkgs::http::router_add(
            router,
            "POST",
            "/h2s/echo/:name",
            200,
            "application/json",
            r#"{"who":"{{name}}","proto":"h2+tls13"}"#,
        ));
        let url = h2s_server_start(router, "127.0.0.1:0", 2).unwrap();
        assert!(url.starts_with("https://"), "url: {url}");
        let resp = h2s_request_json(
            &url,
            "POST",
            "/h2s/echo/clarity",
            r#"{"x-mode":"alpn"}"#,
            "hello-h2s",
        )
        .unwrap();
        assert!(resp.contains("\"status\":200"), "resp: {resp}");
        assert!(resp.contains("\"alpn\":\"h2\""), "resp: {resp}");
        assert!(resp.contains("clarity") && resp.contains("h2+tls13"), "resp: {resp}");
        crate::std_pkgs::http::router_close(router);
    }

    #[test]
    fn hpack_huffman_and_dynamic_table_match_rfc7541_appendix_c6() {
        // Three responses on one connection with a 256-byte table, which forces evictions.
        let mut decoder = HpackDecoder {
            max_size: 256,
            ..HpackDecoder::default()
        };
        let mut decode = |hex: &str| {
            let block = crate::std_pkgs::hex_decode(hex).unwrap();
            decoder.decode(&block).unwrap()
        };
        let pair = |k: &str, v: &str| (k.to_string(), v.to_string());
        let date = "Mon, 21 Oct 2013 20:13:21 GMT";
        let location = pair("location", "https://www.example.com");
        assert_eq!(
            decode("488264025885aec3771a4b6196d07abe941054d444a8200595040b8166e082a62d1bff6e919d29ad171863c78f0b97c8e9ae82ae43d3"),
            [pair(":status", "302"), pair("cache-control", "private"), pair("date", date), location.clone()]
        );
        assert_eq!(
            decode("4883640effc1c0bf"),
            [pair(":status", "307"), pair("cache-control", "private"), pair("date", date), location.clone()]
        );
        assert_eq!(
            decode("88c16196d07abe941054d444a8200595040b8166e084a62d1bffc05a839bd9ab77ad94e7821dd7f2e6c7b335dfdfcd5b3960d5af27087f3672c1ab270fb5291f9587316065c003ed4ee5b1063d5007"),
            [
                pair(":status", "200"),
                pair("cache-control", "private"),
                pair("date", "Mon, 21 Oct 2013 20:13:22 GMT"),
                location,
                pair("content-encoding", "gzip"),
                pair("set-cookie", "foo=ASDJKHQKBZXOQWEOPIUAXQWEOIU; max-age=3600; version=1"),
            ]
        );
        assert_eq!(decoder.size, 215);
        assert!(decode_huffman(&[0xff, 0xff, 0xff, 0xff]).is_err(), "EOS is invalid");
        assert!(decode_huffman(&[0x00]).is_err(), "padding must be ones");
    }

    #[test]
    fn client_reads_padding_continuation_interim_headers_and_respects_send_window() {
        let frame = |frame_type, flags, stream_id, payload: Vec<u8>| {
            H2Frame { frame_type, flags, stream_id, payload }.encode()
        };
        let header = |k: &str, v: &str| hpack_encode(&[(k.to_string(), v.to_string())]);
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        let server = std::thread::spawn(move || {
            let (mut tcp, _) = listener.accept().unwrap();
            let mut preface = [0u8; 24];
            tcp.read_exact(&mut preface).unwrap();
            let mut received = 0usize;
            // The client must stop at the default 65,535-byte window until credit arrives.
            while received < 65_535 {
                let next = H2Frame::read_from(&mut tcp).unwrap();
                if next.frame_type == FRAME_DATA {
                    assert!(!next.has(FLAG_END_STREAM));
                    received += next.payload.len();
                }
            }
            assert_eq!(received, 65_535);
            for stream_id in [0, 1] {
                let credit = 100_000u32.to_be_bytes().to_vec();
                tcp.write_all(&frame(FRAME_WINDOW_UPDATE, 0, stream_id, credit)).unwrap();
            }
            loop {
                let next = H2Frame::read_from(&mut tcp).unwrap();
                if next.frame_type == FRAME_DATA {
                    received += next.payload.len();
                    if next.has(FLAG_END_STREAM) {
                        break;
                    }
                }
            }
            let status = header(":status", "200");
            let mut padded = vec![2, 0, 0, 0, 0, 0]; // pad length, then priority fields
            padded.extend_from_slice(&status);
            padded.extend_from_slice(&[0, 0]);
            let mut out = frame(FRAME_HEADERS, FLAG_END_HEADERS, 1, header(":status", "103"));
            out.extend(frame(FRAME_HEADERS, FLAG_PADDED | FLAG_PRIORITY, 1, padded));
            out.extend(frame(FRAME_CONTINUATION, FLAG_END_HEADERS, 1, header("x-part", "two")));
            out.extend(frame(FRAME_DATA, FLAG_PADDED, 1, vec![1, b'o', b'k', 0]));
            out.extend(frame(FRAME_DATA, FLAG_END_STREAM, 1, b"!".to_vec()));
            tcp.write_all(&out).unwrap();
            while H2Frame::read_from(&mut tcp).is_ok() {}
            received
        });
        let body = "u".repeat(100_000);
        let resp = h2_request_json(&addr, "POST", "/", "{}", &body).unwrap();
        assert_eq!(resp, r#"{"status":200,"headers":{"x-part":"two"},"body":"ok!"}"#);
        assert_eq!(server.join().unwrap(), body.len());
    }

    #[test]
    fn h2s_request_verified_uses_the_supplied_ca_over_aes_gcm() {
        use crate::std_pkgs::x509::{CertSpec, mint_x509_v3_p256, pem_encode_cert};
        let spec = |subject: &str, is_ca: bool| CertSpec {
            subject_cn: subject.to_string(),
            issuer_cn: "H2 Root".to_string(),
            serial: 1,
            not_before_unix: 1_735_689_600,
            not_after_unix: 4_102_444_800,
            is_ca,
            path_len: None,
            san_dns: if is_ca { Vec::new() } else { vec!["localhost".to_string()] },
            san_ips: Vec::new(),
        };
        let (root_secret, leaf_secret) = ([51u8; 32], [52u8; 32]);
        let root = mint_x509_v3_p256(&spec("H2 Root", true), &root_secret, &root_secret).unwrap();
        let leaf = mint_x509_v3_p256(&spec("H2 Leaf", false), &leaf_secret, &root_secret).unwrap();
        let router = crate::std_pkgs::http::router_new();
        let big = "z".repeat(40_000);
        crate::std_pkgs::http::router_add(router, "GET", "/big", 200, "text/plain", &big);
        let key = CertKey::P256(leaf_secret);
        let url = h2s_server_start_with_chain(router, "127.0.0.1:0", 1, vec![leaf.clone()], key.clone(), true).unwrap();
        let url = url.replace("127.0.0.1", "localhost");

        // A blank CA selects the system roots, which never include this test root.
        assert!(h2s_request_verified_json(&url, "GET", "/big", "{}", "", "").is_err());
        let ca_pem = pem_encode_cert(&root);
        let resp = h2s_request_verified_json(&url, "GET", "/big", "{}", "", &ca_pem).unwrap();
        assert!(resp.contains("\"status\":200") && resp.contains("\"alpn\":\"h2\""));
        assert!(resp.contains(&big));

        for suite in [0x1301, 0x1302, 0x1303] {
            let (chain, key) = (vec![leaf.clone()], key.clone());
            let url = h2s_server_start_with_cipher(router, "127.0.0.1:0", 1, chain, key, suite)
                .unwrap()
                .replace("127.0.0.1", "localhost");
            let resp = h2s_request_verified_json(&url, "GET", "/big", "{}", "", &ca_pem).unwrap();
            assert!(resp.contains(&big), "suite 0x{suite:04x}");
        }
        assert!(h2s_server_start_with_cipher(router, "127.0.0.1:0", 1, vec![leaf], key, 7).is_err());
        crate::std_pkgs::http::router_close(router);
    }
}
