//! Pure-Rust, zero-dependency, `#![forbid(unsafe_code)]` wire protocol engines:
//! - PostgreSQL v3.0 wire protocol client & loopback SQL-backed server (`clarity:pg`)
//! - Redis RESP2 wire protocol client, codec & loopback server (`clarity:redis`)
//! - gRPC 5-byte framed RPC + Protobuf binary wire codec & loopback/TCP server (`clarity:grpc`)

use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::atomic::{AtomicI64, Ordering};
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use crate::lsp::json::{JsonValue, parse_json};
use crate::std_pkgs::http2::{
    FLAG_ACK, FLAG_END_HEADERS, FLAG_END_STREAM, FRAME_DATA, FRAME_GOAWAY, FRAME_HEADERS,
    FRAME_PING, FRAME_RST_STREAM, FRAME_SETTINGS, H2_PREFACE, H2Frame, drain_and_close,
    hpack_decode, hpack_encode,
};
use crate::std_pkgs::json::format_json;
use crate::std_pkgs::{
    base64_decode, base64_encode, hex_encode, hmac_sha256_bytes, sha256_bytes, sql,
};

// ============================================================================
// Pure-Rust RFC 1321 MD5 (used solely for PostgreSQL AuthMD5Password framing)
// ============================================================================

fn md5_hex(input: &[u8]) -> String {
    const S: [u32; 64] = [
        7, 12, 17, 22, 7, 12, 17, 22, 7, 12, 17, 22, 7, 12, 17, 22, 5, 9, 14, 20, 5, 9, 14, 20, 5,
        9, 14, 20, 5, 9, 14, 20, 4, 11, 16, 23, 4, 11, 16, 23, 4, 11, 16, 23, 4, 11, 16, 23, 6, 10,
        15, 21, 6, 10, 15, 21, 6, 10, 15, 21, 6, 10, 15, 21,
    ];
    const K: [u32; 64] = [
        0xd76aa478, 0xe8c7b756, 0x242070db, 0xc1bdceee, 0xf57c0faf, 0x4787c62a, 0xa8304613,
        0xfd469501, 0x698098d8, 0x8b44f7af, 0xffff5bb1, 0x895cd7be, 0x6b901122, 0xfd987193,
        0xa679438e, 0x49b40821, 0xf61e2562, 0xc040b340, 0x265e5a51, 0xe9b6c7aa, 0xd62f105d,
        0x02441453, 0xd8a1e681, 0xe7d3fbc8, 0x21e1cde6, 0xc33707d6, 0xf4d50d87, 0x455a14ed,
        0xa9e3e905, 0xfcefa3f8, 0x676f02d9, 0x8d2a4c8a, 0xfffa3942, 0x8771f681, 0x6d9d6122,
        0xfde5380c, 0xa4beea44, 0x4bdecfa9, 0xf6bb4b60, 0xbebfbc70, 0x289b7ec6, 0xeaa127fa,
        0xd4ef3085, 0x04881d05, 0xd9d4d039, 0xe6db99e5, 0x1fa27cf8, 0xc4ac5665, 0xf4292244,
        0x432aff97, 0xab9423a7, 0xfc93a039, 0x655b59c3, 0x8f0ccc92, 0xffeff47d, 0x85845dd1,
        0x6fa87e4f, 0xfe2ce6e0, 0xa3014314, 0x4e0811a1, 0xf7537e82, 0xbd3af235, 0x2ad7d2bb,
        0xeb86d391,
    ];
    let mut a0: u32 = 0x67452301;
    let mut b0: u32 = 0xefcdab89;
    let mut c0: u32 = 0x98badcfe;
    let mut d0: u32 = 0x10325476;

    let mut msg = input.to_vec();
    let bit_len = (input.len() as u64).wrapping_mul(8);
    msg.push(0x80);
    while (msg.len() % 64) != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_le_bytes());

    for chunk in msg.chunks_exact(64) {
        let mut m = [0u32; 16];
        for i in 0..16 {
            m[i] = u32::from_le_bytes([
                chunk[i * 4],
                chunk[i * 4 + 1],
                chunk[i * 4 + 2],
                chunk[i * 4 + 3],
            ]);
        }
        let (mut a, mut b, mut c, mut d) = (a0, b0, c0, d0);
        for i in 0..64 {
            let (f, g) = if i < 16 {
                ((b & c) | ((!b) & d), i)
            } else if i < 32 {
                ((d & b) | ((!d) & c), (5 * i + 1) % 16)
            } else if i < 48 {
                (b ^ c ^ d, (3 * i + 5) % 16)
            } else {
                (c ^ (b | (!d)), (7 * i) % 16)
            };
            let temp = d;
            d = c;
            c = b;
            let sum = a.wrapping_add(f).wrapping_add(K[i]).wrapping_add(m[g]);
            b = b.wrapping_add(sum.rotate_left(S[i]));
            a = temp;
        }
        a0 = a0.wrapping_add(a);
        b0 = b0.wrapping_add(b);
        c0 = c0.wrapping_add(c);
        d0 = d0.wrapping_add(d);
    }

    let mut digest = [0u8; 16];
    digest[0..4].copy_from_slice(&a0.to_le_bytes());
    digest[4..8].copy_from_slice(&b0.to_le_bytes());
    digest[8..12].copy_from_slice(&c0.to_le_bytes());
    digest[12..16].copy_from_slice(&d0.to_le_bytes());
    hex_encode(&digest)
}

// ============================================================================
// Pure-Rust PBKDF2-HMAC-SHA256 & SCRAM-SHA-256 Helpers (RFC 2898 / RFC 5802 / RFC 7677)
// ============================================================================

/// Single-block PBKDF2-HMAC-SHA256 deriving a 32-byte key (used by PostgreSQL SCRAM-SHA-256).
pub fn pbkdf2_hmac_sha256(password: &[u8], salt: &[u8], iterations: u32) -> [u8; 32] {
    let iters = iterations.max(1);
    let mut salt_block = Vec::with_capacity(salt.len() + 4);
    salt_block.extend_from_slice(salt);
    salt_block.extend_from_slice(&1u32.to_be_bytes());
    let mut u = hmac_sha256_bytes(password, &salt_block);
    let mut out = u;
    for _ in 1..iters {
        u = hmac_sha256_bytes(password, &u);
        for i in 0..32 {
            out[i] ^= u[i];
        }
    }
    out
}

fn ct_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

static SCRAM_NONCE_SEQ: AtomicI64 = AtomicI64::new(1);

fn scram_random_bytes(domain: &[u8]) -> [u8; 18] {
    let seq = SCRAM_NONCE_SEQ.fetch_add(1, Ordering::SeqCst);
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let mut seed = Vec::with_capacity(domain.len() + 24);
    seed.extend_from_slice(domain);
    seed.extend_from_slice(&seq.to_le_bytes());
    seed.extend_from_slice(&nanos.to_le_bytes());
    let digest = sha256_bytes(&seed);
    let mut out = [0u8; 18];
    out.copy_from_slice(&digest[..18]);
    out
}

fn scram_nonce(domain: &[u8]) -> String {
    // Base64 of 18 bytes gives 24 printable ASCII chars with no commas or '=' padding.
    base64_encode(&scram_random_bytes(domain))
}

fn parse_scram_attrs(s: &str) -> BTreeMap<char, String> {
    let mut map = BTreeMap::new();
    for part in s.split(',') {
        if let Some((k, v)) = part.split_once('=')
            && k.len() == 1
        {
            map.insert(k.chars().next().unwrap(), v.to_string());
        }
    }
    map
}

struct ScramClientState {
    client_nonce: String,
    client_first_bare: String,
    expected_server_sig: Option<[u8; 32]>,
}

// ============================================================================
// PostgreSQL v3.0 Wire Protocol (`clarity:pg`)
// ============================================================================

static NEXT_PG_ID: AtomicI64 = AtomicI64::new(1);
static PG_CONNS: OnceLock<Mutex<BTreeMap<i64, TcpStream>>> = OnceLock::new();

fn pg_conns() -> &'static Mutex<BTreeMap<i64, TcpStream>> {
    PG_CONNS.get_or_init(|| Mutex::new(BTreeMap::new()))
}

pub fn pg_encode_startup_bytes(user: &str, database: &str) -> Vec<u8> {
    let mut payload = Vec::new();
    payload.extend_from_slice(&196_608u32.to_be_bytes()); // protocol 3.0 (0x00030000)
    payload.extend_from_slice(b"user\0");
    payload.extend_from_slice(user.as_bytes());
    payload.push(0);
    payload.extend_from_slice(b"database\0");
    payload.extend_from_slice(database.as_bytes());
    payload.push(0);
    payload.push(0);
    let len = (payload.len() + 4) as u32;
    let mut frame = Vec::with_capacity(payload.len() + 4);
    frame.extend_from_slice(&len.to_be_bytes());
    frame.extend_from_slice(&payload);
    frame
}

pub fn pg_encode_startup(user: &str, database: &str) -> String {
    base64_encode(&pg_encode_startup_bytes(user, database))
}

pub fn pg_encode_query_bytes(query: &str) -> Vec<u8> {
    let len = (query.len() + 5) as u32;
    let mut out = Vec::with_capacity(query.len() + 6);
    out.push(b'Q');
    out.extend_from_slice(&len.to_be_bytes());
    out.extend_from_slice(query.as_bytes());
    out.push(0);
    out
}

pub fn pg_encode_query(query: &str) -> String {
    base64_encode(&pg_encode_query_bytes(query))
}

fn pg_read_msg(stream: &mut TcpStream) -> Result<(u8, Vec<u8>), String> {
    let mut hdr = [0u8; 5];
    stream
        .read_exact(&mut hdr)
        .map_err(|e| format!("pg read header failed: {e}"))?;
    let tag = hdr[0];
    let len = u32::from_be_bytes([hdr[1], hdr[2], hdr[3], hdr[4]]) as usize;
    if len < 4 || len > 32 * 1024 * 1024 {
        return Err(format!("invalid pg frame length {len}"));
    }
    let mut body = vec![0u8; len - 4];
    if !body.is_empty() {
        stream
            .read_exact(&mut body)
            .map_err(|e| format!("pg read body failed: {e}"))?;
    }
    Ok((tag, body))
}

fn pg_write_msg(stream: &mut TcpStream, tag: u8, payload: &[u8]) -> Result<(), String> {
    let len = (payload.len() + 4) as u32;
    let mut buf = Vec::with_capacity(payload.len() + 5);
    buf.push(tag);
    buf.extend_from_slice(&len.to_be_bytes());
    buf.extend_from_slice(payload);
    stream
        .write_all(&buf)
        .map_err(|e| format!("pg write failed: {e}"))
}

fn pg_parse_error(body: &[u8]) -> String {
    let mut i = 0usize;
    let mut msg = String::new();
    while i < body.len() && body[i] != 0 {
        let code = body[i];
        i += 1;
        let start = i;
        while i < body.len() && body[i] != 0 {
            i += 1;
        }
        let val = String::from_utf8_lossy(&body[start..i]);
        if code == b'M' {
            msg = val.into_owned();
        } else if msg.is_empty() && code == b'S' {
            msg = val.into_owned();
        }
        if i < body.len() {
            i += 1;
        }
    }
    if msg.is_empty() {
        "postgres error".to_string()
    } else {
        msg
    }
}

pub fn pg_connect(
    host: &str,
    port: i64,
    user: &str,
    database: &str,
    password: &str,
) -> Result<i64, String> {
    let addr = format!("{host}:{port}");
    let mut stream = TcpStream::connect(&addr)
        .map_err(|e| format!("pg connect to {addr} failed: {e}"))?;
    let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
    let _ = stream.set_write_timeout(Some(Duration::from_secs(5)));

    let startup = pg_encode_startup_bytes(user, database);
    stream
        .write_all(&startup)
        .map_err(|e| format!("pg startup write failed: {e}"))?;
    let _ = stream.flush();

    let mut scram_state: Option<ScramClientState> = None;

    loop {
        let (tag, body) = pg_read_msg(&mut stream)?;
        match tag {
            b'R' => {
                if body.len() < 4 {
                    return Err("truncated pg Auth message".to_string());
                }
                let auth_kind = u32::from_be_bytes([body[0], body[1], body[2], body[3]]);
                match auth_kind {
                    0 => {} // AuthenticationOk
                    3 => {
                        let mut pw = password.as_bytes().to_vec();
                        pw.push(0);
                        pg_write_msg(&mut stream, b'p', &pw)?;
                    }
                    5 => {
                        if body.len() < 8 {
                            return Err("missing MD5 salt".to_string());
                        }
                        let inner = md5_hex(format!("{password}{user}").as_bytes());
                        let mut salted = inner.into_bytes();
                        salted.extend_from_slice(&body[4..8]);
                        let resp = format!("md5{}\0", md5_hex(&salted));
                        pg_write_msg(&mut stream, b'p', resp.as_bytes())?;
                    }
                    10 => {
                        // AuthenticationSASL (RFC 5802 / RFC 7677 SCRAM-SHA-256)
                        let mechs: Vec<&str> = body[4..]
                            .split(|&b| b == 0)
                            .filter(|s| !s.is_empty())
                            .filter_map(|s| std::str::from_utf8(s).ok())
                            .collect();
                        if !mechs.iter().any(|&m| m == "SCRAM-SHA-256") {
                            return Err(format!(
                                "server offered no supported SASL mechanism: {:?}",
                                mechs
                            ));
                        }
                        let c_nonce = scram_nonce(b"pg-scram-client");
                        let client_first_bare = format!("n=,r={c_nonce}");
                        let client_first = format!("n,,{client_first_bare}");
                        let mut payload = Vec::with_capacity(32 + client_first.len());
                        payload.extend_from_slice(b"SCRAM-SHA-256\0");
                        payload.extend_from_slice(&(client_first.len() as i32).to_be_bytes());
                        payload.extend_from_slice(client_first.as_bytes());
                        pg_write_msg(&mut stream, b'p', &payload)?;
                        scram_state = Some(ScramClientState {
                            client_nonce: c_nonce,
                            client_first_bare,
                            expected_server_sig: None,
                        });
                    }
                    11 => {
                        // AuthenticationSASLContinue
                        let state = scram_state.as_mut().ok_or_else(|| {
                            "unexpected SASLContinue without SCRAM init".to_string()
                        })?;
                        let server_first = std::str::from_utf8(&body[4..])
                            .map_err(|_| "non-UTF8 SCRAM server-first-message".to_string())?;
                        let attrs = parse_scram_attrs(server_first);
                        let combined_nonce = attrs
                            .get(&'r')
                            .ok_or_else(|| "SCRAM server-first missing nonce".to_string())?;
                        if !combined_nonce.starts_with(&state.client_nonce) {
                            return Err("SCRAM server nonce does not extend client nonce".to_string());
                        }
                        let salt_b64 = attrs
                            .get(&'s')
                            .ok_or_else(|| "SCRAM server-first missing salt".to_string())?;
                        let salt = base64_decode(salt_b64)?;
                        let iters: u32 = attrs
                            .get(&'i')
                            .and_then(|s| s.parse::<u32>().ok())
                            .filter(|&n| n >= 1)
                            .ok_or_else(|| "SCRAM server-first invalid iteration count".to_string())?;

                        let salted_pw = pbkdf2_hmac_sha256(password.as_bytes(), &salt, iters);
                        let client_key = hmac_sha256_bytes(&salted_pw, b"Client Key");
                        let stored_key = sha256_bytes(&client_key);
                        let client_final_no_proof = format!("c=biws,r={combined_nonce}");
                        let auth_msg = format!(
                            "{},{},{}",
                            state.client_first_bare, server_first, client_final_no_proof
                        );
                        let client_sig = hmac_sha256_bytes(&stored_key, auth_msg.as_bytes());
                        let mut client_proof = [0u8; 32];
                        for i in 0..32 {
                            client_proof[i] = client_key[i] ^ client_sig[i];
                        }
                        let server_key = hmac_sha256_bytes(&salted_pw, b"Server Key");
                        let server_sig = hmac_sha256_bytes(&server_key, auth_msg.as_bytes());
                        state.expected_server_sig = Some(server_sig);

                        let client_final = format!(
                            "{client_final_no_proof},p={}",
                            base64_encode(&client_proof)
                        );
                        pg_write_msg(&mut stream, b'p', client_final.as_bytes())?;
                    }
                    12 => {
                        // AuthenticationSASLFinal
                        let state = scram_state.as_ref().ok_or_else(|| {
                            "unexpected SASLFinal without SCRAM state".to_string()
                        })?;
                        let expected = state.expected_server_sig.ok_or_else(|| {
                            "missing expected SCRAM server signature".to_string()
                        })?;
                        let server_final = std::str::from_utf8(&body[4..])
                            .map_err(|_| "non-UTF8 SCRAM server-final-message".to_string())?;
                        let attrs = parse_scram_attrs(server_final);
                        if let Some(err) = attrs.get(&'e') {
                            return Err(format!("SCRAM server error: {err}"));
                        }
                        let verifier_b64 = attrs
                            .get(&'v')
                            .ok_or_else(|| "SCRAM server-final missing verifier".to_string())?;
                        let verifier = base64_decode(verifier_b64)?;
                        if !ct_eq(&verifier, &expected) {
                            return Err("SCRAM-SHA-256 server signature verification failed".to_string());
                        }
                    }
                    other => {
                        return Err(format!("unsupported pg auth method {other}"));
                    }
                }
            }
            b'S' | b'K' | b'N' => {} // ParameterStatus, BackendKeyData, NoticeResponse
            b'Z' => break,           // ReadyForQuery
            b'E' => return Err(pg_parse_error(&body)),
            _ => {}
        }
    }

    let id = NEXT_PG_ID.fetch_add(1, Ordering::SeqCst);
    pg_conns()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .insert(id, stream);
    Ok(id)
}

fn pg_run_simple_query(handle: i64, query: &str) -> Result<(Vec<JsonValue>, i64), String> {
    let mut guard = pg_conns().lock().unwrap_or_else(|e| e.into_inner());
    let stream = guard
        .get_mut(&handle)
        .ok_or_else(|| format!("invalid pg connection handle {handle}"))?;

    let frame = pg_encode_query_bytes(query);
    stream
        .write_all(&frame)
        .map_err(|e| format!("pg query write failed: {e}"))?;
    let _ = stream.flush();

    let mut col_names: Vec<String> = Vec::new();
    let mut col_oids: Vec<u32> = Vec::new();
    let mut rows: Vec<JsonValue> = Vec::new();
    let mut affected: i64 = 0;
    let mut err_msg: Option<String> = None;

    loop {
        let (tag, body) = pg_read_msg(stream)?;
        match tag {
            b'T' => {
                col_names.clear();
                col_oids.clear();
                if body.len() >= 2 {
                    let ncols = u16::from_be_bytes([body[0], body[1]]) as usize;
                    let mut pos = 2usize;
                    for _ in 0..ncols {
                        let start = pos;
                        while pos < body.len() && body[pos] != 0 {
                            pos += 1;
                        }
                        col_names.push(String::from_utf8_lossy(&body[start..pos]).into_owned());
                        if pos < body.len() {
                            pos += 1;
                        }
                        let oid = if pos + 10 <= body.len() {
                            u32::from_be_bytes([
                                body[pos + 6],
                                body[pos + 7],
                                body[pos + 8],
                                body[pos + 9],
                            ])
                        } else {
                            25
                        };
                        col_oids.push(oid);
                        pos = (pos + 18).min(body.len());
                    }
                }
            }
            b'D' => {
                if body.len() >= 2 {
                    let ncols = u16::from_be_bytes([body[0], body[1]]) as usize;
                    let mut pos = 2usize;
                    let mut obj = Vec::with_capacity(ncols);
                    for ci in 0..ncols {
                        if pos + 4 > body.len() {
                            break;
                        }
                        let flen = i32::from_be_bytes([
                            body[pos],
                            body[pos + 1],
                            body[pos + 2],
                            body[pos + 3],
                        ]);
                        pos += 4;
                        let key = col_names
                            .get(ci)
                            .cloned()
                            .unwrap_or_else(|| format!("col{ci}"));
                        if flen < 0 {
                            obj.push((key, JsonValue::Null));
                        } else {
                            let ulen = flen as usize;
                            let end = (pos + ulen).min(body.len());
                            let raw = String::from_utf8_lossy(&body[pos..end]).into_owned();
                            pos = end;
                            let oid = col_oids.get(ci).copied().unwrap_or(25);
                            let jv = match oid {
                                16 => JsonValue::Bool(raw == "t" || raw == "true"),
                                20 | 21 | 23 => raw
                                    .parse::<i64>()
                                    .map(JsonValue::Int)
                                    .unwrap_or(JsonValue::String(raw)),
                                700 | 701 => raw
                                    .parse::<f64>()
                                    .map(JsonValue::Float)
                                    .unwrap_or(JsonValue::String(raw)),
                                _ => JsonValue::String(raw),
                            };
                            obj.push((key, jv));
                        }
                    }
                    rows.push(JsonValue::Object(obj));
                }
            }
            b'C' => {
                let tag_str = String::from_utf8_lossy(&body)
                    .trim_end_matches('\0')
                    .to_string();
                if let Some(last) = tag_str.split_whitespace().last()
                    && let Ok(n) = last.parse::<i64>()
                {
                    affected = n;
                }
            }
            b'E' => {
                err_msg = Some(pg_parse_error(&body));
            }
            b'Z' => break,
            _ => {}
        }
    }

    if let Some(e) = err_msg {
        return Err(e);
    }
    Ok((rows, affected))
}

pub fn pg_query_json(handle: i64, query: &str) -> Result<String, String> {
    let (rows, _) = pg_run_simple_query(handle, query)?;
    Ok(format_json(&JsonValue::Array(rows)))
}

pub fn pg_exec(handle: i64, query: &str) -> Result<i64, String> {
    let (_, affected) = pg_run_simple_query(handle, query)?;
    Ok(affected)
}

pub fn pg_close(handle: i64) -> bool {
    let mut guard = pg_conns().lock().unwrap_or_else(|e| e.into_inner());
    if let Some(mut stream) = guard.remove(&handle) {
        let _ = pg_write_msg(&mut stream, b'X', &[]);
        true
    } else {
        false
    }
}

fn pg_write_error(stream: &mut TcpStream, msg: &str) {
    let mut ebuf = vec![b'S'];
    ebuf.extend_from_slice(b"FATAL\0");
    ebuf.push(b'M');
    ebuf.extend_from_slice(msg.as_bytes());
    ebuf.push(0);
    ebuf.push(0);
    let _ = pg_write_msg(stream, b'E', &ebuf);
    let _ = stream.flush();
}

fn pg_serve_queries(
    stream: &mut TcpStream,
    sql_handle: i64,
    handled: &mut usize,
    limit: usize,
) {
    while *handled < limit {
        let Ok((tag, body)) = pg_read_msg(stream) else {
            break;
        };
        if tag == b'X' {
            break;
        }
        if tag != b'Q' {
            continue;
        }
        *handled += 1;
        let q = String::from_utf8_lossy(&body)
            .trim_end_matches('\0')
            .trim()
            .to_string();
        let upper = q.to_ascii_uppercase();
        if upper.starts_with("SELECT") || upper.starts_with("EXPLAIN") {
            match sql::query_json(sql_handle, &q, &[]) {
                Ok(json_str) => {
                    let rows = match parse_json(&json_str) {
                        Ok(JsonValue::Array(arr)) => arr,
                        _ => Vec::new(),
                    };
                    let cols: Vec<(String, u32)> = match rows.first() {
                        Some(JsonValue::Object(fields)) => fields
                            .iter()
                            .map(|(k, v)| {
                                let oid = match v {
                                    JsonValue::Int(_) => 20u32,
                                    JsonValue::Float(_) => 701u32,
                                    JsonValue::Bool(_) => 16u32,
                                    _ => 25u32,
                                };
                                (k.clone(), oid)
                            })
                            .collect(),
                        _ => Vec::new(),
                    };
                    let mut tbuf = Vec::new();
                    tbuf.extend_from_slice(&(cols.len() as u16).to_be_bytes());
                    for (cname, oid) in &cols {
                        tbuf.extend_from_slice(cname.as_bytes());
                        tbuf.push(0);
                        tbuf.extend_from_slice(&0u32.to_be_bytes());
                        tbuf.extend_from_slice(&0u16.to_be_bytes());
                        tbuf.extend_from_slice(&oid.to_be_bytes());
                        tbuf.extend_from_slice(&(-1i16).to_be_bytes());
                        tbuf.extend_from_slice(&(-1i32).to_be_bytes());
                        tbuf.extend_from_slice(&0u16.to_be_bytes());
                    }
                    let _ = pg_write_msg(stream, b'T', &tbuf);
                    for row in &rows {
                        if let JsonValue::Object(fields) = row {
                            let mut dbuf = Vec::new();
                            dbuf.extend_from_slice(&(cols.len() as u16).to_be_bytes());
                            for (cname, _) in &cols {
                                let val = fields
                                    .iter()
                                    .find(|(k, _)| k == cname)
                                    .map(|(_, v)| v);
                                match val {
                                    None | Some(JsonValue::Null) => {
                                        dbuf.extend_from_slice(&(-1i32).to_be_bytes());
                                    }
                                    Some(JsonValue::String(s)) => {
                                        dbuf.extend_from_slice(&(s.len() as i32).to_be_bytes());
                                        dbuf.extend_from_slice(s.as_bytes());
                                    }
                                    Some(JsonValue::Int(n)) => {
                                        let s = n.to_string();
                                        dbuf.extend_from_slice(&(s.len() as i32).to_be_bytes());
                                        dbuf.extend_from_slice(s.as_bytes());
                                    }
                                    Some(JsonValue::Float(f)) => {
                                        let s = f.to_string();
                                        dbuf.extend_from_slice(&(s.len() as i32).to_be_bytes());
                                        dbuf.extend_from_slice(s.as_bytes());
                                    }
                                    Some(JsonValue::Bool(b)) => {
                                        let s = if *b { "t" } else { "f" };
                                        dbuf.extend_from_slice(&1i32.to_be_bytes());
                                        dbuf.extend_from_slice(s.as_bytes());
                                    }
                                    Some(other) => {
                                        let s = format_json(other);
                                        dbuf.extend_from_slice(&(s.len() as i32).to_be_bytes());
                                        dbuf.extend_from_slice(s.as_bytes());
                                    }
                                }
                            }
                            let _ = pg_write_msg(stream, b'D', &dbuf);
                        }
                    }
                    let ctag = format!("SELECT {}\0", rows.len());
                    let _ = pg_write_msg(stream, b'C', ctag.as_bytes());
                }
                Err(e) => pg_write_error(stream, &e),
            }
        } else {
            match sql::exec(sql_handle, &q, &[]) {
                Ok(n) => {
                    let ctag = format!("OK {n}\0");
                    let _ = pg_write_msg(stream, b'C', ctag.as_bytes());
                }
                Err(e) => pg_write_error(stream, &e),
            }
        }
        let _ = pg_write_msg(stream, b'Z', &[b'I']);
        let _ = stream.flush();
    }
}

fn pg_server_handshake_scram(stream: &mut TcpStream, expected_password: &str) -> Result<(), String> {
    // Send AuthenticationSASL (10) offering SCRAM-SHA-256
    let mut sasl_init = Vec::new();
    sasl_init.extend_from_slice(&10u32.to_be_bytes());
    sasl_init.extend_from_slice(b"SCRAM-SHA-256\0\0");
    pg_write_msg(stream, b'R', &sasl_init)?;
    let _ = stream.flush();

    let (tag, body) = pg_read_msg(stream)?;
    if tag != b'p' {
        return Err("expected SASLInitialResponse".to_string());
    }
    let nul_pos = body
        .iter()
        .position(|&b| b == 0)
        .ok_or_else(|| "malformed SASLInitialResponse mechanism".to_string())?;
    let mech = std::str::from_utf8(&body[..nul_pos]).unwrap_or("");
    if mech != "SCRAM-SHA-256" {
        return Err(format!("unsupported SASL mechanism '{mech}'"));
    }
    if nul_pos + 5 > body.len() {
        return Err("truncated SASLInitialResponse length".to_string());
    }
    let cfirst_len = i32::from_be_bytes([
        body[nul_pos + 1],
        body[nul_pos + 2],
        body[nul_pos + 3],
        body[nul_pos + 4],
    ]);
    if cfirst_len < 0 || nul_pos + 5 + (cfirst_len as usize) > body.len() {
        return Err("invalid SASLInitialResponse payload length".to_string());
    }
    let client_first = std::str::from_utf8(&body[nul_pos + 5..nul_pos + 5 + cfirst_len as usize])
        .map_err(|_| "invalid UTF-8 in SCRAM client-first".to_string())?;
    let client_first_bare = client_first
        .strip_prefix("n,,")
        .ok_or_else(|| "expected GS2 header 'n,,'".to_string())?;
    let c_attrs = parse_scram_attrs(client_first_bare);
    let c_nonce = c_attrs
        .get(&'r')
        .ok_or_else(|| "missing SCRAM client nonce".to_string())?;

    let s_nonce = scram_nonce(b"pg-scram-server");
    let combined_nonce = format!("{c_nonce}{s_nonce}");
    let salt_raw = scram_random_bytes(b"pg-scram-salt");
    let salt = &salt_raw[..16];
    let iterations: u32 = 4096;
    let server_first = format!("r={combined_nonce},s={},i={iterations}", base64_encode(salt));

    let mut cont = Vec::with_capacity(4 + server_first.len());
    cont.extend_from_slice(&11u32.to_be_bytes());
    cont.extend_from_slice(server_first.as_bytes());
    pg_write_msg(stream, b'R', &cont)?;
    let _ = stream.flush();

    let (tag2, body2) = pg_read_msg(stream)?;
    if tag2 != b'p' {
        return Err("expected SASLResponse".to_string());
    }
    let client_final = std::str::from_utf8(&body2)
        .map_err(|_| "invalid UTF-8 in SCRAM client-final".to_string())?;
    let proof_idx = client_final
        .rfind(",p=")
        .ok_or_else(|| "missing SCRAM client proof".to_string())?;
    let client_final_no_proof = &client_final[..proof_idx];
    let proof_b64 = &client_final[proof_idx + 3..];
    let client_proof = base64_decode(proof_b64)?;
    if client_proof.len() != 32 {
        return Err("invalid SCRAM client proof length".to_string());
    }
    let cf_attrs = parse_scram_attrs(client_final_no_proof);
    if cf_attrs.get(&'r').map(|s| s.as_str()) != Some(combined_nonce.as_str()) {
        return Err("SCRAM nonce mismatch".to_string());
    }

    let salted_pw = pbkdf2_hmac_sha256(expected_password.as_bytes(), salt, iterations);
    let expected_client_key = hmac_sha256_bytes(&salted_pw, b"Client Key");
    let stored_key = sha256_bytes(&expected_client_key);
    let server_key = hmac_sha256_bytes(&salted_pw, b"Server Key");
    let auth_msg = format!("{client_first_bare},{server_first},{client_final_no_proof}");
    let client_sig = hmac_sha256_bytes(&stored_key, auth_msg.as_bytes());
    let mut recovered_key = [0u8; 32];
    for i in 0..32 {
        recovered_key[i] = client_proof[i] ^ client_sig[i];
    }
    if !ct_eq(&sha256_bytes(&recovered_key), &stored_key) {
        return Err("password authentication failed for SCRAM-SHA-256".to_string());
    }

    let server_sig = hmac_sha256_bytes(&server_key, auth_msg.as_bytes());
    let server_final = format!("v={}", base64_encode(&server_sig));
    let mut fin = Vec::with_capacity(4 + server_final.len());
    fin.extend_from_slice(&12u32.to_be_bytes());
    fin.extend_from_slice(server_final.as_bytes());
    pg_write_msg(stream, b'R', &fin)?;
    Ok(())
}

/// Starts a background PostgreSQL v3.0 wire-protocol TCP server backed by a `clarity:sql` handle.
/// Returns the bound `"host:port"` address.
pub fn pg_mock_server_start(
    addr: &str,
    sql_handle: i64,
    max_queries: i64,
) -> Result<String, String> {
    let bind = if addr.is_empty() { "127.0.0.1:0" } else { addr };
    let listener =
        TcpListener::bind(bind).map_err(|e| format!("pg mock bind failed on {bind}: {e}"))?;
    let bound = listener
        .local_addr()
        .map_err(|e| e.to_string())?
        .to_string();
    let limit = max_queries.max(1) as usize;

    std::thread::spawn(move || {
        let mut handled = 0usize;
        for incoming in listener.incoming() {
            let Ok(mut stream) = incoming else { break };
            let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
            let mut len_b = [0u8; 4];
            if stream.read_exact(&mut len_b).is_err() {
                continue;
            }
            let slen = u32::from_be_bytes(len_b) as usize;
            if !(8..=65536).contains(&slen) {
                continue;
            }
            let mut sbody = vec![0u8; slen - 4];
            if stream.read_exact(&mut sbody).is_err() {
                continue;
            }
            let _ = pg_write_msg(&mut stream, b'R', &0u32.to_be_bytes());
            let _ = pg_write_msg(&mut stream, b'Z', &[b'I']);
            let _ = stream.flush();

            pg_serve_queries(&mut stream, sql_handle, &mut handled, limit);
            if handled >= limit {
                break;
            }
        }
    });

    Ok(bound)
}

/// Starts a background PostgreSQL v3.0 wire-protocol TCP server enforcing RFC 7677 SCRAM-SHA-256 auth.
pub fn pg_mock_server_start_scram(
    addr: &str,
    sql_handle: i64,
    password: &str,
    max_queries: i64,
) -> Result<String, String> {
    let bind = if addr.is_empty() { "127.0.0.1:0" } else { addr };
    let listener = TcpListener::bind(bind)
        .map_err(|e| format!("pg scram mock bind failed on {bind}: {e}"))?;
    let bound = listener
        .local_addr()
        .map_err(|e| e.to_string())?
        .to_string();
    let limit = max_queries.max(1) as usize;
    let expected_password = password.to_string();

    std::thread::spawn(move || {
        let mut handled = 0usize;
        let mut attempts = 0usize;
        for incoming in listener.incoming() {
            let Ok(mut stream) = incoming else { break };
            let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
            attempts += 1;
            let mut len_b = [0u8; 4];
            if stream.read_exact(&mut len_b).is_err() {
                continue;
            }
            let slen = u32::from_be_bytes(len_b) as usize;
            if !(8..=65536).contains(&slen) {
                continue;
            }
            let mut sbody = vec![0u8; slen - 4];
            if stream.read_exact(&mut sbody).is_err() {
                continue;
            }
            if let Err(err) = pg_server_handshake_scram(&mut stream, &expected_password) {
                pg_write_error(&mut stream, &err);
                if attempts >= limit + 4 {
                    break;
                }
                continue;
            }
            let _ = pg_write_msg(&mut stream, b'R', &0u32.to_be_bytes());
            let _ = pg_write_msg(&mut stream, b'Z', &[b'I']);
            let _ = stream.flush();

            pg_serve_queries(&mut stream, sql_handle, &mut handled, limit);
            if handled >= limit {
                break;
            }
        }
    });

    Ok(bound)
}

// ============================================================================
// Redis RESP2 Wire Protocol (`clarity:redis`)
// ============================================================================

static NEXT_REDIS_ID: AtomicI64 = AtomicI64::new(1);
static REDIS_CONNS: OnceLock<Mutex<BTreeMap<i64, TcpStream>>> = OnceLock::new();

fn redis_conns() -> &'static Mutex<BTreeMap<i64, TcpStream>> {
    REDIS_CONNS.get_or_init(|| Mutex::new(BTreeMap::new()))
}

pub fn resp_encode_command(parts: &[String]) -> String {
    let mut out = format!("*{}\r\n", parts.len());
    for p in parts {
        out.push_str(&format!("${}\r\n{}\r\n", p.len(), p));
    }
    out
}

fn resp_read_value<R: BufRead>(reader: &mut R) -> Result<JsonValue, String> {
    let mut line = String::new();
    let n = reader
        .read_line(&mut line)
        .map_err(|e| format!("RESP read failed: {e}"))?;
    if n == 0 {
        return Err("unexpected EOF reading RESP frame".to_string());
    }
    let trimmed = line.trim_end_matches(['\r', '\n']);
    let mut chars = trimmed.chars();
    let prefix = chars
        .next()
        .ok_or_else(|| "empty RESP frame".to_string())?;
    let rest = chars.as_str();
    match prefix {
        '+' => Ok(JsonValue::String(rest.to_string())),
        '-' => Err(rest.to_string()),
        ':' => {
            let v = rest
                .parse::<i64>()
                .map_err(|_| format!("invalid RESP integer '{rest}'"))?;
            Ok(JsonValue::Int(v))
        }
        '$' => {
            let len = rest
                .parse::<i64>()
                .map_err(|_| format!("invalid RESP bulk length '{rest}'"))?;
            if len < 0 {
                return Ok(JsonValue::Null);
            }
            let mut buf = vec![0u8; len as usize];
            reader
                .read_exact(&mut buf)
                .map_err(|e| format!("RESP bulk read failed: {e}"))?;
            let mut crlf = [0u8; 2];
            let _ = reader.read_exact(&mut crlf);
            Ok(JsonValue::String(
                String::from_utf8_lossy(&buf).into_owned(),
            ))
        }
        '*' => {
            let count = rest
                .parse::<i64>()
                .map_err(|_| format!("invalid RESP array count '{rest}'"))?;
            if count < 0 {
                return Ok(JsonValue::Null);
            }
            let mut arr = Vec::with_capacity(count as usize);
            for _ in 0..count {
                arr.push(resp_read_value(reader)?);
            }
            Ok(JsonValue::Array(arr))
        }
        other => Err(format!("unsupported RESP prefix '{other}'")),
    }
}

pub fn resp_decode_json(raw: &str) -> Result<String, String> {
    let mut cursor = std::io::Cursor::new(raw.as_bytes());
    let val = resp_read_value(&mut cursor)?;
    Ok(format_json(&val))
}

pub fn redis_connect(host: &str, port: i64) -> Result<i64, String> {
    let addr = format!("{host}:{port}");
    let stream = TcpStream::connect(&addr)
        .map_err(|e| format!("redis connect to {addr} failed: {e}"))?;
    let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
    let _ = stream.set_write_timeout(Some(Duration::from_secs(5)));
    let id = NEXT_REDIS_ID.fetch_add(1, Ordering::SeqCst);
    redis_conns()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .insert(id, stream);
    Ok(id)
}

fn redis_exec_raw(handle: i64, args: &[String]) -> Result<JsonValue, String> {
    let mut guard = redis_conns().lock().unwrap_or_else(|e| e.into_inner());
    let stream = guard
        .get_mut(&handle)
        .ok_or_else(|| format!("invalid redis connection handle {handle}"))?;
    let frame = resp_encode_command(args);
    stream
        .write_all(frame.as_bytes())
        .map_err(|e| format!("redis write failed: {e}"))?;
    let _ = stream.flush();
    let cloned = stream.try_clone().map_err(|e| e.to_string())?;
    let mut reader = BufReader::new(cloned);
    resp_read_value(&mut reader)
}

pub fn redis_command_json(handle: i64, args: &[String]) -> Result<String, String> {
    let v = redis_exec_raw(handle, args)?;
    Ok(format_json(&v))
}

pub fn redis_ping(handle: i64) -> Result<String, String> {
    match redis_exec_raw(handle, &["PING".to_string()])? {
        JsonValue::String(s) => Ok(s),
        other => Ok(format_json(&other)),
    }
}

pub fn redis_set(handle: i64, key: &str, value: &str) -> Result<bool, String> {
    let _ = redis_exec_raw(handle, &["SET".into(), key.into(), value.into()])?;
    Ok(true)
}

pub fn redis_set_ex(handle: i64, key: &str, value: &str, ttl_sec: i64) -> Result<bool, String> {
    let _ = redis_exec_raw(
        handle,
        &[
            "SET".into(),
            key.into(),
            value.into(),
            "EX".into(),
            ttl_sec.max(1).to_string(),
        ],
    )?;
    Ok(true)
}

pub fn redis_get(handle: i64, key: &str) -> Result<Option<String>, String> {
    match redis_exec_raw(handle, &["GET".into(), key.into()])? {
        JsonValue::Null => Ok(None),
        JsonValue::String(s) => Ok(Some(s)),
        other => Ok(Some(format_json(&other))),
    }
}

pub fn redis_del(handle: i64, key: &str) -> Result<i64, String> {
    match redis_exec_raw(handle, &["DEL".into(), key.into()])? {
        JsonValue::Int(n) => Ok(n),
        _ => Ok(0),
    }
}

pub fn redis_incr(handle: i64, key: &str) -> Result<i64, String> {
    match redis_exec_raw(handle, &["INCR".into(), key.into()])? {
        JsonValue::Int(n) => Ok(n),
        other => Err(format!("unexpected INCR response: {}", format_json(&other))),
    }
}

pub fn redis_hset(handle: i64, key: &str, field: &str, value: &str) -> Result<i64, String> {
    match redis_exec_raw(
        handle,
        &["HSET".into(), key.into(), field.into(), value.into()],
    )? {
        JsonValue::Int(n) => Ok(n),
        _ => Ok(0),
    }
}

pub fn redis_hget(handle: i64, key: &str, field: &str) -> Result<Option<String>, String> {
    match redis_exec_raw(handle, &["HGET".into(), key.into(), field.into()])? {
        JsonValue::Null => Ok(None),
        JsonValue::String(s) => Ok(Some(s)),
        other => Ok(Some(format_json(&other))),
    }
}

pub fn redis_lpush(handle: i64, key: &str, value: &str) -> Result<i64, String> {
    match redis_exec_raw(handle, &["LPUSH".into(), key.into(), value.into()])? {
        JsonValue::Int(n) => Ok(n),
        _ => Ok(0),
    }
}

pub fn redis_lrange(
    handle: i64,
    key: &str,
    start: i64,
    stop: i64,
) -> Result<Vec<String>, String> {
    match redis_exec_raw(
        handle,
        &[
            "LRANGE".into(),
            key.into(),
            start.to_string(),
            stop.to_string(),
        ],
    )? {
        JsonValue::Array(arr) => Ok(arr
            .into_iter()
            .map(|v| match v {
                JsonValue::String(s) => s,
                other => format_json(&other),
            })
            .collect()),
        _ => Ok(Vec::new()),
    }
}

pub fn redis_close(handle: i64) -> bool {
    redis_conns()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .remove(&handle)
        .is_some()
}

fn now_epoch_ms() -> u128 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_millis())
        .unwrap_or(0)
}

/// Starts a background RESP2 TCP server for offline testing & embedded Redis protocol workloads.
pub fn redis_mock_server_start(addr: &str, max_commands: i64) -> Result<String, String> {
    let bind = if addr.is_empty() { "127.0.0.1:0" } else { addr };
    let listener =
        TcpListener::bind(bind).map_err(|e| format!("redis mock bind failed on {bind}: {e}"))?;
    let bound = listener
        .local_addr()
        .map_err(|e| e.to_string())?
        .to_string();
    let limit = max_commands.max(1) as usize;

    std::thread::spawn(move || {
        let mut kv: BTreeMap<String, (String, Option<u128>)> = BTreeMap::new();
        let mut hashes: BTreeMap<String, BTreeMap<String, String>> = BTreeMap::new();
        let mut lists: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut handled = 0usize;

        for incoming in listener.incoming() {
            let Ok(mut stream) = incoming else { break };
            let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
            let Ok(cloned) = stream.try_clone() else {
                continue;
            };
            let mut reader = BufReader::new(cloned);

            while handled < limit {
                let Ok(val) = resp_read_value(&mut reader) else {
                    break;
                };
                let JsonValue::Array(items) = val else {
                    break;
                };
                let parts: Vec<String> = items
                    .into_iter()
                    .map(|v| match v {
                        JsonValue::String(s) => s,
                        other => format_json(&other),
                    })
                    .collect();
                if parts.is_empty() {
                    continue;
                }
                handled += 1;
                let cmd = parts[0].to_ascii_uppercase();
                let resp = match cmd.as_str() {
                    "PING" => {
                        if parts.len() > 1 {
                            format!("${}\r\n{}\r\n", parts[1].len(), parts[1])
                        } else {
                            "+PONG\r\n".to_string()
                        }
                    }
                    "ECHO" => {
                        let s = parts.get(1).map(String::as_str).unwrap_or("");
                        format!("${}\r\n{s}\r\n", s.len())
                    }
                    "SET" if parts.len() >= 3 => {
                        let exp = if parts.len() >= 5 && parts[3].eq_ignore_ascii_case("EX") {
                            parts[4]
                                .parse::<u128>()
                                .ok()
                                .map(|sec| now_epoch_ms() + sec * 1000)
                        } else {
                            None
                        };
                        kv.insert(parts[1].clone(), (parts[2].clone(), exp));
                        "+OK\r\n".to_string()
                    }
                    "GET" if parts.len() >= 2 => {
                        let now = now_epoch_ms();
                        let val = kv.get(&parts[1]).and_then(|(v, exp)| {
                            if exp.is_some_and(|e| now >= e) {
                                None
                            } else {
                                Some(v.clone())
                            }
                        });
                        match val {
                            Some(s) => format!("${}\r\n{s}\r\n", s.len()),
                            None => "$-1\r\n".to_string(),
                        }
                    }
                    "DEL" if parts.len() >= 2 => {
                        let mut removed = 0i64;
                        for k in &parts[1..] {
                            if kv.remove(k).is_some()
                                || hashes.remove(k).is_some()
                                || lists.remove(k).is_some()
                            {
                                removed += 1;
                            }
                        }
                        format!(":{removed}\r\n")
                    }
                    "INCR" if parts.len() >= 2 => {
                        let cur = kv
                            .get(&parts[1])
                            .and_then(|(v, _)| v.parse::<i64>().ok())
                            .unwrap_or(0);
                        let next = cur + 1;
                        kv.insert(parts[1].clone(), (next.to_string(), None));
                        format!(":{next}\r\n")
                    }
                    "HSET" if parts.len() >= 4 => {
                        let entry = hashes.entry(parts[1].clone()).or_default();
                        let is_new = entry.insert(parts[2].clone(), parts[3].clone()).is_none();
                        format!(":{}\r\n", if is_new { 1 } else { 0 })
                    }
                    "HGET" if parts.len() >= 3 => {
                        match hashes.get(&parts[1]).and_then(|m| m.get(&parts[2])) {
                            Some(s) => format!("${}\r\n{s}\r\n", s.len()),
                            None => "$-1\r\n".to_string(),
                        }
                    }
                    "LPUSH" if parts.len() >= 3 => {
                        let list = lists.entry(parts[1].clone()).or_default();
                        for v in &parts[2..] {
                            list.insert(0, v.clone());
                        }
                        format!(":{}\r\n", list.len())
                    }
                    "LRANGE" if parts.len() >= 4 => {
                        let list = lists.get(&parts[1]).cloned().unwrap_or_default();
                        let len = list.len() as i64;
                        let mut start = parts[2].parse::<i64>().unwrap_or(0);
                        let mut stop = parts[3].parse::<i64>().unwrap_or(-1);
                        if start < 0 {
                            start = (len + start).max(0);
                        }
                        if stop < 0 {
                            stop = len + stop;
                        }
                        let mut out = Vec::new();
                        if start <= stop && start < len {
                            let end = stop.min(len - 1) as usize;
                            for item in &list[start as usize..=end] {
                                out.push(item.clone());
                            }
                        }
                        let mut s = format!("*{}\r\n", out.len());
                        for item in out {
                            s.push_str(&format!("${}\r\n{item}\r\n", item.len()));
                        }
                        s
                    }
                    "QUIT" => {
                        let _ = stream.write_all(b"+OK\r\n");
                        break;
                    }
                    other => format!("-ERR unknown command '{other}'\r\n"),
                };
                if stream.write_all(resp.as_bytes()).is_err() {
                    break;
                }
                let _ = stream.flush();
            }
            if handled >= limit {
                break;
            }
        }
    });

    Ok(bound)
}

// ============================================================================
// Protobuf Binary Wire Codec & gRPC 5-Byte Framed RPC (`clarity:grpc`)
// ============================================================================

fn write_varint(out: &mut Vec<u8>, mut v: u64) {
    loop {
        let mut byte = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            byte |= 0x80;
        }
        out.push(byte);
        if v == 0 {
            break;
        }
    }
}

fn read_varint(data: &[u8], pos: &mut usize) -> Result<u64, String> {
    let mut result = 0u64;
    let mut shift = 0u32;
    while *pos < data.len() {
        let b = data[*pos];
        *pos += 1;
        result |= ((b & 0x7f) as u64) << shift;
        if (b & 0x80) == 0 {
            return Ok(result);
        }
        shift += 7;
        if shift >= 64 {
            return Err("protobuf varint overflow".to_string());
        }
    }
    Err("truncated protobuf varint".to_string())
}

fn encode_proto_fields(obj: &[(String, JsonValue)], out: &mut Vec<u8>) -> Result<(), String> {
    let mut entries: Vec<(u64, &JsonValue)> = Vec::new();
    for (k, v) in obj {
        let fnum = k
            .parse::<u64>()
            .map_err(|_| format!("protobuf field key '{k}' must be a positive field number"))?;
        if fnum == 0 {
            return Err("protobuf field number must be >= 1".to_string());
        }
        entries.push((fnum, v));
    }
    entries.sort_by_key(|(f, _)| *f);
    for (fnum, v) in entries {
        encode_proto_field(fnum, v, out)?;
    }
    Ok(())
}

fn encode_proto_field(fnum: u64, val: &JsonValue, out: &mut Vec<u8>) -> Result<(), String> {
    match val {
        JsonValue::Null => {}
        JsonValue::Bool(b) => {
            write_varint(out, fnum << 3);
            write_varint(out, if *b { 1 } else { 0 });
        }
        JsonValue::Int(n) => {
            write_varint(out, fnum << 3);
            write_varint(out, *n as u64);
        }
        JsonValue::Float(f) => {
            write_varint(out, (fnum << 3) | 1);
            out.extend_from_slice(&f.to_le_bytes());
        }
        JsonValue::String(s) => {
            write_varint(out, (fnum << 3) | 2);
            write_varint(out, s.len() as u64);
            out.extend_from_slice(s.as_bytes());
        }
        JsonValue::Object(nested) => {
            let mut sub = Vec::new();
            encode_proto_fields(nested, &mut sub)?;
            write_varint(out, (fnum << 3) | 2);
            write_varint(out, sub.len() as u64);
            out.extend_from_slice(&sub);
        }
        JsonValue::Array(items) => {
            for item in items {
                encode_proto_field(fnum, item, out)?;
            }
        }
    }
    Ok(())
}

pub fn proto_encode_json(json_str: &str) -> Result<String, String> {
    let val = parse_json(json_str).map_err(|e| format!("invalid JSON for protoEncode: {e}"))?;
    let JsonValue::Object(fields) = val else {
        return Err("protoEncode expects a JSON object keyed by field numbers".to_string());
    };
    let mut bytes = Vec::new();
    encode_proto_fields(&fields, &mut bytes)?;
    Ok(base64_encode(&bytes))
}

pub fn proto_decode_json(b64: &str) -> Result<String, String> {
    let data = base64_decode(b64)?;
    let mut pos = 0usize;
    let mut map: BTreeMap<u64, Vec<JsonValue>> = BTreeMap::new();
    while pos < data.len() {
        let tag = read_varint(&data, &mut pos)?;
        let fnum = tag >> 3;
        let wire = tag & 0x7;
        let decoded = match wire {
            0 => JsonValue::Int(read_varint(&data, &mut pos)? as i64),
            1 => {
                if pos + 8 > data.len() {
                    return Err("truncated protobuf 64-bit field".to_string());
                }
                let f = f64::from_le_bytes([
                    data[pos],
                    data[pos + 1],
                    data[pos + 2],
                    data[pos + 3],
                    data[pos + 4],
                    data[pos + 5],
                    data[pos + 6],
                    data[pos + 7],
                ]);
                pos += 8;
                JsonValue::Float(f)
            }
            2 => {
                let len = read_varint(&data, &mut pos)? as usize;
                if pos + len > data.len() {
                    return Err("truncated protobuf length-delimited field".to_string());
                }
                let slice = &data[pos..pos + len];
                pos += len;
                match std::str::from_utf8(slice) {
                    Ok(s) => JsonValue::String(s.to_string()),
                    Err(_) => JsonValue::String(base64_encode(slice)),
                }
            }
            5 => {
                if pos + 4 > data.len() {
                    return Err("truncated protobuf 32-bit field".to_string());
                }
                let bits = u32::from_le_bytes([
                    data[pos],
                    data[pos + 1],
                    data[pos + 2],
                    data[pos + 3],
                ]);
                pos += 4;
                JsonValue::Int(bits as i64)
            }
            other => return Err(format!("unsupported protobuf wire type {other}")),
        };
        map.entry(fnum).or_default().push(decoded);
    }

    let obj = map
        .into_iter()
        .map(|(k, mut vs)| {
            let v = if vs.len() == 1 {
                vs.remove(0)
            } else {
                JsonValue::Array(vs)
            };
            (k.to_string(), v)
        })
        .collect();
    Ok(format_json(&JsonValue::Object(obj)))
}

/// Encodes a base64 payload into the standard gRPC 5-byte Length-Prefixed-Message frame.
pub fn grpc_frame_encode(payload_b64: &str, compressed: bool) -> Result<String, String> {
    let raw = base64_decode(payload_b64)?;
    let mut frame = Vec::with_capacity(5 + raw.len());
    frame.push(if compressed { 1 } else { 0 });
    frame.extend_from_slice(&(raw.len() as u32).to_be_bytes());
    frame.extend_from_slice(&raw);
    Ok(base64_encode(&frame))
}

/// Decodes a standard gRPC 5-byte Length-Prefixed-Message frame into JSON `{compressed, length, payloadB64}`.
pub fn grpc_frame_decode(frame_b64: &str) -> Result<String, String> {
    let raw = base64_decode(frame_b64)?;
    if raw.len() < 5 {
        return Err("gRPC frame shorter than 5 bytes".to_string());
    }
    let compressed = raw[0] != 0;
    let len = u32::from_be_bytes([raw[1], raw[2], raw[3], raw[4]]) as usize;
    if raw.len() < 5 + len {
        return Err("truncated gRPC frame payload".to_string());
    }
    let payload_b64 = base64_encode(&raw[5..5 + len]);
    let obj = vec![
        ("compressed".to_string(), JsonValue::Bool(compressed)),
        ("length".to_string(), JsonValue::Int(len as i64)),
        ("payloadB64".to_string(), JsonValue::String(payload_b64)),
    ];
    Ok(format_json(&JsonValue::Object(obj)))
}

static NEXT_GRPC_ID: AtomicI64 = AtomicI64::new(1);
static GRPC_SERVICES: OnceLock<Mutex<BTreeMap<i64, GrpcService>>> = OnceLock::new();

fn grpc_services() -> &'static Mutex<BTreeMap<i64, GrpcService>> {
    GRPC_SERVICES.get_or_init(|| Mutex::new(BTreeMap::new()))
}

#[derive(Debug, Clone)]
struct GrpcService {
    name: String,
    methods: BTreeMap<String, String>,
}

pub fn grpc_service_new(name: &str) -> i64 {
    let id = NEXT_GRPC_ID.fetch_add(1, Ordering::SeqCst);
    grpc_services()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .insert(
            id,
            GrpcService {
                name: name.to_string(),
                methods: BTreeMap::new(),
            },
        );
    id
}

pub fn grpc_service_add_method(handle: i64, method: &str, response_template: &str) -> bool {
    let mut guard = grpc_services().lock().unwrap_or_else(|e| e.into_inner());
    let Some(svc) = guard.get_mut(&handle) else {
        return false;
    };
    svc.methods
        .insert(method.to_string(), response_template.to_string());
    true
}

pub fn grpc_service_close(handle: i64) -> bool {
    grpc_services()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .remove(&handle)
        .is_some()
}

fn expand_grpc_template(template: &str, req_json: &str) -> String {
    let mut out = template
        .replace("{{body}}", req_json)
        .replace("{body}", req_json);
    if let Ok(JsonValue::Object(fields)) = parse_json(req_json) {
        for (k, v) in fields {
            let s = match v {
                JsonValue::String(t) => t,
                other => format_json(&other),
            };
            out = out
                .replace(&format!("{{{{{k}}}}}"), &s)
                .replace(&format!("{{{k}}}"), &s);
        }
    }
    out
}

pub fn grpc_call_loopback(handle: i64, method: &str, request_json: &str) -> String {
    let guard = grpc_services().lock().unwrap_or_else(|e| e.into_inner());
    let Some(svc) = guard.get(&handle) else {
        return format_json(&JsonValue::Object(vec![
            ("status".into(), JsonValue::Int(5)),
            ("message".into(), JsonValue::String("NOT_FOUND".into())),
            ("payload".into(), JsonValue::String(String::new())),
        ]));
    };
    let Some(tpl) = svc.methods.get(method) else {
        return format_json(&JsonValue::Object(vec![
            ("status".into(), JsonValue::Int(12)),
            (
                "message".into(),
                JsonValue::String(format!("UNIMPLEMENTED: /{}/{}", svc.name, method)),
            ),
            ("payload".into(), JsonValue::String(String::new())),
        ]));
    };
    let payload = expand_grpc_template(tpl, request_json);
    format_json(&JsonValue::Object(vec![
        ("status".into(), JsonValue::Int(0)),
        ("message".into(), JsonValue::String("OK".into())),
        ("payload".into(), JsonValue::String(payload)),
    ]))
}

/// Starts a background TCP gRPC length-prefixed framed server for `service_handle`.
pub fn grpc_server_start(
    handle: i64,
    addr: &str,
    max_requests: i64,
) -> Result<String, String> {
    let bind = if addr.is_empty() { "127.0.0.1:0" } else { addr };
    let listener =
        TcpListener::bind(bind).map_err(|e| format!("gRPC bind failed on {bind}: {e}"))?;
    let bound = listener
        .local_addr()
        .map_err(|e| e.to_string())?
        .to_string();
    let limit = max_requests.max(1) as usize;

    std::thread::spawn(move || {
        for incoming in listener.incoming().take(limit) {
            let Ok(mut stream) = incoming else { continue };
            let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
            let mut reader = BufReader::new(match stream.try_clone() {
                Ok(c) => c,
                Err(_) => continue,
            });
            let mut req_line = String::new();
            if reader.read_line(&mut req_line).unwrap_or(0) == 0 {
                continue;
            }
            let path = req_line.split_whitespace().nth(1).unwrap_or("/");
            let method = path.rsplit('/').next().unwrap_or("");
            let mut content_len = 0usize;
            loop {
                let mut h = String::new();
                if reader.read_line(&mut h).unwrap_or(0) == 0 || h == "\r\n" || h == "\n" {
                    break;
                }
                if let Some((k, v)) = h.split_once(':')
                    && k.trim().eq_ignore_ascii_case("content-length")
                {
                    content_len = v.trim().parse::<usize>().unwrap_or(0);
                }
            }
            let mut raw = vec![0u8; content_len.min(4 * 1024 * 1024)];
            if content_len > 0 {
                let _ = reader.read_exact(&mut raw);
            }
            // Strip 5-byte gRPC Length-Prefixed-Message header if present
            let body_bytes = if raw.len() >= 5 {
                let flen = u32::from_be_bytes([raw[1], raw[2], raw[3], raw[4]]) as usize;
                if 5 + flen <= raw.len() {
                    &raw[5..5 + flen]
                } else {
                    &raw[..]
                }
            } else {
                &raw[..]
            };
            let req_str = String::from_utf8_lossy(body_bytes);
            let resp_json = grpc_call_loopback(handle, method, &req_str);
            let resp_bytes = resp_json.as_bytes();
            let mut framed = Vec::with_capacity(5 + resp_bytes.len());
            framed.push(0u8);
            framed.extend_from_slice(&(resp_bytes.len() as u32).to_be_bytes());
            framed.extend_from_slice(resp_bytes);
            let header = format!(
                "HTTP/1.1 200 OK\r\nContent-Type: application/grpc+json\r\ngrpc-status: 0\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                framed.len()
            );
            let _ = stream.write_all(header.as_bytes());
            let _ = stream.write_all(&framed);
            let _ = stream.flush();
        }
    });

    Ok(bound)
}

pub fn grpc_call_tcp(
    addr: &str,
    service: &str,
    method: &str,
    request_json: &str,
) -> Result<String, String> {
    let mut stream = TcpStream::connect(addr)
        .map_err(|e| format!("gRPC connect to {addr} failed: {e}"))?;
    let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
    let _ = stream.set_write_timeout(Some(Duration::from_secs(5)));
    let req_bytes = request_json.as_bytes();
    let mut framed = Vec::with_capacity(5 + req_bytes.len());
    framed.push(0u8);
    framed.extend_from_slice(&(req_bytes.len() as u32).to_be_bytes());
    framed.extend_from_slice(req_bytes);

    let header = format!(
        "POST /{service}/{method} HTTP/1.1\r\nHost: {addr}\r\nContent-Type: application/grpc+json\r\nTE: trailers\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        framed.len()
    );
    stream
        .write_all(header.as_bytes())
        .map_err(|e| format!("gRPC write failed: {e}"))?;
    stream
        .write_all(&framed)
        .map_err(|e| format!("gRPC body write failed: {e}"))?;
    let _ = stream.flush();

    let mut raw = Vec::new();
    stream
        .read_to_end(&mut raw)
        .map_err(|e| format!("gRPC read failed: {e}"))?;
    let sep = raw
        .windows(4)
        .position(|w| w == b"\r\n\r\n")
        .ok_or_else(|| "invalid gRPC HTTP response".to_string())?;
    let body = &raw[sep + 4..];
    if body.len() < 5 {
        return Err("truncated gRPC response frame".to_string());
    }
    let flen = u32::from_be_bytes([body[1], body[2], body[3], body[4]]) as usize;
    if 5 + flen > body.len() {
        return Err("truncated gRPC response payload".to_string());
    }
    Ok(String::from_utf8_lossy(&body[5..5 + flen]).into_owned())
}

/// Starts a real HTTP/2 (`h2c`) binary-framed gRPC server with HPACK headers,
/// 5-byte Length-Prefixed-Message `DATA` frames, and `grpc-status` trailing `HEADERS`.
pub fn grpc_h2_server_start(
    handle: i64,
    addr: &str,
    max_requests: i64,
) -> Result<String, String> {
    let bind = if addr.is_empty() { "127.0.0.1:0" } else { addr };
    let listener =
        TcpListener::bind(bind).map_err(|e| format!("gRPC/H2 bind failed on {bind}: {e}"))?;
    let bound = listener
        .local_addr()
        .map_err(|e| e.to_string())?
        .to_string();
    let limit = max_requests.max(1) as usize;

    std::thread::spawn(move || {
        let mut served = 0usize;
        for incoming in listener.incoming() {
            let Ok(mut stream) = incoming else { break };
            let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
            let mut preface = [0u8; 24];
            if stream.read_exact(&mut preface).is_err() || preface != H2_PREFACE {
                continue;
            }
            let _ = H2Frame {
                frame_type: FRAME_SETTINGS,
                flags: 0,
                stream_id: 0,
                payload: Vec::new(),
            }
            .write_to(&mut stream);
            let _ = stream.flush();

            let mut pending: BTreeMap<u32, (Vec<(String, String)>, Vec<u8>)> = BTreeMap::new();
            while served < limit {
                let Ok(frame) = H2Frame::read_from(&mut stream) else {
                    break;
                };
                match frame.frame_type {
                    FRAME_SETTINGS if (frame.flags & FLAG_ACK) == 0 => {
                        let _ = H2Frame {
                            frame_type: FRAME_SETTINGS,
                            flags: FLAG_ACK,
                            stream_id: 0,
                            payload: Vec::new(),
                        }
                        .write_to(&mut stream);
                        let _ = stream.flush();
                    }
                    FRAME_PING if (frame.flags & FLAG_ACK) == 0 => {
                        let _ = H2Frame {
                            frame_type: FRAME_PING,
                            flags: FLAG_ACK,
                            stream_id: 0,
                            payload: frame.payload,
                        }
                        .write_to(&mut stream);
                        let _ = stream.flush();
                    }
                    FRAME_HEADERS => {
                        let hdrs = hpack_decode(&frame.payload).unwrap_or_default();
                        let entry = pending.entry(frame.stream_id).or_default();
                        entry.0.extend(hdrs);
                        if (frame.flags & FLAG_END_STREAM) != 0 {
                            let (req_hdrs, body) = pending.remove(&frame.stream_id).unwrap_or_default();
                            dispatch_grpc_h2_stream(&mut stream, handle, frame.stream_id, &req_hdrs, &body);
                            served += 1;
                        }
                    }
                    FRAME_DATA => {
                        let entry = pending.entry(frame.stream_id).or_default();
                        entry.1.extend_from_slice(&frame.payload);
                        if (frame.flags & FLAG_END_STREAM) != 0 {
                            let (req_hdrs, body) = pending.remove(&frame.stream_id).unwrap_or_default();
                            dispatch_grpc_h2_stream(&mut stream, handle, frame.stream_id, &req_hdrs, &body);
                            served += 1;
                        }
                    }
                    FRAME_GOAWAY => break,
                    _ => {}
                }
            }
            drain_and_close(&mut stream);
            if served >= limit {
                break;
            }
        }
    });

    Ok(bound)
}

fn dispatch_grpc_h2_stream(
    stream: &mut TcpStream,
    handle: i64,
    stream_id: u32,
    req_hdrs: &[(String, String)],
    raw_body: &[u8],
) {
    let path = req_hdrs
        .iter()
        .find(|(k, _)| k == ":path")
        .map(|(_, v)| v.as_str())
        .unwrap_or("/");
    let method = path.rsplit('/').next().unwrap_or("");
    let body_bytes = if raw_body.len() >= 5 {
        let flen = u32::from_be_bytes([raw_body[1], raw_body[2], raw_body[3], raw_body[4]]) as usize;
        if 5 + flen <= raw_body.len() {
            &raw_body[5..5 + flen]
        } else {
            raw_body
        }
    } else {
        raw_body
    };
    let req_str = String::from_utf8_lossy(body_bytes);
    let resp_json = grpc_call_loopback(handle, method, &req_str);
    let (grpc_status, grpc_msg) = match parse_json(&resp_json) {
        Ok(JsonValue::Object(ref fields)) => {
            let st = fields
                .iter()
                .find(|(k, _)| k == "status")
                .and_then(|(_, v)| v.as_i64())
                .unwrap_or(0);
            let msg = fields
                .iter()
                .find(|(k, _)| k == "message")
                .and_then(|(_, v)| v.as_str())
                .unwrap_or("OK")
                .to_string();
            (st, msg)
        }
        _ => (0, "OK".to_string()),
    };
    let resp_bytes = resp_json.as_bytes();
    let mut framed = Vec::with_capacity(5 + resp_bytes.len());
    framed.push(0u8);
    framed.extend_from_slice(&(resp_bytes.len() as u32).to_be_bytes());
    framed.extend_from_slice(resp_bytes);

    let init_hdrs = vec![
        (":status".to_string(), "200".to_string()),
        ("content-type".to_string(), "application/grpc+json".to_string()),
    ];
    let _ = H2Frame {
        frame_type: FRAME_HEADERS,
        flags: FLAG_END_HEADERS,
        stream_id,
        payload: hpack_encode(&init_hdrs),
    }
    .write_to(stream);
    let _ = H2Frame {
        frame_type: FRAME_DATA,
        flags: 0,
        stream_id,
        payload: framed,
    }
    .write_to(stream);
    let trailers = vec![
        ("grpc-status".to_string(), grpc_status.to_string()),
        ("grpc-message".to_string(), grpc_msg),
    ];
    let _ = H2Frame {
        frame_type: FRAME_HEADERS,
        flags: FLAG_END_HEADERS | FLAG_END_STREAM,
        stream_id,
        payload: hpack_encode(&trailers),
    }
    .write_to(stream);
    let _ = stream.flush();
}

/// Sends a real HTTP/2 (`h2c`) gRPC unary RPC (`POST /Service/Method`, `application/grpc+json`,
/// 5-byte LPM `DATA` frame, and `grpc-status` trailer verification).
pub fn grpc_call_h2(
    addr: &str,
    service: &str,
    method: &str,
    request_json: &str,
) -> Result<String, String> {
    let mut stream = TcpStream::connect(addr)
        .map_err(|e| format!("gRPC/H2 connect to {addr} failed: {e}"))?;
    let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
    let _ = stream.set_write_timeout(Some(Duration::from_secs(5)));

    stream
        .write_all(H2_PREFACE)
        .map_err(|e| format!("gRPC/H2 preface write failed: {e}"))?;
    H2Frame {
        frame_type: FRAME_SETTINGS,
        flags: 0,
        stream_id: 0,
        payload: Vec::new(),
    }
    .write_to(&mut stream)?;

    let req_hdrs = vec![
        (":method".to_string(), "POST".to_string()),
        (":scheme".to_string(), "http".to_string()),
        (":authority".to_string(), addr.to_string()),
        (":path".to_string(), format!("/{service}/{method}")),
        ("content-type".to_string(), "application/grpc+json".to_string()),
        ("te".to_string(), "trailers".to_string()),
    ];
    H2Frame {
        frame_type: FRAME_HEADERS,
        flags: FLAG_END_HEADERS,
        stream_id: 1,
        payload: hpack_encode(&req_hdrs),
    }
    .write_to(&mut stream)?;

    let req_bytes = request_json.as_bytes();
    let mut framed = Vec::with_capacity(5 + req_bytes.len());
    framed.push(0u8);
    framed.extend_from_slice(&(req_bytes.len() as u32).to_be_bytes());
    framed.extend_from_slice(req_bytes);
    H2Frame {
        frame_type: FRAME_DATA,
        flags: FLAG_END_STREAM,
        stream_id: 1,
        payload: framed,
    }
    .write_to(&mut stream)?;
    let _ = stream.flush();

    let mut resp_hdrs: Vec<(String, String)> = Vec::new();
    let mut resp_data: Vec<u8> = Vec::new();
    loop {
        let frame = H2Frame::read_from(&mut stream)?;
        match frame.frame_type {
            FRAME_SETTINGS if (frame.flags & FLAG_ACK) == 0 => {
                let _ = H2Frame {
                    frame_type: FRAME_SETTINGS,
                    flags: FLAG_ACK,
                    stream_id: 0,
                    payload: Vec::new(),
                }
                .write_to(&mut stream);
                let _ = stream.flush();
            }
            FRAME_HEADERS if frame.stream_id == 1 => {
                resp_hdrs.extend(hpack_decode(&frame.payload)?);
                if (frame.flags & FLAG_END_STREAM) != 0 {
                    break;
                }
            }
            FRAME_DATA if frame.stream_id == 1 => {
                resp_data.extend_from_slice(&frame.payload);
                if (frame.flags & FLAG_END_STREAM) != 0 {
                    break;
                }
            }
            FRAME_GOAWAY | FRAME_RST_STREAM => break,
            _ => {}
        }
    }

    let grpc_status = resp_hdrs
        .iter()
        .rev()
        .find(|(k, _)| k == "grpc-status")
        .and_then(|(_, v)| v.parse::<i64>().ok())
        .unwrap_or(0);
    if grpc_status != 0 {
        let msg = resp_hdrs
            .iter()
            .rev()
            .find(|(k, _)| k == "grpc-message")
            .map(|(_, v)| v.as_str())
            .unwrap_or("gRPC error");
        return Err(format!("gRPC/H2 status {grpc_status}: {msg}"));
    }
    if resp_data.len() < 5 {
        return Err("truncated gRPC/H2 DATA response frame".to_string());
    }
    let flen = u32::from_be_bytes([resp_data[1], resp_data[2], resp_data[3], resp_data[4]]) as usize;
    if 5 + flen > resp_data.len() {
        return Err("truncated gRPC/H2 DATA payload".to_string());
    }
    Ok(String::from_utf8_lossy(&resp_data[5..5 + flen]).into_owned())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pbkdf2_scram_sha256_and_grpc_h2_roundtrip() {
        // RFC 6070 / PBKDF2-HMAC-SHA256 standard vector ("password", "salt", 1)
        let dk = pbkdf2_hmac_sha256(b"password", b"salt", 1);
        assert_eq!(
            hex_encode(&dk),
            "120fb6cffcf8b32c43e7225256c4f837a86548c92ccc35480805987cb70be17b"
        );

        // Live PostgreSQL SCRAM-SHA-256 auth: valid password succeeds, wrong password fails.
        let db = sql::open_memory();
        sql::exec(db, "CREATE TABLE items (id INTEGER PRIMARY KEY, name TEXT)", &[]).unwrap();
        sql::exec(db, "INSERT INTO items (id, name) VALUES (1, 'clarity')", &[]).unwrap();
        let addr = pg_mock_server_start_scram("127.0.0.1:0", db, "s3cr3t-pg", 4).unwrap();
        let (host, port_s) = addr.rsplit_once(':').unwrap();
        let port: i64 = port_s.parse().unwrap();

        let bad = pg_connect(host, port, "postgres", "app", "wrong-pass");
        assert!(bad.is_err(), "wrong SCRAM password must fail");

        let conn = pg_connect(host, port, "postgres", "app", "s3cr3t-pg").unwrap();
        let rows = pg_query_json(conn, "SELECT name FROM items WHERE id = 1").unwrap();
        assert!(rows.contains("clarity"), "rows: {rows}");
        pg_close(conn);
        sql::close(db);

        // Live HTTP/2 gRPC server + client with trailers
        let svc = grpc_service_new("Greeter");
        grpc_service_add_method(svc, "SayHello", r#"{"greeting":"hi {{name}}"}"#);
        let h2_addr = grpc_h2_server_start(svc, "127.0.0.1:0", 2).unwrap();
        let resp = grpc_call_h2(&h2_addr, "Greeter", "SayHello", r#"{"name":"Dominic"}"#).unwrap();
        assert!(resp.contains("hi Dominic"), "grpc h2 resp: {resp}");
        grpc_service_close(svc);
    }
}
