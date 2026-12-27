//! Zero-dependency HTTP/1.1 router, in-memory loopback dispatcher, TCP client/server,
//! and JSON-RPC 2.0 helpers (`clarity:http`).

use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::atomic::{AtomicI64, Ordering};
use std::sync::{Mutex, OnceLock};
use std::time::Duration;

use crate::lsp::json::{JsonValue, parse_json};
use crate::std_pkgs::json::format_json;

static NEXT_ROUTER_ID: AtomicI64 = AtomicI64::new(1);
static ROUTERS: OnceLock<Mutex<BTreeMap<i64, HttpRouter>>> = OnceLock::new();

fn routers() -> &'static Mutex<BTreeMap<i64, HttpRouter>> {
    ROUTERS.get_or_init(|| Mutex::new(BTreeMap::new()))
}

#[derive(Debug, Clone)]
struct RouteEntry {
    method: String,
    pattern: String,
    status: i64,
    content_type: String,
    body_template: String,
}

#[derive(Debug, Default, Clone)]
struct HttpRouter {
    routes: Vec<RouteEntry>,
}

pub fn router_new() -> i64 {
    let id = NEXT_ROUTER_ID.fetch_add(1, Ordering::SeqCst);
    let mut guard = routers().lock().unwrap_or_else(|e| e.into_inner());
    guard.insert(id, HttpRouter::default());
    id
}

pub fn router_add(
    id: i64,
    method: &str,
    pattern: &str,
    status: i64,
    content_type: &str,
    body_template: &str,
) -> bool {
    let mut guard = routers().lock().unwrap_or_else(|e| e.into_inner());
    let Some(router) = guard.get_mut(&id) else {
        return false;
    };
    router.routes.push(RouteEntry {
        method: method.to_ascii_uppercase(),
        pattern: pattern.to_string(),
        status,
        content_type: content_type.to_string(),
        body_template: body_template.to_string(),
    });
    true
}

pub fn router_close(id: i64) -> bool {
    let mut guard = routers().lock().unwrap_or_else(|e| e.into_inner());
    guard.remove(&id).is_some()
}

pub fn parse_query_map(url: &str) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    let Some((_, qs)) = url.split_once('?') else {
        return map;
    };
    for pair in qs.split('&') {
        if pair.is_empty() {
            continue;
        }
        let (k, v) = pair.split_once('=').unwrap_or((pair, ""));
        map.insert(percent_decode(k), percent_decode(v));
    }
    map
}

pub fn parse_query_json(url: &str) -> String {
    let obj = parse_query_map(url)
        .into_iter()
        .map(|(k, v)| (k, JsonValue::String(v)))
        .collect();
    format_json(&JsonValue::Object(obj))
}

fn percent_decode(input: &str) -> String {
    let bytes = input.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'+' {
            out.push(b' ');
            i += 1;
        } else if bytes[i] == b'%'
            && i + 2 < bytes.len()
            && let (Some(hi), Some(lo)) = (hex_val(bytes[i + 1]), hex_val(bytes[i + 2]))
        {
            out.push((hi << 4) | lo);
            i += 3;
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}

fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

pub fn match_route(pattern: &str, url: &str) -> Option<BTreeMap<String, String>> {
    let path = url.split('?').next().unwrap_or(url);
    let pat_segs: Vec<&str> = pattern
        .trim_matches('/')
        .split('/')
        .filter(|s| !s.is_empty())
        .collect();
    let path_segs: Vec<&str> = path
        .trim_matches('/')
        .split('/')
        .filter(|s| !s.is_empty())
        .collect();
    let mut params = BTreeMap::new();
    let mut pi = 0usize;
    let mut si = 0usize;
    while pi < pat_segs.len() {
        let seg = pat_segs[pi];
        if seg == "*" {
            let rest = path_segs[si..].join("/");
            params.insert("wildcard".to_string(), rest);
            return Some(params);
        }
        if si >= path_segs.len() {
            return None;
        }
        if seg.starts_with('{') && seg.ends_with('}') && seg.len() > 2 {
            let name = &seg[1..seg.len() - 1];
            params.insert(name.to_string(), percent_decode(path_segs[si]));
        } else if seg.starts_with(':') && seg.len() > 1 {
            let name = &seg[1..];
            params.insert(name.to_string(), percent_decode(path_segs[si]));
        } else if seg != path_segs[si] {
            return None;
        }
        pi += 1;
        si += 1;
    }
    if si == path_segs.len() {
        Some(params)
    } else {
        None
    }
}

pub fn match_route_json(pattern: &str, url: &str) -> String {
    let root = if let Some(params) = match_route(pattern, url) {
        let pobj = params
            .into_iter()
            .map(|(k, v)| (k, JsonValue::String(v)))
            .collect();
        vec![
            ("matched".to_string(), JsonValue::Bool(true)),
            ("params".to_string(), JsonValue::Object(pobj)),
        ]
    } else {
        vec![
            ("matched".to_string(), JsonValue::Bool(false)),
            ("params".to_string(), JsonValue::Object(Vec::new())),
        ]
    };
    format_json(&JsonValue::Object(root))
}

fn expand_template(
    template: &str,
    method: &str,
    path: &str,
    body: &str,
    params: &BTreeMap<String, String>,
    query: &BTreeMap<String, String>,
) -> String {
    let mut out = template.to_string();
    out = out.replace("{{method}}", method).replace("{method}", method);
    out = out.replace("{{path}}", path).replace("{path}", path);
    out = out.replace("{{body}}", body).replace("{body}", body);
    for (k, v) in params {
        out = out
            .replace(&format!("{{{{{k}}}}}"), v)
            .replace(&format!("{{{k}}}"), v)
            .replace(&format!("{{{{param.{k}}}}}"), v)
            .replace(&format!("{{param.{k}}}"), v);
    }
    for (k, v) in query {
        out = out
            .replace(&format!("{{{{query.{k}}}}}"), v)
            .replace(&format!("{{query.{k}}}"), v);
    }
    out
}

pub struct LoopbackResponse {
    pub status: i64,
    pub content_type: String,
    pub body: String,
    pub params: BTreeMap<String, String>,
    pub query: BTreeMap<String, String>,
}

pub fn router_dispatch(id: i64, method: &str, url: &str, body: &str) -> LoopbackResponse {
    let upper = method.to_ascii_uppercase();
    let path = url.split('?').next().unwrap_or(url);
    let query = parse_query_map(url);
    let router_opt = {
        let guard = routers().lock().unwrap_or_else(|e| e.into_inner());
        guard.get(&id).cloned()
    };
    if let Some(router) = router_opt {
        for route in &router.routes {
            if (route.method == upper || route.method == "ANY" || route.method == "*")
                && let Some(params) = match_route(&route.pattern, url)
            {
                let rendered = expand_template(
                    &route.body_template,
                    &upper,
                    path,
                    body,
                    &params,
                    &query,
                );
                return LoopbackResponse {
                    status: route.status,
                    content_type: route.content_type.clone(),
                    body: rendered,
                    params,
                    query,
                };
            }
        }
    }
    LoopbackResponse {
        status: 404,
        content_type: "application/json".to_string(),
        body: format!(r#"{{"error":"not found","path":"{}"}}"#, path),
        params: BTreeMap::new(),
        query,
    }
}

pub fn router_dispatch_json(id: i64, method: &str, url: &str, body: &str) -> String {
    let resp = router_dispatch(id, method, url, body);
    let headers = vec![(
        "content-type".to_string(),
        JsonValue::String(resp.content_type),
    )];
    let pobj = resp
        .params
        .into_iter()
        .map(|(k, v)| (k, JsonValue::String(v)))
        .collect();
    let qobj = resp
        .query
        .into_iter()
        .map(|(k, v)| (k, JsonValue::String(v)))
        .collect();
    let root = vec![
        ("status".to_string(), JsonValue::Int(resp.status)),
        ("headers".to_string(), JsonValue::Object(headers)),
        ("body".to_string(), JsonValue::String(resp.body)),
        ("params".to_string(), JsonValue::Object(pobj)),
        ("query".to_string(), JsonValue::Object(qobj)),
    ];
    format_json(&JsonValue::Object(root))
}

fn status_reason(code: i64) -> &'static str {
    match code {
        200 => "OK",
        201 => "Created",
        204 => "No Content",
        400 => "Bad Request",
        401 => "Unauthorized",
        403 => "Forbidden",
        404 => "Not Found",
        405 => "Method Not Allowed",
        500 => "Internal Server Error",
        _ => "OK",
    }
}

fn handle_http_connection(mut stream: TcpStream, router_id: i64) -> Result<(), String> {
    let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
    let mut reader = BufReader::new(
        stream
            .try_clone()
            .map_err(|e| format!("failed to clone tcp stream: {e}"))?,
    );
    let mut req_line = String::new();
    if reader
        .read_line(&mut req_line)
        .map_err(|e| format!("failed to read request line: {e}"))?
        == 0
    {
        return Ok(());
    }
    let parts: Vec<&str> = req_line.trim().split_whitespace().collect();
    if parts.len() < 2 {
        return Ok(());
    }
    let method = parts[0];
    let target = parts[1];
    let mut content_len = 0usize;
    loop {
        let mut line = String::new();
        let n = reader
            .read_line(&mut line)
            .map_err(|e| format!("failed to read header: {e}"))?;
        if n == 0 || line == "\r\n" || line == "\n" {
            break;
        }
        if let Some((k, v)) = line.split_once(':')
            && k.trim().eq_ignore_ascii_case("content-length")
        {
            content_len = v.trim().parse::<usize>().unwrap_or(0);
        }
    }
    let mut body_bytes = vec![0u8; content_len];
    if content_len > 0 {
        reader
            .read_exact(&mut body_bytes)
            .map_err(|e| format!("failed to read request body: {e}"))?;
    }
    let body = String::from_utf8_lossy(&body_bytes);
    let resp = router_dispatch(router_id, method, target, &body);
    let header = format!(
        "HTTP/1.1 {} {}\r\nContent-Type: {}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        resp.status,
        status_reason(resp.status),
        resp.content_type,
        resp.body.len()
    );
    stream
        .write_all(header.as_bytes())
        .map_err(|e| format!("failed to write http header: {e}"))?;
    stream
        .write_all(resp.body.as_bytes())
        .map_err(|e| format!("failed to write http body: {e}"))?;
    let _ = stream.flush();
    Ok(())
}

/// Bind a real TCP HTTP/1.1 listener and serve up to `max_requests` on a background thread.
/// Returns the bound `http://host:port` base URL immediately so callers can send live requests.
pub fn server_start(router_id: i64, addr: &str, max_requests: i64) -> Result<String, String> {
    let listener =
        TcpListener::bind(addr).map_err(|e| format!("failed to bind http listener {addr}: {e}"))?;
    let local = listener
        .local_addr()
        .map_err(|e| format!("failed to query listener address: {e}"))?;
    let limit = max_requests.max(1) as usize;
    std::thread::spawn(move || {
        for stream in listener.incoming().take(limit) {
            if let Ok(s) = stream {
                let _ = handle_http_connection(s, router_id);
            }
        }
    });
    Ok(format!("http://{local}"))
}

/// Perform a real HTTP/1.1 or HTTPS (TLS 1.3) request over TCP (`http://` or `https://`)
/// and return JSON: `{"status":200,"headers":{...},"body":"..."}`.
pub fn fetch_json(
    method: &str,
    url: &str,
    body: &str,
    headers_json: &str,
) -> Result<String, String> {
    if url.starts_with("https://") {
        return crate::std_pkgs::tls::https_fetch_json(method, url, body, headers_json);
    }
    let stripped = url
        .strip_prefix("http://")
        .ok_or_else(|| format!("clarity:http fetch supports http:// and https:// URLs, got '{url}'"))?;
    let (host_port, path) = match stripped.split_once('/') {
        Some((hp, rest)) => (hp, format!("/{rest}")),
        None => (stripped, "/".to_string()),
    };
    let addr = if host_port.contains(':') {
        host_port.to_string()
    } else {
        format!("{host_port}:80")
    };
    let mut stream =
        TcpStream::connect(&addr).map_err(|e| format!("http connect to {addr} failed: {e}"))?;
    let _ = stream.set_read_timeout(Some(Duration::from_secs(10)));
    let _ = stream.set_write_timeout(Some(Duration::from_secs(10)));

    let mut req = format!(
        "{} {} HTTP/1.1\r\nHost: {}\r\nConnection: close\r\n",
        method.to_ascii_uppercase(),
        path,
        host_port
    );
    if !headers_json.trim().is_empty()
        && let Ok(JsonValue::Object(hmap)) = parse_json(headers_json)
    {
        for (k, v) in hmap {
            let val = match v {
                JsonValue::String(s) => s,
                other => format_json(&other),
            };
            req.push_str(&format!("{k}: {val}\r\n"));
        }
    }
    if !body.is_empty() {
        req.push_str(&format!("Content-Length: {}\r\n", body.len()));
    }
    req.push_str("\r\n");
    stream
        .write_all(req.as_bytes())
        .map_err(|e| format!("http write failed: {e}"))?;
    if !body.is_empty() {
        stream
            .write_all(body.as_bytes())
            .map_err(|e| format!("http body write failed: {e}"))?;
    }
    let _ = stream.flush();

    let mut raw = Vec::new();
    stream
        .read_to_end(&mut raw)
        .map_err(|e| format!("http read failed: {e}"))?;

    let split = raw
        .windows(4)
        .position(|w| w == b"\r\n\r\n")
        .ok_or_else(|| "malformed HTTP response (missing header terminator)".to_string())?;
    let head_str = String::from_utf8_lossy(&raw[..split]);
    let body_raw = &raw[split + 4..];

    let mut lines = head_str.lines();
    let status_line = lines.next().unwrap_or("");
    let status = status_line
        .split_whitespace()
        .nth(1)
        .and_then(|s| s.parse::<i64>().ok())
        .unwrap_or(0);
    let mut headers = Vec::new();
    let mut is_chunked = false;
    for line in lines {
        if let Some((k, v)) = line.split_once(':') {
            let lk = k.trim().to_ascii_lowercase();
            let lv = v.trim().to_string();
            if lk == "transfer-encoding" && lv.to_ascii_lowercase().contains("chunked") {
                is_chunked = true;
            }
            headers.push((lk, JsonValue::String(lv)));
        }
    }
    let decoded_body = if is_chunked {
        decode_chunked(body_raw)
    } else {
        body_raw.to_vec()
    };

    let root = vec![
        ("status".to_string(), JsonValue::Int(status)),
        ("headers".to_string(), JsonValue::Object(headers)),
        (
            "body".to_string(),
            JsonValue::String(String::from_utf8_lossy(&decoded_body).into_owned()),
        ),
    ];
    Ok(format_json(&JsonValue::Object(root)))
}

fn decode_chunked(raw: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < raw.len() {
        let Some(rel_end) = raw[i..].windows(2).position(|w| w == b"\r\n") else {
            break;
        };
        let size_str = String::from_utf8_lossy(&raw[i..i + rel_end]);
        let size = usize::from_str_radix(size_str.trim().split(';').next().unwrap_or("0"), 16)
            .unwrap_or(0);
        i += rel_end + 2;
        if size == 0 || i + size > raw.len() {
            break;
        }
        out.extend_from_slice(&raw[i..i + size]);
        i += size + 2;
    }
    out
}

pub fn jsonrpc_request(id: i64, method: &str, params_json: &str) -> String {
    let params = parse_json(params_json).unwrap_or(JsonValue::Object(Vec::new()));
    let obj = vec![
        ("jsonrpc".to_string(), JsonValue::String("2.0".to_string())),
        ("id".to_string(), JsonValue::Int(id)),
        ("method".to_string(), JsonValue::String(method.to_string())),
        ("params".to_string(), params),
    ];
    format_json(&JsonValue::Object(obj))
}

pub fn jsonrpc_ok(id: i64, result_json: &str) -> String {
    let result = parse_json(result_json).unwrap_or(JsonValue::String(result_json.to_string()));
    let obj = vec![
        ("jsonrpc".to_string(), JsonValue::String("2.0".to_string())),
        ("id".to_string(), JsonValue::Int(id)),
        ("result".to_string(), result),
    ];
    format_json(&JsonValue::Object(obj))
}

pub fn jsonrpc_error(id: i64, code: i64, message: &str) -> String {
    let err = vec![
        ("code".to_string(), JsonValue::Int(code)),
        (
            "message".to_string(),
            JsonValue::String(message.to_string()),
        ),
    ];
    let obj = vec![
        ("jsonrpc".to_string(), JsonValue::String("2.0".to_string())),
        ("id".to_string(), JsonValue::Int(id)),
        ("error".to_string(), JsonValue::Object(err)),
    ];
    format_json(&JsonValue::Object(obj))
}
