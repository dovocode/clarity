use std::fs;
use std::io::{Read, Write};
use std::net::{IpAddr, Ipv4Addr, TcpListener};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{SystemTime, UNIX_EPOCH};

use clarity::ast::Target;
use clarity::codegen;
use clarity::compile_path;
use clarity::diagnostics::render_diagnostics;
use clarity::std_pkgs::http;
use clarity::std_pkgs::http2::{h2s_server_start_with_chain, h2s_server_start_with_cipher};
use clarity::std_pkgs::tls::{
    https_server_start_mtls, https_server_start_with_chain, https_server_start_with_cipher,
};
use clarity::std_pkgs::x509::{
    CertIdHash, CertKey, CertSpec, CertSpecExt, CrlSpec, DnAttribute, ExtKeyUsage, OcspCertStatus,
    OcspResponseSpec, mint_ocsp_response_p256, mint_x509_crl_p256, mint_x509_v3_ext,
    mint_x509_v3_p256, pem_encode_cert, pem_encode_crl, pem_encode_pkcs8_p256,
};

static COUNTER: AtomicU64 = AtomicU64::new(0);

fn clarity_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_clarity"))
}

fn temp_dir(prefix: &str) -> PathBuf {
    let n = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "clarity-tlsx509-{prefix}-{}-{n}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn write_project(dir: &Path, name: &str, main_clarity: &str) {
    let src_dir = dir.join("src");
    fs::create_dir_all(&src_dir).expect("create src dir");
    fs::write(
        dir.join("clarity.toml"),
        format!("[project]\nname = \"{name}\"\nentry = \"src/main.clarity\"\n\n[targets]\n"),
    )
    .expect("write clarity.toml");
    fs::write(src_dir.join("main.clarity"), main_clarity).expect("write main.clarity");
}

fn assert_ok_stdout(out: &std::process::Output, label: &str) -> String {
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(
        out.status.success(),
        "{label} failed (status {:?})\n--- stdout ---\n{stdout}\n--- stderr ---\n{stderr}",
        out.status.code()
    );
    stdout
}

fn escape_clarity_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 16);
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            _ => out.push(ch),
        }
    }
    out
}

fn build_p256_test_pki() -> (Vec<Vec<u8>>, CertKey, String, String, String) {
    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs() as i64;
    let not_before = now - 3600;
    let not_after = now + 86_400;

    let root_secret = [0x11u8; 32];
    let inter_secret = [0x22u8; 32];
    let leaf_secret = [0x33u8; 32];
    let wrong_root_secret = [0x44u8; 32];

    let root_der = mint_x509_v3_p256(
        &CertSpec {
            subject_cn: "Clarity Test Root CA".into(),
            issuer_cn: "Clarity Test Root CA".into(),
            serial: 1,
            not_before_unix: not_before,
            not_after_unix: not_after,
            is_ca: true,
            path_len: Some(1),
            san_dns: vec![],
            san_ips: vec![],
        },
        &root_secret,
        &root_secret,
    )
    .expect("mint root CA");

    let inter_der = mint_x509_v3_p256(
        &CertSpec {
            subject_cn: "Clarity Test Intermediate CA".into(),
            issuer_cn: "Clarity Test Root CA".into(),
            serial: 2,
            not_before_unix: not_before,
            not_after_unix: not_after,
            is_ca: true,
            path_len: Some(0),
            san_dns: vec![],
            san_ips: vec![],
        },
        &inter_secret,
        &root_secret,
    )
    .expect("mint intermediate CA");

    let leaf_der = mint_x509_v3_p256(
        &CertSpec {
            subject_cn: "api.clarity.dev".into(),
            issuer_cn: "Clarity Test Intermediate CA".into(),
            serial: 3,
            not_before_unix: not_before,
            not_after_unix: not_after,
            is_ca: false,
            path_len: None,
            san_dns: vec!["*.clarity.dev".into(), "localhost".into()],
            san_ips: vec![IpAddr::V4(Ipv4Addr::new(127, 0, 0, 1))],
        },
        &leaf_secret,
        &inter_secret,
    )
    .expect("mint leaf cert");

    let wrong_root_der = mint_x509_v3_p256(
        &CertSpec {
            subject_cn: "Untrusted Root CA".into(),
            issuer_cn: "Untrusted Root CA".into(),
            serial: 99,
            not_before_unix: not_before,
            not_after_unix: not_after,
            is_ca: true,
            path_len: Some(1),
            san_dns: vec![],
            san_ips: vec![],
        },
        &wrong_root_secret,
        &wrong_root_secret,
    )
    .expect("mint wrong root");

    let chain_pem = format!("{}{}", pem_encode_cert(&leaf_der), pem_encode_cert(&inter_der));
    let root_pem = pem_encode_cert(&root_der);
    let wrong_root_pem = pem_encode_cert(&wrong_root_der);
    (
        vec![leaf_der, inter_der],
        CertKey::P256(leaf_secret),
        chain_pem,
        root_pem,
        wrong_root_pem,
    )
}

fn run_wasm_live_with_native_rt(wasm_path: &Path) -> String {
    let runner_js = r#"
const fs = require('node:fs');
const { Worker, isMainThread, parentPort, workerData } = require('node:worker_threads');

if (!isMainThread) {
  const { spawn } = require('node:child_process');
  const sab = workerData.sab;
  const ctrl = new Int32Array(sab, 0, 4);
  const data = new Uint8Array(sab, 16);
  const child = spawn(workerData.clarityBin, ['__native-rt'], { stdio: ['pipe', 'pipe', 'inherit'] });
  let pending = Buffer.alloc(0);
  let waitingKind = -1;
  function skipVal(buf, off, kind) {
    const need = (n) => off + n <= buf.length;
    const skipStr = () => {
      if (!need(4)) return -1;
      const n = buf.readUInt32LE(off);
      off += 4;
      if (!need(n)) return -1;
      return off + n;
    };
    switch (kind) {
      case 0: return off; // Void
      case 1: case 2: case 3: case 7: return need(8) ? off + 8 : -1;
      case 4: return skipStr();
      case 5: {
        if (!need(4)) return -1;
        const c = buf.readUInt32LE(off); off += 4;
        for (let i = 0; i < c; i++) { off = skipStr(); if (off < 0) return -1; }
        return off;
      }
      case 6: case 8: {
        if (!need(4)) return -1;
        const c = buf.readUInt32LE(off); off += 4;
        return need(c * 8) ? off + c * 8 : -1;
      }
      case 9: {
        if (!need(4)) return -1;
        const c = buf.readUInt32LE(off); off += 4;
        for (let i = 0; i < c; i++) { off = skipVal(buf, off, 5); if (off < 0) return -1; }
        return off;
      }
      case 10: {
        if (!need(1)) return -1;
        const tag = buf[off++];
        return tag === 0 ? skipStr() : off;
      }
      case 11: {
        if (!need(1)) return -1;
        const tag = buf[off++];
        return tag === 0 ? (need(8) ? off + 8 : -1) : off;
      }
      case 12: case 13: case 14: case 15: case 16: case 17: {
        if (!need(1)) return -1;
        const tag = buf[off++];
        if (tag !== 0) return skipStr();
        const innerMap = { 12: 1, 13: 2, 14: 3, 15: 4, 16: 5, 17: 10 };
        return skipVal(buf, off, innerMap[kind]);
      }
      default: return -1;
    }
  }
  function responseLen(buf, retKind) {
    if (buf.length < 1) return -1;
    const status = buf[0];
    if (status !== 0) {
      if (buf.length < 5) return -1;
      const len = buf.readUInt32LE(1);
      return buf.length >= 5 + len ? 5 + len : -1;
    }
    return skipVal(buf, 1, retKind);
  }
  function tryRespond() {
    if (waitingKind < 0) return;
    const total = responseLen(pending, waitingKind);
    if (total < 0) return;
    const payload = pending.subarray(0, total);
    pending = pending.subarray(total);
    waitingKind = -1;
    data.set(payload, 0);
    Atomics.store(ctrl, 1, payload.length);
    Atomics.store(ctrl, 0, 2);
    Atomics.notify(ctrl, 0, 1);
  }
  child.stdout.on('data', (chunk) => {
    pending = Buffer.concat([pending, chunk]);
    tryRespond();
  });
  parentPort.on('message', (msg) => {
    if (msg === 'close') { child.stdin.end(); process.exit(0); }
    const reqLen = Atomics.load(ctrl, 1);
    const req = Buffer.from(data.subarray(0, reqLen));
    const modLen = req.readUInt32LE(0);
    const funcLen = req.readUInt32LE(4 + modLen);
    waitingKind = req[4 + modLen + 4 + funcLen];
    child.stdin.write(req);
    tryRespond();
  });
} else {
  const wasmBytes = fs.readFileSync(process.argv[2]);
  const clarityBin = process.argv[3];
  const sab = new SharedArrayBuffer(16 + 4 * 1024 * 1024);
  const ctrl = new Int32Array(sab, 0, 4);
  const data = new Uint8Array(sab, 16);
  const worker = new Worker(__filename, { workerData: { sab, clarityBin } });
  let instance;
  const imports = {
    env: {
      print_str(ptr, len) {
        process.stdout.write(Buffer.from(instance.exports.memory.buffer, ptr, len).toString('utf8') + '\n');
      }
    },
    clarity_host: {
      call(reqPtr, reqLen) {
        const mem = new Uint8Array(instance.exports.memory.buffer, reqPtr, reqLen);
        data.set(mem, 0);
        Atomics.store(ctrl, 1, reqLen);
        Atomics.store(ctrl, 0, 1);
        worker.postMessage('req');
        Atomics.wait(ctrl, 0, 1);
        const respLen = Atomics.load(ctrl, 1);
        const resp = Buffer.from(data.subarray(0, respLen));
        const ptr = instance.exports.clarity_alloc(resp.length);
        new Uint8Array(instance.exports.memory.buffer, ptr, resp.length).set(resp);
        return ptr;
      }
    }
  };
  WebAssembly.instantiate(wasmBytes, imports).then((res) => {
    instance = res.instance;
    if (typeof instance.exports._start === 'function') {
      instance.exports._start();
    } else if (typeof instance.exports.main === 'function') {
      instance.exports.main();
    }
    worker.postMessage('close');
    worker.terminate();
  }).catch((err) => {
    console.error(err);
    worker.terminate();
    process.exit(1);
  });
}
"#;
    let runner_path = wasm_path.with_extension("runner.cjs");
    fs::write(&runner_path, runner_js).expect("write node runner");
    let out = Command::new("node")
        .arg(&runner_path)
        .arg(wasm_path)
        .arg(clarity_bin())
        .output()
        .expect("invoke node");
    assert_ok_stdout(&out, "live Node.js Wasm TLS/X.509 execution")
}

#[test]
fn public_tls13_x509_aes_gcm_and_h2s_verified_across_interp_native_and_wasm() {
    let dir = temp_dir("e2e");
    let (chain_der, leaf_key, chain_pem, root_pem, wrong_root_pem) = build_p256_test_pki();

    // Start two real loopback TLS 1.3 servers with our P-256 3-cert chain + AES-128-GCM preferred:
    // 1) HTTPS/1.1 server (serves interp + native + wasm positive, connectVerified, and wrong-CA probes)
    // 2) HTTP/2 (`h2`) over TLS 1.3 server (serves interp + native + wasm)
    let r_https = http::router_new();
    http::router_add(
        r_https,
        "GET",
        "/verified",
        200,
        "text/plain",
        "tls13-aes128gcm-x509-ok",
    );
    let https_addr = https_server_start_with_chain(
        r_https,
        "127.0.0.1:0",
        24,
        chain_der.clone(),
        leaf_key.clone(),
        true,
    )
    .expect("start verified HTTPS server");
    let https_url = https_addr.trim_end_matches('/');
    let https_port: i64 = https_url
        .rsplit_once(':')
        .expect("host:port")
        .1
        .parse()
        .expect("port");

    let r_h2s = http::router_new();
    http::router_add(
        r_h2s,
        "GET",
        "/h2v",
        200,
        "text/plain",
        "h2s-aes128gcm-x509-ok",
    );
    let h2s_addr = h2s_server_start_with_chain(
        r_h2s,
        "127.0.0.1:0",
        12,
        chain_der,
        leaf_key,
        true,
    )
    .expect("start verified H2S server");

    let chain_esc = escape_clarity_str(&chain_pem);
    let root_esc = escape_clarity_str(&root_pem);
    let wrong_esc = escape_clarity_str(&wrong_root_pem);

    let main_clarity = format!(
        r#"
from "clarity:tls" use {{
    aes128GcmSeal, aes128GcmOpen, verifyCertChain, connectVerified, send, recv, close, httpsFetchVerified
}}
from "clarity:http" use {{ h2sRequestVerified }}
from "clarity:json" use {{ getText, getBool }}
from "clarity:regex" use {{ isMatch }}

function jText(raw: Text, key: Text) returns Text {{
    return match getText(raw, key) {{
        ok(v) => v
        error(e) => "jerr:" + e
    }}
}}

function jBoolText(raw: Text, key: Text) returns Text {{
    return match getBool(raw, key) {{
        ok(b) => to_text(b)
        error(e) => "jerr:" + e
    }}
}}

function checkConn(port: Integer, rootPem: Text) returns Text {{
    match connectVerified("127.0.0.1", port, "http/1.1", rootPem) {{
        ok(h) => {{
            let _ = send(h, "GET /verified HTTP/1.1\r\nHost: 127.0.0.1\r\nConnection: close\r\n\r\n")
            let resp = match recv(h) {{
                ok(s) => s
                error(e) => "recv-err:" + e
            }}
            let _ = close(h)
            let matched = match isMatch("tls13-aes128gcm-x509-ok", resp) {{
                ok(m) => m
                error(_) => false
            }}
            if matched {{
                return "conn-ok"
            }}
            return "conn-bad:" + resp
        }}
        error(e) => {{
            return "conn-err:" + e
        }}
    }}
}}

function main() returns Nothing {{
    let chainPem = "{chain_esc}"
    let rootPem = "{root_esc}"
    let wrongPem = "{wrong_esc}"

    let key = "000102030405060708090a0b0c0d0e0f"
    let nonce = "a0a1a2a3a4a5a6a7a8a9aaab"
    let ct = match aes128GcmSeal(key, nonce, "hdr", "hello-aes-gcm") {{
        ok(v) => v
        error(e) => "seal-err:" + e
    }}
    let pt = match aes128GcmOpen(key, nonce, "hdr", ct) {{
        ok(v) => v
        error(e) => "open-err:" + e
    }}
    let badOpen = match aes128GcmOpen(key, nonce, "tampered-aad", ct) {{
        ok(_) => "unexpected-ok"
        error(_) => "rejected"
    }}
    print("aes:" + pt + ":" + badOpen)

    let okWild = match verifyCertChain(chainPem, rootPem, "api.clarity.dev") {{
        ok(j) => jBoolText(j, "valid") + ":" + jText(j, "signatureAlgorithm")
        error(e) => "err:" + e
    }}
    let okIp = match verifyCertChain(chainPem, rootPem, "127.0.0.1") {{
        ok(j) => jBoolText(j, "valid")
        error(e) => "err:" + e
    }}
    let badHost = match verifyCertChain(chainPem, rootPem, "evil.example.com") {{
        ok(_) => "unexpected-ok"
        error(_) => "rejected"
    }}
    let badDeep = match verifyCertChain(chainPem, rootPem, "a.b.clarity.dev") {{
        ok(_) => "unexpected-ok"
        error(_) => "rejected"
    }}
    let badCa = match verifyCertChain(chainPem, wrongPem, "api.clarity.dev") {{
        ok(_) => "unexpected-ok"
        error(_) => "rejected"
    }}
    print("x509:" + okWild + ":" + okIp + ":" + badHost + ":" + badDeep + ":" + badCa)

    let connOk = checkConn({https_port}, rootPem)
    let h1 = match httpsFetchVerified("GET", "{https_url}/verified", "", "", rootPem) {{
        ok(j) => jText(j, "body")
        error(e) => "err:" + e
    }}
    let h1Bad = match httpsFetchVerified("GET", "{https_url}/verified", "", "", wrongPem) {{
        ok(_) => "unexpected-ok"
        error(_) => "rejected"
    }}
    print("https:" + connOk + ":" + h1 + ":" + h1Bad)

    let h2 = match h2sRequestVerified("{h2s_addr}", "GET", "/h2v", "", "", rootPem) {{
        ok(j) => jText(j, "body") + ":" + jText(j, "alpn")
        error(e) => "err:" + e
    }}
    let h2Bad = match h2sRequestVerified("{h2s_addr}", "GET", "/h2v", "", "", wrongPem) {{
        ok(_) => "unexpected-ok"
        error(_) => "rejected"
    }}
    print("h2s:" + h2 + ":" + h2Bad)
}}
"#
    );
    write_project(&dir, "tls_x509_e2e", &main_clarity);

    let expected = vec![
        "aes:hello-aes-gcm:rejected",
        "x509:true:ECDSA-SHA256:true:rejected:rejected:rejected",
        "https:conn-ok:tls13-aes128gcm-x509-ok:rejected",
        "h2s:h2s-aes128gcm-x509-ok:h2:rejected",
    ];

    // 1) Interpreter (`clarity run`)
    let run_out = Command::new(clarity_bin())
        .args(["run", "."])
        .current_dir(&dir)
        .output()
        .expect("run clarity run");
    let interp_stdout = assert_ok_stdout(&run_out, "clarity run TLS/X.509");
    let interp_lines: Vec<&str> = interp_stdout.lines().collect();
    assert_eq!(interp_lines, expected, "interpreter output:\n{interp_stdout}");

    // 2) Direct-native Linux x86_64 ELF64
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let bin_path = dir.join("tls_x509_bin");
        let comp = Command::new(clarity_bin())
            .args(["compile", ".", "-o"])
            .arg(&bin_path)
            .current_dir(&dir)
            .output()
            .expect("compile native ELF64");
        assert_ok_stdout(&comp, "compile native TLS/X.509");
        let clarity_dir = clarity_bin().parent().unwrap().to_path_buf();
        let old_path = std::env::var_os("PATH").unwrap_or_default();
        let mut paths = vec![clarity_dir];
        paths.extend(std::env::split_paths(&old_path));
        let joined_path = std::env::join_paths(paths).expect("join PATH");
        let exec = Command::new(&bin_path)
            .env("PATH", joined_path)
            .env("CLARITY_BIN", clarity_bin())
            .output()
            .expect("exec native binary");
        let native_stdout = assert_ok_stdout(&exec, "exec native TLS/X.509");
        let native_lines: Vec<&str> = native_stdout.lines().collect();
        assert_eq!(native_lines, expected, "native output:\n{native_stdout}");
    }

    // 3) Live Node.js WebAssembly (`--emit-wasm` + `clarity __native-rt`)
    let node_ok = Command::new("node")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    if node_ok {
        let wasm_path = dir.join("tls_x509.wasm");
        let comp = Command::new(clarity_bin())
            .args(["compile", ".", "--emit-wasm"])
            .arg(&wasm_path)
            .current_dir(&dir)
            .output()
            .expect("compile wasm");
        assert_ok_stdout(&comp, "compile wasm TLS/X.509");
        let wasm_stdout = run_wasm_live_with_native_rt(&wasm_path);
        let wasm_lines: Vec<&str> = wasm_stdout.lines().collect();
        assert_eq!(wasm_lines, expected, "wasm output:\n{wasm_stdout}");
    }
}

fn spawn_revocation_http_server(
    ocsp_good: Vec<u8>,
    ocsp_revoked: Vec<u8>,
    crl_der: Vec<u8>,
    max_requests: usize,
) -> String {
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind loopback OCSP/CRL server");
    let addr = listener.local_addr().expect("local addr");
    thread::spawn(move || {
        for _ in 0..max_requests {
            let Ok((mut stream, _)) = listener.accept() else {
                break;
            };
            let mut buf = [0u8; 4096];
            let n = stream.read(&mut buf).unwrap_or(0);
            if n == 0 {
                continue;
            }
            let head = String::from_utf8_lossy(&buf[..n]);
            let first_line = head.lines().next().unwrap_or("");
            let path = first_line.split_whitespace().nth(1).unwrap_or("/");
            let (content_type, body): (&str, &[u8]) = match path {
                "/ocsp/good" => ("application/ocsp-response", &ocsp_good),
                "/ocsp/revoked" => ("application/ocsp-response", &ocsp_revoked),
                "/rev.crl" => ("application/pkix-crl", &crl_der),
                _ => {
                    let _ = stream.write_all(b"HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\nConnection: close\r\n\r\n");
                    continue;
                }
            };
            let hdr = format!(
                "HTTP/1.1 200 OK\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                body.len()
            );
            let _ = stream.write_all(hdr.as_bytes());
            let _ = stream.write_all(body);
            let _ = stream.flush();
        }
    });
    format!("http://127.0.0.1:{}", addr.port())
}

#[test]
fn public_tls13_0x1302_mtls_dn_constraints_and_ocsp_crl_across_all_5_targets() {
    let dir = temp_dir("all5-0x1302-mtls-ocsp");
    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs() as i64;
    let not_before = now - 3600;
    let not_after = now + 86_400;

    // 1. Server PKI (P-256 Root -> Intermediate -> Leaf)
    let (server_chain_der, server_key, _, server_root_pem, wrong_root_pem) = build_p256_test_pki();

    // 2. Client mTLS PKI (separate Client Root CA -> Client Leaf with ClientAuth EKU, plus untrusted client)
    let client_ca_secret = [0x51u8; 32];
    let client_leaf_secret = [0x52u8; 32];
    let bad_client_ca_secret = [0x53u8; 32];
    let bad_client_leaf_secret = [0x54u8; 32];

    let client_ca_der = mint_x509_v3_p256(
        &CertSpec {
            subject_cn: "Clarity Client Root CA".into(),
            issuer_cn: "Clarity Client Root CA".into(),
            serial: 501,
            not_before_unix: not_before,
            not_after_unix: not_after,
            is_ca: true,
            path_len: Some(0),
            san_dns: vec![],
            san_ips: vec![],
        },
        &client_ca_secret,
        &client_ca_secret,
    )
    .expect("mint client CA");
    let client_leaf_der = mint_x509_v3_ext(
        &CertSpec {
            subject_cn: "service-client.clarity.dev".into(),
            issuer_cn: "Clarity Client Root CA".into(),
            serial: 502,
            not_before_unix: not_before,
            not_after_unix: not_after,
            is_ca: false,
            path_len: None,
            san_dns: vec!["service-client.clarity.dev".into()],
            san_ips: vec![],
        },
        &CertSpecExt {
            ext_key_usage: Some(ExtKeyUsage::ClientAuth),
            ..Default::default()
        },
        &CertKey::P256(client_leaf_secret),
        &CertKey::P256(client_ca_secret),
    )
    .expect("mint client leaf");

    let bad_client_ca_der = mint_x509_v3_p256(
        &CertSpec {
            subject_cn: "Rogue Client CA".into(),
            issuer_cn: "Rogue Client CA".into(),
            serial: 601,
            not_before_unix: not_before,
            not_after_unix: not_after,
            is_ca: true,
            path_len: Some(0),
            san_dns: vec![],
            san_ips: vec![],
        },
        &bad_client_ca_secret,
        &bad_client_ca_secret,
    )
    .expect("mint rogue client CA");
    let bad_client_leaf_der = mint_x509_v3_ext(
        &CertSpec {
            subject_cn: "rogue.example.com".into(),
            issuer_cn: "Rogue Client CA".into(),
            serial: 602,
            not_before_unix: not_before,
            not_after_unix: not_after,
            is_ca: false,
            path_len: None,
            san_dns: vec!["rogue.example.com".into()],
            san_ips: vec![],
        },
        &CertSpecExt {
            ext_key_usage: Some(ExtKeyUsage::ClientAuth),
            ..Default::default()
        },
        &CertKey::P256(bad_client_leaf_secret),
        &CertKey::P256(bad_client_ca_secret),
    )
    .expect("mint rogue client leaf");

    let client_cert_pem = pem_encode_cert(&client_leaf_der);
    let client_key_pem = pem_encode_pkcs8_p256(&client_leaf_secret);
    let bad_client_cert_pem = format!(
        "{}{}",
        pem_encode_cert(&bad_client_leaf_der),
        pem_encode_cert(&bad_client_ca_der)
    );
    let bad_client_key_pem = pem_encode_pkcs8_p256(&bad_client_leaf_secret);

    // 3. RFC 5280 DirectoryName Constraints PKI (Root -> DN-constrained Intermediate -> 3 leaves)
    let dn_root_secret = [0x61u8; 32];
    let dn_inter_secret = [0x62u8; 32];
    let dn_ok_secret = [0x63u8; 32];
    let dn_excl_secret = [0x64u8; 32];
    let dn_out_secret = [0x65u8; 32];

    let dn_root_dn = vec![
        (DnAttribute::Country, "NL".into()),
        (DnAttribute::Organization, "Clarity Org".into()),
        (DnAttribute::CommonName, "Clarity DN Root".into()),
    ];
    let dn_inter_dn = vec![
        (DnAttribute::Country, "NL".into()),
        (DnAttribute::Organization, "Clarity Org".into()),
        (DnAttribute::CommonName, "Clarity DN Intermediate".into()),
    ];
    let dn_root_der = mint_x509_v3_ext(
        &CertSpec {
            subject_cn: "Clarity DN Root".into(),
            issuer_cn: "Clarity DN Root".into(),
            serial: 701,
            not_before_unix: not_before,
            not_after_unix: not_after,
            is_ca: true,
            path_len: Some(1),
            san_dns: vec![],
            san_ips: vec![],
        },
        &CertSpecExt {
            subject_dn: Some(dn_root_dn.clone()),
            issuer_dn: Some(dn_root_dn.clone()),
            ..Default::default()
        },
        &CertKey::P256(dn_root_secret),
        &CertKey::P256(dn_root_secret),
    )
    .expect("mint dn root");

    let dn_inter_der = mint_x509_v3_ext(
        &CertSpec {
            subject_cn: "Clarity DN Intermediate".into(),
            issuer_cn: "Clarity DN Root".into(),
            serial: 702,
            not_before_unix: not_before,
            not_after_unix: not_after,
            is_ca: true,
            path_len: Some(0),
            san_dns: vec![],
            san_ips: vec![],
        },
        &CertSpecExt {
            subject_dn: Some(dn_inter_dn.clone()),
            issuer_dn: Some(dn_root_dn.clone()),
            permitted_directory_names: vec![vec![
                (DnAttribute::Country, "NL".into()),
                (DnAttribute::Organization, "Clarity Org".into()),
            ]],
            excluded_directory_names: vec![vec![
                (DnAttribute::Country, "NL".into()),
                (DnAttribute::Organization, "Clarity Org".into()),
                (DnAttribute::OrganizationalUnit, "Blocked".into()),
            ]],
            ..Default::default()
        },
        &CertKey::P256(dn_inter_secret),
        &CertKey::P256(dn_root_secret),
    )
    .expect("mint dn intermediate");

    let dn_ok_leaf = mint_x509_v3_ext(
        &CertSpec {
            subject_cn: "ok.clarity.dev".into(),
            issuer_cn: "Clarity DN Intermediate".into(),
            serial: 703,
            not_before_unix: not_before,
            not_after_unix: not_after,
            is_ca: false,
            path_len: None,
            san_dns: vec!["ok.clarity.dev".into()],
            san_ips: vec![],
        },
        &CertSpecExt {
            subject_dn: Some(vec![
                (DnAttribute::Country, "NL".into()),
                (DnAttribute::Organization, "Clarity Org".into()),
                (DnAttribute::OrganizationalUnit, "Platform".into()),
                (DnAttribute::CommonName, "ok.clarity.dev".into()),
            ]),
            issuer_dn: Some(dn_inter_dn.clone()),
            ..Default::default()
        },
        &CertKey::P256(dn_ok_secret),
        &CertKey::P256(dn_inter_secret),
    )
    .expect("mint dn ok leaf");

    let dn_excl_leaf = mint_x509_v3_ext(
        &CertSpec {
            subject_cn: "blocked.clarity.dev".into(),
            issuer_cn: "Clarity DN Intermediate".into(),
            serial: 704,
            not_before_unix: not_before,
            not_after_unix: not_after,
            is_ca: false,
            path_len: None,
            san_dns: vec!["blocked.clarity.dev".into()],
            san_ips: vec![],
        },
        &CertSpecExt {
            subject_dn: Some(vec![
                (DnAttribute::Country, "NL".into()),
                (DnAttribute::Organization, "Clarity Org".into()),
                (DnAttribute::OrganizationalUnit, "Blocked".into()),
                (DnAttribute::CommonName, "blocked.clarity.dev".into()),
            ]),
            issuer_dn: Some(dn_inter_dn.clone()),
            ..Default::default()
        },
        &CertKey::P256(dn_excl_secret),
        &CertKey::P256(dn_inter_secret),
    )
    .expect("mint dn excluded leaf");

    let dn_out_leaf = mint_x509_v3_ext(
        &CertSpec {
            subject_cn: "other.clarity.dev".into(),
            issuer_cn: "Clarity DN Intermediate".into(),
            serial: 705,
            not_before_unix: not_before,
            not_after_unix: not_after,
            is_ca: false,
            path_len: None,
            san_dns: vec!["other.clarity.dev".into()],
            san_ips: vec![],
        },
        &CertSpecExt {
            subject_dn: Some(vec![
                (DnAttribute::Country, "US".into()),
                (DnAttribute::Organization, "Other Corp".into()),
                (DnAttribute::CommonName, "other.clarity.dev".into()),
            ]),
            issuer_dn: Some(dn_inter_dn),
            ..Default::default()
        },
        &CertKey::P256(dn_out_secret),
        &CertKey::P256(dn_inter_secret),
    )
    .expect("mint dn outside leaf");

    let dn_root_pem = pem_encode_cert(&dn_root_der);
    let dn_inter_pem = pem_encode_cert(&dn_inter_der);
    let dn_ok_chain = format!("{}{}", pem_encode_cert(&dn_ok_leaf), dn_inter_pem);
    let dn_excl_chain = format!("{}{}", pem_encode_cert(&dn_excl_leaf), dn_inter_pem);
    let dn_out_chain = format!("{}{}", pem_encode_cert(&dn_out_leaf), dn_inter_pem);

    // 4. CRL + OCSP Revocation artifacts for dn_ok_leaf (serial 703 = good) & dn_excl_leaf (serial 704 = revoked)
    let crl_der = mint_x509_crl_p256(
        &dn_inter_der,
        &dn_inter_secret,
        &CrlSpec {
            this_update_unix: not_before,
            next_update_unix: Some(not_after),
            revoked: vec![(704, not_before + 60)],
        },
    )
    .expect("mint CRL");
    let crl_pem = pem_encode_crl(&crl_der);
    let ocsp_good_der = mint_ocsp_response_p256(
        &OcspResponseSpec {
            leaf_der: dn_ok_leaf.clone(),
            issuer_der: dn_inter_der.clone(),
            responder_der: None,
            status: OcspCertStatus::Good,
            this_update_unix: not_before,
            next_update_unix: Some(not_after),
            cert_id_hash: CertIdHash::Sha1,
        },
        &dn_inter_secret,
    )
    .expect("mint good OCSP");
    let ocsp_revoked_der = mint_ocsp_response_p256(
        &OcspResponseSpec {
            leaf_der: dn_excl_leaf.clone(),
            issuer_der: dn_inter_der.clone(),
            responder_der: None,
            status: OcspCertStatus::Revoked {
                at_unix: not_before + 60,
            },
            this_update_unix: not_before,
            next_update_unix: Some(not_after),
            cert_id_hash: CertIdHash::Sha1,
        },
        &dn_inter_secret,
    )
    .expect("mint revoked OCSP");
    let rev_base = spawn_revocation_http_server(ocsp_good_der, ocsp_revoked_der, crl_der, 64);

    // 5. Start 3 real TLS 1.3 `0x1302` (`TLS_AES_256_GCM_SHA384`) servers:
    //    - HTTPS/1.1 0x1302
    //    - HTTP/2 (`h2`) 0x1302
    //    - Mutual TLS 1.3 0x1302
    let r_h1 = http::router_new();
    http::router_add(r_h1, "GET", "/s384", 200, "text/plain", "tls13-0x1302-ok");
    let h1_addr = https_server_start_with_cipher(
        r_h1,
        "127.0.0.1:0",
        40,
        server_chain_der.clone(),
        server_key.clone(),
        0x1302,
    )
    .expect("start 0x1302 HTTPS server");
    let h1_url = h1_addr.trim_end_matches('/');

    let r_h2 = http::router_new();
    http::router_add(r_h2, "GET", "/h2-384", 200, "text/plain", "h2s-0x1302-ok");
    let h2_addr = h2s_server_start_with_cipher(
        r_h2,
        "127.0.0.1:0",
        40,
        server_chain_der.clone(),
        server_key.clone(),
        0x1302,
    )
    .expect("start 0x1302 H2S server");

    let r_mtls = http::router_new();
    http::router_add(r_mtls, "GET", "/mtls", 200, "text/plain", "mtls-0x1302-ok");
    let mtls_addr = https_server_start_mtls(
        r_mtls,
        "127.0.0.1:0",
        40,
        server_chain_der,
        server_key,
        vec![client_ca_der],
        0x1302,
    )
    .expect("start mTLS 0x1302 server");
    let mtls_url = mtls_addr.trim_end_matches('/');
    let mtls_port: i64 = mtls_url
        .rsplit_once(':')
        .expect("host:port")
        .1
        .parse()
        .expect("port");

    let main_clarity = format!(
        r#"
from "clarity:tls" use {{
    aes256GcmSeal, aes256GcmOpen, verifyCertChain, connectMtls, send, recv, close,
    httpsFetchVerified, httpsFetchMtls, checkRevocation
}}
from "clarity:http" use {{ h2sRequestVerified }}
from "clarity:json" use {{ getText, getBool }}
from "clarity:regex" use {{ isMatch }}

function jText(raw: Text, key: Text) returns Text {{
    return match getText(raw, key) {{
        ok(v) => v
        error(e) => "jerr:" + e
    }}
}}

function jBoolText(raw: Text, key: Text) returns Text {{
    return match getBool(raw, key) {{
        ok(b) => to_text(b)
        error(e) => "jerr:" + e
    }}
}}

function checkMtlsConn(port: Integer, rootPem: Text, certPem: Text, keyPem: Text) returns Text {{
    match connectMtls("127.0.0.1", port, "http/1.1", rootPem, certPem, keyPem) {{
        ok(h) => {{
            let _ = send(h, "GET /mtls HTTP/1.1\r\nHost: 127.0.0.1\r\nConnection: close\r\n\r\n")
            let resp = match recv(h) {{
                ok(s) => s
                error(e) => "recv-err:" + e
            }}
            let _ = close(h)
            let matched = match isMatch("mtls-0x1302-ok", resp) {{
                ok(m) => m
                error(_) => false
            }}
            if matched {{
                return "mtls-conn-ok"
            }}
            return "mtls-conn-bad:" + resp
        }}
        error(e) => {{
            return "mtls-conn-err:" + e
        }}
    }}
}}

function main() returns Nothing {{
    let serverRoot = "{server_root}"
    let wrongRoot = "{wrong_root}"
    let clientCert = "{client_cert}"
    let clientKey = "{client_key}"
    let badClientCert = "{bad_client_cert}"
    let badClientKey = "{bad_client_key}"
    let dnRoot = "{dn_root}"
    let dnInter = "{dn_inter}"
    let dnOkChain = "{dn_ok_chain}"
    let dnExclChain = "{dn_excl_chain}"
    let dnOutChain = "{dn_out_chain}"
    let goodLeaf = "{good_leaf}"
    let revokedLeaf = "{revoked_leaf}"
    let crlPem = "{crl_pem}"

    // 1. Constant-time AES-256-GCM
    let key32 = "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"
    let nonce12 = "a0a1a2a3a4a5a6a7a8a9aaab"
    let ct = match aes256GcmSeal(key32, nonce12, "aad-256", "hello-ct-aes256") {{
        ok(v) => v
        error(e) => "seal-err:" + e
    }}
    let pt = match aes256GcmOpen(key32, nonce12, "aad-256", ct) {{
        ok(v) => v
        error(e) => "open-err:" + e
    }}
    let badAad = match aes256GcmOpen(key32, nonce12, "wrong-aad", ct) {{
        ok(_) => "unexpected-ok"
        error(_) => "rejected"
    }}
    print("aes256:" + pt + ":" + badAad)

    // 2. TLS 1.3 0x1302 (TLS_AES_256_GCM_SHA384) over HTTPS/1.1 & HTTP/2
    let h1 = match httpsFetchVerified("GET", "{h1_url}/s384", "", "", serverRoot) {{
        ok(j) => jText(j, "body")
        error(e) => "err:" + e
    }}
    let h1Bad = match httpsFetchVerified("GET", "{h1_url}/s384", "", "", wrongRoot) {{
        ok(_) => "unexpected-ok"
        error(_) => "rejected"
    }}
    let h2 = match h2sRequestVerified("{h2_addr}", "GET", "/h2-384", "", "", serverRoot) {{
        ok(j) => jText(j, "body") + ":" + jText(j, "alpn")
        error(e) => "err:" + e
    }}
    let h2Bad = match h2sRequestVerified("{h2_addr}", "GET", "/h2-384", "", "", wrongRoot) {{
        ok(_) => "unexpected-ok"
        error(_) => "rejected"
    }}
    print("tls384:" + h1 + ":" + h1Bad + ":" + h2 + ":" + h2Bad)

    // 3. Mutual TLS 1.3 (0x1302 + client cert auth)
    let mConn = checkMtlsConn({mtls_port}, serverRoot, clientCert, clientKey)
    let mOk = match httpsFetchMtls("GET", "{mtls_url}/mtls", "", "", serverRoot, clientCert, clientKey) {{
        ok(j) => jText(j, "body")
        error(e) => "err:" + e
    }}
    let mBad = match httpsFetchMtls("GET", "{mtls_url}/mtls", "", "", serverRoot, badClientCert, badClientKey) {{
        ok(_) => "unexpected-ok"
        error(_) => "rejected"
    }}
    print("mtls:" + mConn + ":" + mOk + ":" + mBad)

    // 4. RFC 5280 DirectoryName Constraints
    let dnOk = match verifyCertChain(dnOkChain, dnRoot, "ok.clarity.dev") {{
        ok(j) => jBoolText(j, "valid")
        error(e) => "err:" + e
    }}
    let dnExcl = match verifyCertChain(dnExclChain, dnRoot, "blocked.clarity.dev") {{
        ok(_) => "unexpected-ok"
        error(_) => "rejected"
    }}
    let dnOut = match verifyCertChain(dnOutChain, dnRoot, "other.clarity.dev") {{
        ok(_) => "unexpected-ok"
        error(_) => "rejected"
    }}
    print("dn:" + dnOk + ":" + dnExcl + ":" + dnOut)

    // 5. RFC 5280 CRL (inline PEM + HTTP) & RFC 6960 OCSP (HTTP)
    let crlGood = match checkRevocation(goodLeaf, dnInter, crlPem) {{
        ok(j) => jText(j, "status") + ":" + jText(j, "method")
        error(e) => "err:" + e
    }}
    let crlRev = match checkRevocation(revokedLeaf, dnInter, crlPem) {{
        ok(_) => "unexpected-ok"
        error(_) => "rejected"
    }}
    let crlHttp = match checkRevocation(goodLeaf, dnInter, "{rev_base}/rev.crl") {{
        ok(j) => jText(j, "status") + ":" + jText(j, "method")
        error(e) => "err:" + e
    }}
    let ocspGood = match checkRevocation(goodLeaf, dnInter, "{rev_base}/ocsp/good") {{
        ok(j) => jText(j, "status") + ":" + jText(j, "method")
        error(e) => "err:" + e
    }}
    let ocspRev = match checkRevocation(revokedLeaf, dnInter, "{rev_base}/ocsp/revoked") {{
        ok(_) => "unexpected-ok"
        error(_) => "rejected"
    }}
    print("rev:" + crlGood + ":" + crlRev + ":" + crlHttp + ":" + ocspGood + ":" + ocspRev)
}}
"#,
        server_root = escape_clarity_str(&server_root_pem),
        wrong_root = escape_clarity_str(&wrong_root_pem),
        client_cert = escape_clarity_str(&client_cert_pem),
        client_key = escape_clarity_str(&client_key_pem),
        bad_client_cert = escape_clarity_str(&bad_client_cert_pem),
        bad_client_key = escape_clarity_str(&bad_client_key_pem),
        dn_root = escape_clarity_str(&dn_root_pem),
        dn_inter = escape_clarity_str(&dn_inter_pem),
        dn_ok_chain = escape_clarity_str(&dn_ok_chain),
        dn_excl_chain = escape_clarity_str(&dn_excl_chain),
        dn_out_chain = escape_clarity_str(&dn_out_chain),
        good_leaf = escape_clarity_str(&pem_encode_cert(&dn_ok_leaf)),
        revoked_leaf = escape_clarity_str(&pem_encode_cert(&dn_excl_leaf)),
        crl_pem = escape_clarity_str(&crl_pem),
    );
    write_project(&dir, "tls_all5_e2e", &main_clarity);

    let expected = vec![
        "aes256:hello-ct-aes256:rejected",
        "tls384:tls13-0x1302-ok:rejected:h2s-0x1302-ok:h2:rejected",
        "mtls:mtls-conn-ok:mtls-0x1302-ok:rejected",
        "dn:true:rejected:rejected",
        "rev:good:crl:rejected:good:crl:good:ocsp:rejected",
    ];

    // Target 1: Interpreter (`clarity run`)
    let run_out = Command::new(clarity_bin())
        .args(["run", "."])
        .current_dir(&dir)
        .output()
        .expect("run clarity run");
    let interp_stdout = assert_ok_stdout(&run_out, "Target 1: clarity run");
    assert_eq!(
        interp_stdout.lines().collect::<Vec<_>>(),
        expected,
        "interpreter output:\n{interp_stdout}"
    );

    // Target 2: Direct-native Linux x86_64 ELF64
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let bin_path = dir.join("tls_all5_bin");
        let comp = Command::new(clarity_bin())
            .args(["compile", ".", "-o"])
            .arg(&bin_path)
            .current_dir(&dir)
            .output()
            .expect("compile native ELF64");
        assert_ok_stdout(&comp, "compile native ELF64");
        let clarity_dir = clarity_bin().parent().unwrap().to_path_buf();
        let old_path = std::env::var_os("PATH").unwrap_or_default();
        let mut paths = vec![clarity_dir];
        paths.extend(std::env::split_paths(&old_path));
        let joined_path = std::env::join_paths(paths).expect("join PATH");
        let exec = Command::new(&bin_path)
            .env("PATH", joined_path)
            .env("CLARITY_BIN", clarity_bin())
            .output()
            .expect("exec native binary");
        let native_stdout = assert_ok_stdout(&exec, "Target 2: native ELF64");
        assert_eq!(
            native_stdout.lines().collect::<Vec<_>>(),
            expected,
            "native output:\n{native_stdout}"
        );
    }

    // Target 3: Live Node.js WebAssembly (`--emit-wasm` + `clarity __native-rt`)
    let node_ok = Command::new("node")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    if node_ok {
        let wasm_path = dir.join("tls_all5.wasm");
        let comp = Command::new(clarity_bin())
            .args(["compile", ".", "--emit-wasm"])
            .arg(&wasm_path)
            .current_dir(&dir)
            .output()
            .expect("compile wasm");
        assert_ok_stdout(&comp, "compile wasm");
        let wasm_stdout = run_wasm_live_with_native_rt(&wasm_path);
        assert_eq!(
            wasm_stdout.lines().collect::<Vec<_>>(),
            expected,
            "wasm output:\n{wasm_stdout}"
        );
    }

    let (_, checked) = compile_path(&dir, &[Target::TypeScript, Target::Go])
        .unwrap_or_else(|(sources, diags)| panic!("{}", render_diagnostics(&diags, &sources)));

    // Target 4: Live Compiled TypeScript (`pnpm install` + `tsc` + `node dist/main.js`)
    let pnpm_ok = Command::new("pnpm")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    if node_ok && pnpm_ok {
        let ts_dir = dir.join("target_ts");
        codegen::generate_for_target(&checked, Target::TypeScript)
            .write_to_dir(&ts_dir)
            .expect("write generated TypeScript");
        let inst = Command::new("pnpm")
            .args(["install", "--silent"])
            .current_dir(&ts_dir)
            .output()
            .expect("pnpm install");
        assert_ok_stdout(&inst, "Target 4: pnpm install");
        let tsc = Command::new("pnpm")
            .args(["exec", "tsc"])
            .current_dir(&ts_dir)
            .output()
            .expect("pnpm exec tsc");
        assert_ok_stdout(&tsc, "Target 4: tsc strict");
        let ts_run = Command::new("node")
            .args(["dist/main.js"])
            .current_dir(&ts_dir)
            .output()
            .expect("node dist/main.js");
        let ts_stdout = assert_ok_stdout(&ts_run, "Target 4: compiled TypeScript");
        assert_eq!(
            ts_stdout.lines().collect::<Vec<_>>(),
            expected,
            "TypeScript output:\n{ts_stdout}"
        );
    }

    // Target 5: Live Compiled Go (`go vet` + `go run .`)
    let go_ok = Command::new("go")
        .arg("version")
        .output()
        .is_ok_and(|o| o.status.success());
    if go_ok {
        let go_dir = dir.join("target_go");
        codegen::generate_for_target(&checked, Target::Go)
            .write_to_dir(&go_dir)
            .expect("write generated Go");
        let vet = Command::new("go")
            .args(["vet", "./..."])
            .current_dir(&go_dir)
            .output()
            .expect("go vet");
        assert_ok_stdout(&vet, "Target 5: go vet");
        let go_run = Command::new("go")
            .args(["run", "."])
            .current_dir(&go_dir)
            .output()
            .expect("go run .");
        let go_stdout = assert_ok_stdout(&go_run, "Target 5: compiled Go");
        assert_eq!(
            go_stdout.lines().collect::<Vec<_>>(),
            expected,
            "Go output:\n{go_stdout}"
        );
    }
}

#[test]
fn ts_and_go_real_tls_https_servers_and_go_ct_poly1305_e2e() {
    let dir = temp_dir("ts-go-servers-ct-poly1305");
    // Exercises:
    // 1. ChaCha20-Poly1305 (RFC 8439 §2.8.2 key/nonce/AAD/plaintext + tamper rejection)
    //    verifying Go uses zero math/big and constant-time 26-bit limb Poly1305
    // 2. Live clarity:tls.mockServerStart + connect/send/recv/close
    // 3. Live clarity:tls.httpsServerStart + clarity:http.httpsServerStart + httpsFetch
    //    including route params, post-start route addition, and 404 handling
    let main_clarity = r#"
from "clarity:tls" use {
    chacha20Seal, chacha20Open, mockServerStart, httpsServerStart, connect, send, recv, close, httpsFetch
}
from "clarity:http" use {
    routerNew, routerAdd, httpsServerStart as httpHttpsServerStart
}
from "clarity:json" use { getText, getInt }
from "clarity:regex" use { replaceAll }

function jText(raw: Text, key: Text) returns Text {
    return match getText(raw, key) {
        ok(v) => v
        error(e) => "jerr:" + e
    }
}

function jIntText(raw: Text, key: Text) returns Text {
    return match getInt(raw, key) {
        ok(v) => toText(v)
        error(e) => "jerr:" + e
    }
}

function parsePort(addr: Text) returns Int {
    let portStr = match replaceAll("^.*:", addr, "") {
        ok(s) => s
        error(_) => "0"
    }
    return match parseInt(portStr) {
        ok(p) => p
        error(_) => 0
    }
}

function main() {
    // 1. RFC 8439 ChaCha20-Poly1305 round-trip + tampered ciphertext rejection
    let key = "808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f"
    let nonce = "070000004041424344454647"
    let aad = "clarity-ct-poly1305-aad"
    let pt = "Ladies and Gentlemen of the class of '99: constant-time Poly1305!"
    let sealed = match chacha20Seal(key, nonce, aad, pt) {
        ok(ct) => ct
        error(e) => "seal-err:" + e
    }
    let opened = match chacha20Open(key, nonce, aad, sealed) {
        ok(p) => p
        error(e) => "open-err:" + e
    }
    let tampered = match chacha20Open(key, nonce, "wrong-aad", sealed) {
        ok(_) => "unexpected-ok"
        error(_) => "rejected"
    }
    print("chacha:" + opened + ":" + tampered)

    // 2. Live clarity:tls.mockServerStart + connect/send/recv/close
    let mockAddr = match mockServerStart("127.0.0.1:0", "ECHO:", 2) {
        ok(a) => a
        error(e) => "mock-err:" + e
    }
    let mockPort = parsePort(mockAddr)
    let mockResp = match connect("127.0.0.1", mockPort, "") {
        ok(h) => {
            let _ = send(h, "ping-tls")
            let r = match recv(h) {
                ok(s) => s
                error(e) => "recv-err:" + e
            }
            let _ = close(h)
            r
        }
        error(e) => "conn-err:" + e
    }
    print("mock:" + mockResp)

    // 3. Live clarity:tls.httpsServerStart (shared router with clarity:http, plus late route + 404)
    let r1 = routerNew()
    let _ = routerAdd(r1, "GET", "/hello/:name", 200, "text/plain", "hi-{{name}}")
    let url1 = match httpsServerStart(r1, "127.0.0.1:0", 4) {
        ok(u) => u
        error(e) => "srv1-err:" + e
    }
    let _ = routerAdd(r1, "GET", "/late", 200, "text/plain", "late-route-ok")
    let f1 = match httpsFetch("GET", url1 + "/hello/clarity", "", "") {
        ok(j) => jIntText(j, "status") + ":" + jText(j, "body")
        error(e) => "f1-err:" + e
    }
    let fLate = match httpsFetch("GET", url1 + "/late", "", "") {
        ok(j) => jIntText(j, "status") + ":" + jText(j, "body")
        error(e) => "flate-err:" + e
    }
    let f404 = match httpsFetch("GET", url1 + "/missing", "", "") {
        ok(j) => jIntText(j, "status")
        error(e) => "f404-err:" + e
    }
    print("tls_https:" + f1 + ":" + fLate + ":" + f404)

    // 4. Live clarity:http.httpsServerStart
    let r2 = routerNew()
    let _ = routerAdd(r2, "POST", "/echo", 201, "text/plain", "got:{{body}}")
    let url2 = match httpHttpsServerStart(r2, "127.0.0.1:0", 2) {
        ok(u) => u
        error(e) => "srv2-err:" + e
    }
    let f2 = match httpsFetch("POST", url2 + "/echo", "payload-42", "") {
        ok(j) => jIntText(j, "status") + ":" + jText(j, "body")
        error(e) => "f2-err:" + e
    }
    print("http_https:" + f2)
}
"#;
    write_project(&dir, "ts_go_tls_servers", main_clarity);

    let expected = vec![
        "chacha:Ladies and Gentlemen of the class of '99: constant-time Poly1305!:rejected",
        "mock:ECHO:ping-tls",
        "tls_https:200:hi-clarity:200:late-route-ok:404",
        "http_https:201:got:payload-42",
    ];

    // Interpreter baseline
    let run_out = Command::new(clarity_bin())
        .args(["run", "."])
        .current_dir(&dir)
        .output()
        .expect("run clarity run");
    let interp_stdout = assert_ok_stdout(&run_out, "interpreter TLS/HTTPS servers");
    assert_eq!(
        interp_stdout.lines().collect::<Vec<_>>(),
        expected,
        "interpreter output:\n{interp_stdout}"
    );

    let (_, checked) = compile_path(&dir, &[Target::TypeScript, Target::Go])
        .unwrap_or_else(|(sources, diags)| panic!("{}", render_diagnostics(&diags, &sources)));

    // TypeScript target: pnpm install + tsc --strict + live node execution
    let node_ok = Command::new("node")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    let pnpm_ok = Command::new("pnpm")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    if node_ok && pnpm_ok {
        let ts_dir = dir.join("target_ts");
        codegen::generate_for_target(&checked, Target::TypeScript)
            .write_to_dir(&ts_dir)
            .expect("write generated TypeScript");
        let inst = Command::new("pnpm")
            .args(["install", "--silent"])
            .current_dir(&ts_dir)
            .output()
            .expect("pnpm install");
        assert_ok_stdout(&inst, "TS servers: pnpm install");
        let tsc = Command::new("pnpm")
            .args(["exec", "tsc"])
            .current_dir(&ts_dir)
            .output()
            .expect("pnpm exec tsc");
        assert_ok_stdout(&tsc, "TS servers: tsc --strict");
        let ts_run = Command::new("node")
            .args(["dist/main.js"])
            .current_dir(&ts_dir)
            .output()
            .expect("node dist/main.js");
        let ts_stdout = assert_ok_stdout(&ts_run, "TS servers: live Node.js");
        assert_eq!(
            ts_stdout.lines().collect::<Vec<_>>(),
            expected,
            "TypeScript output:\n{ts_stdout}"
        );
    }

    // Go target: verify ZERO math/big in emitted clarity_std_tls + go vet + live go run
    let go_ok = Command::new("go")
        .arg("version")
        .output()
        .is_ok_and(|o| o.status.success());
    if go_ok {
        let go_dir = dir.join("target_go");
        codegen::generate_for_target(&checked, Target::Go)
            .write_to_dir(&go_dir)
            .expect("write generated Go");
        let go_tls_src = fs::read_to_string(go_dir.join("clarity_std_tls/clarity_std_tls.go"))
            .expect("read generated Go clarity_std_tls.go");
        assert!(
            !go_tls_src.contains("\"math/big\""),
            "generated Go clarity_std_tls must not import math/big"
        );
        assert!(
            !go_tls_src.contains("DefaultServeMux"),
            "generated Go clarity_std_tls must bridge routers via clarityrt, not DefaultServeMux"
        );
        let vet = Command::new("go")
            .args(["vet", "./..."])
            .current_dir(&go_dir)
            .output()
            .expect("go vet");
        assert_ok_stdout(&vet, "Go servers: go vet");
        let go_run = Command::new("go")
            .args(["run", "."])
            .current_dir(&go_dir)
            .output()
            .expect("go run .");
        let go_stdout = assert_ok_stdout(&go_run, "Go servers: live go run");
        assert_eq!(
            go_stdout.lines().collect::<Vec<_>>(),
            expected,
            "Go output:\n{go_stdout}"
        );
    }
}
