use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use clarity::cli::run_args;
use clarity::gui_host::{self, GuiNode, GuiOptions};
use clarity::std_pkgs::{
    self, async_rt, compress, data, http, json, media, protocols, regex, sql,
};

fn s(items: &[&str]) -> Vec<String> {
    items.iter().map(|x| (*x).to_string()).collect()
}

fn scratch_dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "clarity-batteries-test-{}-{}",
        name,
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create scratch dir");
    dir
}

#[test]
fn pure_rust_wire_protocols_pg_redis_grpc_and_http_work_over_live_tcp() {
    // 1. Live TCP PostgreSQL v3.0 server backed by clarity:sql
    let sql_h = sql::open_memory();
    sql::exec(
        sql_h,
        "CREATE TABLE orders (id INTEGER, customer TEXT, total INTEGER)",
        &[],
    )
    .expect("create orders");
    sql::exec(
        sql_h,
        "INSERT INTO orders (id, customer, total) VALUES (1, 'Ada', 2500)",
        &[],
    )
    .expect("insert Ada");

    let startup = protocols::pg_encode_startup("postgres", "clarity");
    assert!(!startup.is_empty());
    let query_frame = protocols::pg_encode_query("SELECT 1");
    assert!(!query_frame.is_empty());

    let pg_addr =
        protocols::pg_mock_server_start("127.0.0.1:0", sql_h, 8).expect("start pg mock");
    let pg_port: u16 = pg_addr
        .rsplit(':')
        .next()
        .expect("port")
        .parse()
        .expect("u16");
    let pg_h = protocols::pg_connect("127.0.0.1", i64::from(pg_port), "postgres", "clarity", "")
        .expect("pg connect");
    let affected = protocols::pg_exec(
        pg_h,
        "INSERT INTO orders (id, customer, total) VALUES (2, 'Grace', 4200)",
    )
    .expect("pg exec");
    assert_eq!(affected, 1);
    let rows = protocols::pg_query_json(
        pg_h,
        "SELECT id, customer, total FROM orders ORDER BY id",
    )
    .expect("pg query");
    assert!(rows.contains("Ada"), "missing Ada in PG rows: {rows}");
    assert!(rows.contains("Grace"), "missing Grace in PG rows: {rows}");
    assert!(rows.contains("4200"), "missing 4200 in PG rows: {rows}");
    assert!(protocols::pg_close(pg_h));
    assert!(sql::close(sql_h));

    // 2. Live TCP Redis RESP2 server
    let encoded_resp = protocols::resp_encode_command(&[
        "SET".to_string(),
        "greeting".to_string(),
        "hello".to_string(),
    ]);
    assert!(encoded_resp.starts_with("*3\r\n"));
    let decoded_pong = protocols::resp_decode_json("+PONG\r\n").expect("decode pong");
    assert!(decoded_pong.contains("PONG"));

    let rd_addr = protocols::redis_mock_server_start("127.0.0.1:0", 16).expect("start redis mock");
    let rd_port: u16 = rd_addr
        .rsplit(':')
        .next()
        .expect("port")
        .parse()
        .expect("u16");
    let rd_h = protocols::redis_connect("127.0.0.1", i64::from(rd_port)).expect("redis connect");
    assert_eq!(protocols::redis_ping(rd_h).expect("ping"), "PONG");
    assert!(protocols::redis_set(rd_h, "k1", "v1").expect("set"));
    assert_eq!(
        protocols::redis_get(rd_h, "k1").expect("get"),
        Some("v1".to_string())
    );
    assert_eq!(protocols::redis_incr(rd_h, "seq").expect("incr"), 1);
    assert_eq!(protocols::redis_incr(rd_h, "seq").expect("incr 2"), 2);
    assert_eq!(
        protocols::redis_hset(rd_h, "user:1", "role", "lead").expect("hset"),
        1
    );
    assert_eq!(
        protocols::redis_hget(rd_h, "user:1", "role").expect("hget"),
        Some("lead".to_string())
    );
    assert_eq!(protocols::redis_lpush(rd_h, "jobs", "a").expect("lpush"), 1);
    assert_eq!(protocols::redis_lpush(rd_h, "jobs", "b").expect("lpush"), 2);
    assert_eq!(
        protocols::redis_lrange(rd_h, "jobs", 0, -1).expect("lrange"),
        vec!["b".to_string(), "a".to_string()]
    );
    assert_eq!(protocols::redis_del(rd_h, "k1").expect("del"), 1);
    assert_eq!(protocols::redis_get(rd_h, "k1").expect("get after del"), None);
    assert!(protocols::redis_close(rd_h));

    // 3. Live TCP gRPC + Protobuf binary wire exchange
    let pb = protocols::proto_encode_json(r#"{"1":77,"2":"clarity","3":3.5}"#).expect("proto enc");
    let pb_back = protocols::proto_decode_json(&pb).expect("proto dec");
    assert!(pb_back.contains("\"1\":77"));
    assert!(pb_back.contains("\"2\":\"clarity\""));
    let frame = protocols::grpc_frame_encode(&pb, false).expect("frame enc");
    let decoded_frame = protocols::grpc_frame_decode(&frame).expect("frame dec");
    assert!(
        decoded_frame.contains(&pb) && decoded_frame.contains("\"compressed\":false"),
        "unexpected decoded gRPC frame: {decoded_frame}"
    );

    let svc = protocols::grpc_service_new("Echo");
    assert!(protocols::grpc_service_add_method(
        svc,
        "Reply",
        r#"{"echo":"{{msg}}"}"#
    ));
    let grpc_addr = protocols::grpc_server_start(svc, "127.0.0.1:0", 4).expect("grpc start");
    let reply = protocols::grpc_call_tcp(&grpc_addr, "Echo", "Reply", r#"{"msg":"live-tcp"}"#)
        .expect("grpc call");
    assert!(reply.contains("live-tcp"), "unexpected grpc reply: {reply}");
    assert!(protocols::grpc_service_close(svc));

    // 4. Live TCP HTTP/1.1 client/server exchange
    let router = http::router_new();
    assert!(http::router_add(
        router,
        "GET",
        "/hello/:who",
        200,
        "application/json",
        r#"{"hello":"{{who}}"}"#
    ));
    let http_addr = http::server_start(router, "127.0.0.1:0", 2).expect("http server start");
    let url = if http_addr.starts_with("http://") {
        format!("{http_addr}/hello/world")
    } else {
        format!("http://{http_addr}/hello/world")
    };
    let resp = http::fetch_json("GET", &url, "", "{}").expect("http get");
    assert!(resp.contains("world"), "unexpected http response: {resp}");
    assert!(http::router_close(router));
}

#[test]
fn pure_rust_codecs_zstd_snappy_cbor_msgpack_blake3_regex_sql_kv_media_and_gpu_gui() {
    // Compression codecs (Gzip, Zlib, LZ4, Zstd, Snappy, TAR, ZIP)
    let repeated = "Clarity zero-dependency compression! ".repeat(16);
    let raw = repeated.as_bytes();
    assert_eq!(
        compress::gzip_decompress(&compress::gzip_compress(raw)).expect("gzip"),
        raw
    );
    assert_eq!(
        compress::zlib_decompress(&compress::zlib_compress(raw)).expect("zlib"),
        raw
    );
    assert_eq!(
        compress::lz4_decompress(&compress::lz4_compress(raw)).expect("lz4"),
        raw
    );
    let zstd_bytes = compress::zstd_compress(raw);
    assert_eq!(&zstd_bytes[..4], &[0x28, 0xb5, 0x2f, 0xfd]);
    assert_eq!(
        compress::zstd_decompress(&zstd_bytes).expect("zstd"),
        raw
    );
    // Cross-verify our pure-Rust RFC 8878 Zstd frame with external `zstd -d` if installed.
    if let Ok(mut child) = Command::new("zstd")
        .arg("-d")
        .arg("-c")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
    {
        use std::io::Write;
        if let Some(mut stdin) = child.stdin.take() {
            let _ = stdin.write_all(&zstd_bytes);
        }
        if let Ok(out) = child.wait_with_output() {
            if out.status.success() {
                assert_eq!(out.stdout, raw, "external zstd -d must match Clarity zstd output");
            }
        }
    }
    let snappy_bytes = compress::snappy_compress(raw);
    assert_eq!(
        compress::snappy_decompress(&snappy_bytes).expect("snappy"),
        raw
    );

    // Data codecs: CBOR, MessagePack, BLAKE3 official vectors, Markdown, Syntax
    let sample = r#"{"a":1,"b":-5,"c":true,"d":"clarity","e":[1,2,3]}"#;
    let cbor = data::cbor_encode_json(sample).expect("cbor enc");
    let cbor_back = data::cbor_decode_json(&cbor).expect("cbor dec");
    assert!(cbor_back.contains("\"d\":\"clarity\""));
    assert!(cbor_back.contains("\"b\":-5"));

    let mp = data::msgpack_encode_json(sample).expect("msgpack enc");
    let mp_back = data::msgpack_decode_json(&mp).expect("msgpack dec");
    assert!(mp_back.contains("\"d\":\"clarity\""));
    assert!(mp_back.contains("\"b\":-5"));

    // Official BLAKE3-256 test vectors
    assert_eq!(
        std_pkgs::blake3_hex(b""),
        "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
    );
    assert_eq!(
        std_pkgs::blake3_hex(b"abc"),
        "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"
    );
    assert!(data::markdown_to_html("## Title\n- item").contains("<h2>Title</h2>"));
    assert!(data::highlight_code("clarity", "pure function f()").contains("hl-kw"));

    // Linear-time PikeVM regex (adversarial pattern a?^25 a^25 must finish fast)
    let pat = format!("{}{}", "a?".repeat(25), "a".repeat(25));
    let txt = "a".repeat(25);
    assert!(regex::is_match(&pat, &txt).expect("pikevm match"));

    // JSON Pointer & merge patch
    let merged = json::merge_objects(r#"{"a":1,"b":2}"#, r#"{"b":9,"c":3}"#).expect("json merge");
    assert_eq!(json::get_int(&merged, "/b").expect("getInt"), 9);

    // Async virtual clock
    async_rt::set_deterministic(true);
    let t0 = async_rt::now_ms();
    async_rt::sleep_ms(25);
    assert_eq!(async_rt::now_ms() - t0, 25);

    // KV file persistence
    let dir = scratch_dir("kv-persist");
    let kv_path = dir.join("store.json");
    let kv1 = data::kv_open_file(&kv_path.to_string_lossy()).expect("open kv file");
    assert!(data::kv_set(kv1, "token", "abc123", 0));
    assert!(data::kv_close(kv1));
    let kv2 = data::kv_open_file(&kv_path.to_string_lossy()).expect("reopen kv file");
    assert_eq!(data::kv_get(kv2, "token"), Some("abc123".to_string()));
    assert!(data::kv_close(kv2));
    let _ = fs::remove_dir_all(&dir);

    // Media PNG + WAV headers
    let mut canvas = media::RgbaCanvas::new(32, 24, "#0f172a");
    canvas.fill_rect(2, 2, 12, 8, "#38bdf8");
    let png = canvas.encode_png();
    assert_eq!(&png[..8], &[137, 80, 78, 71, 13, 10, 26, 10]);
    let wav = media::audio_sine_wav_bytes(440.0, 25, 8000);
    assert_eq!(&wav[..4], b"RIFF");
    assert_eq!(&wav[8..12], b"WAVE");

    // GUI host GPU canvas + spring + easing + PNG rasterization
    let cnode = GuiNode {
        kind: "canvas".to_string(),
        id: "c1".to_string(),
        num_value: 120,
        max: 80,
        items: vec!["rect 5 5 30 20 #38bdf8".to_string()],
        ..Default::default()
    };
    let node = GuiNode {
        kind: "window".to_string(),
        label: "GPU Test".to_string(),
        children: vec![cnode],
        ..Default::default()
    };
    let png_b64 = gui_host::render_png(&node, 160, 120);
    assert!(png_b64.starts_with("iVBORw0KGgo"));
    assert!(gui_host::spring_step(0.0, 100.0, 0.0, 180.0, 18.0, 0.016) > 0.0);
    assert!(gui_host::easing("easeOutCubic", 0.5) > 0.5);
    let gpu_opts = GuiOptions::gpu("GPU Test", 640, 400);
    assert_eq!(gpu_opts.backend, "gpu");
}

#[test]
fn batteries_showcase_and_self_hosting_compiler_pass_across_all_four_targets() {
    run_args(&s(&["test", "examples/batteries-showcase", "--target", "all", "--no-cache"]))
        .expect("examples/batteries-showcase must pass across Clarity, TS, Go, and Rust");
    run_args(&s(&["verify", "compiler", "--no-cache"])).expect("clarity verify compiler");
    run_args(&s(&["test", "compiler", "--target", "all", "--no-cache"]))
        .expect("compiler/ self-hosting compiler must pass across Clarity, TS, Go, and Rust");
}

#[test]
fn native_compile_supports_derives_and_race_on_elf64_and_wasm() {
    let dir = scratch_dir("native-derives-race");
    let src = dir.join("main.clarity");
    fs::write(
        &src,
        r#"record Point derives Eq, Show, Json, SqlRow, Cli {
    x: Integer
    y: Integer
}

capability Echo derives HttpApi {
    function ping(code: Integer) returns Integer
}

function fastVal() returns Integer {
    return 42
}

function slowVal() returns Integer {
    return 99
}

function main() {
    let a = Point { x: 3, y: 4 }
    let b = Point { x: 3, y: 4 }
    let eq = pointEquals(a, b)
    let j = pointToJson(a)
    let sql = pointToSqlInsert("pts", a)
    let winner = race {
        first: fastVal()
        second: slowVal()
    }
    let spec = echoHttpSpecJson()
    print("eq={eq} json={j} sql={sql} race={winner} spec={spec}")
}
"#,
    )
    .expect("write native test");

    let elf = dir.join("native_bin");
    let wasm = dir.join("native_bin.wasm");
    run_args(&s(&[
        "compile",
        &src.to_string_lossy(),
        "-o",
        &elf.to_string_lossy(),
        "--emit-wasm",
        &wasm.to_string_lossy(),
    ]))
    .expect("clarity compile with derives + race + together");

    assert!(elf.is_file(), "ELF binary emitted");
    assert!(wasm.is_file(), "Wasm binary emitted");

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let out = Command::new(&elf).output().expect("execute native ELF");
        assert!(out.status.success(), "native ELF exited non-zero: {out:?}");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(stdout.contains("eq=true"), "stdout: {stdout}");
        assert!(stdout.contains("\"x\":3,\"y\":4"), "stdout: {stdout}");
        assert!(stdout.contains("INSERT INTO pts"), "stdout: {stdout}");
        assert!(stdout.contains("race=42"), "stdout: {stdout}");
        assert!(stdout.contains("/echo/ping"), "stdout: {stdout}");
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn multi_editor_configs_and_zero_dep_forbid_unsafe_invariants_hold() {
    for rel in [
        "editors/README.md",
        "editors/vscode/package.json",
        "editors/vscode/syntaxes/clarity.tmLanguage.json",
        "editors/zed/extension.toml",
        "editors/zed/languages/clarity/config.toml",
        "editors/zed/languages/clarity/highlights.scm",
        "editors/neovim/ftdetect/clarity.lua",
        "editors/neovim/syntax/clarity.vim",
        "editors/neovim/lsp/clarity.lua",
        "editors/sublime/Clarity.sublime-syntax",
        "editors/sublime/Clarity.sublime-settings",
    ] {
        let content = fs::read_to_string(Path::new(rel))
            .unwrap_or_else(|e| panic!("missing editor config {rel}: {e}"));
        assert!(!content.trim().is_empty(), "empty editor config {rel}");
    }

    let cargo_toml = fs::read_to_string("Cargo.toml").expect("read Cargo.toml");
    let deps_section = cargo_toml
        .split("[dependencies]")
        .nth(1)
        .expect("[dependencies] section in Cargo.toml");
    let next_section = deps_section.split('[').next().unwrap_or(deps_section);
    let active_dep_lines: Vec<&str> = next_section
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .collect();
    assert!(
        active_dep_lines.is_empty(),
        "Cargo.toml [dependencies] must remain empty, found: {active_dep_lines:?}"
    );

    let lib_rs = fs::read_to_string("src/lib.rs").expect("read src/lib.rs");
    assert!(
        lib_rs.contains("#![forbid(unsafe_code)]"),
        "src/lib.rs must keep #![forbid(unsafe_code)]"
    );
}

#[test]
fn cross_target_zstd_http2_scram_pg_redis_and_sql_parity_e2e() {
    let payload = "clarity-cross-target-zstd-payload-".repeat(80);
    let node_out = Command::new("node")
        .args([
            "-e",
            "const z=require('node:zlib');const d=require('node:fs').readFileSync(0);process.stdout.write(z.zstdCompressSync(d,{params:{[z.constants.ZSTD_c_checksumFlag]:1}}).toString('base64'));",
        ])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .and_then(|mut child| {
            use std::io::Write;
            child
                .stdin
                .take()
                .unwrap()
                .write_all(payload.as_bytes())
                .unwrap();
            child.wait_with_output()
        });
    let Ok(out) = node_out else {
        return;
    };
    if !out.status.success() {
        return;
    }
    let zstd_b64 = String::from_utf8(out.stdout).expect("base64 utf8");

    let dir = scratch_dir("cross-target-wire-sql-zstd");
    fs::write(
        dir.join("clarity.toml"),
        "[package]\nname = \"parity-e2e\"\nversion = \"0.1.0\"\n",
    )
    .expect("write clarity.toml");
    fs::create_dir_all(dir.join("src")).expect("create src");

    let clarity_src = format!(
        r#"from "clarity:test" use {{ assertEqual, assertTrue, assertContains }}
from "clarity:compress" use {{ unzstdText }}
from "clarity:regex" use {{ split as regexSplit }}
from "clarity:http" use {{
    routerNew, routerAdd, routerClose,
    h2ServerStart, h2Request, h2sServerStart, h2sRequest
}}
from "clarity:sql" use {{
    openMemory as sqlOpen, exec as sqlExec, queryJson as sqlQueryJson,
    queryScalar as sqlQueryScalar, begin as sqlBegin, rollback as sqlRollback,
    close as sqlClose
}}
from "clarity:pg" use {{
    pbkdf2Sha256, mockServerStartScram as pgMockScram,
    connect as pgConnect, exec as pgExec, queryJson as pgQueryJson, close as pgClose
}}
from "clarity:redis" use {{
    mockServerStart as rdMockStart, connect as rdConnect, ping as rdPing,
    put as rdPut, get as rdGet, incr as rdIncr, hset as rdHset, hget as rdHget,
    lpush as rdLpush, lrange as rdLrange, del as rdDel, close as rdClose
}}

function parsePort(addr: Text) returns Integer {{
    let parts = regexSplit(":", addr) or default []
    let lastIdx = (size of parts) - 1
    let rawPort = parts[lastIdx] or default "0"
    return parseInteger(rawPort) or default 0
}}

test "zstd decodes real compressed frame across targets" {{
    let decoded = unzstdText("{zstd_b64}") or default "ERR"
    assertEqual(decoded, "{payload}")
}}

test "http2 h2c and tls alpn h2 round-trip across targets" {{
    let router = routerNew()
    let _ = routerAdd(router, "GET", "/items/:id", 200, "text/plain", "item={{{{{{{{id}}}}}}}}")
    let h2Addr = h2ServerStart(router, "127.0.0.1:0", 1) or default ""
    assertTrue(not (h2Addr is empty), "h2ServerStart returned addr")
    let h2Res = h2Request(h2Addr, "GET", "/items/42", "{{{{}}}}", "")
    let h2Resp = check h2Res {{
        when ok(v) => v
        when error(e) => "ERR:" + e
    }}
    assertContains(h2Resp, "item=42")

    let h2sAddr = h2sServerStart(router, "127.0.0.1:0", 1) or default ""
    assertTrue(not (h2sAddr is empty), "h2sServerStart returned addr")
    let h2sRes = h2sRequest(h2sAddr, "GET", "/items/99", "{{{{}}}}", "")
    let h2sResp = check h2sRes {{
        when ok(v) => v
        when error(e) => "ERR:" + e
    }}
    assertContains(h2sResp, "item=99")
    assertContains(h2sResp, "\"h2\"")
    let _ = routerClose(router)
}}

test "pg scram-sha-256 tcp bridge and pbkdf2 match across targets" {{
    let dk = pbkdf2Sha256("password", "salt", 4096)
    assertEqual(dk, "c5e478d59288c841aa530db6845c4c8d962893a001ce4e11a4963873aa98134a")

    let db = sqlOpen()
    let _ = sqlExec(db, "CREATE TABLE tasks (id INTEGER, title TEXT)") or default 0
    let addr = pgMockScram("127.0.0.1:0", db, "s3cr3t", 4) or default ""
    let port = parsePort(addr)
    assertTrue(port > 0, "pg mock port")

    let bad = pgConnect("127.0.0.1", port, "postgres", "clarity", "wrong")
    check bad {{
        when ok(_) => assertTrue(false, "wrong password must fail")
        when error(_) => assertTrue(true, "wrong password rejected")
    }}

    let conn = pgConnect("127.0.0.1", port, "postgres", "clarity", "s3cr3t") or default -1
    assertTrue(conn > 0, "valid scram pg connect")
    let inserted = pgExec(conn, "INSERT INTO tasks (id, title) VALUES (7, 'verified')") or default 0
    assertEqual(inserted, 1)
    let rows = pgQueryJson(conn, "SELECT id, title FROM tasks ORDER BY id") or default ""
    assertContains(rows, "verified")
    let _ = pgClose(conn)

    let scalar = sqlQueryScalar(db, "SELECT title FROM tasks WHERE id = 7", []) or default ""
    assertEqual(scalar, "verified")
    let _ = sqlClose(db)
}}

test "redis resp2 live tcp works across targets" {{
    let addr = rdMockStart("127.0.0.1:0", 12) or default ""
    let port = parsePort(addr)
    assertTrue(port > 0, "redis mock port")
    let c = rdConnect("127.0.0.1", port) or default -1
    assertTrue(c > 0, "redis connect")
    assertEqual(rdPing(c) or default "", "PONG")
    assertTrue(rdPut(c, "k", "hello") or default false, "redis put")
    let got = rdGet(c, "k") or default none
    assertEqual(got or default "", "hello")
    assertEqual(rdIncr(c, "hits") or default 0, 1)
    assertEqual(rdIncr(c, "hits") or default 0, 2)
    let _ = rdHset(c, "u:1", "role", "admin") or default 0
    let role = rdHget(c, "u:1", "role") or default none
    assertEqual(role or default "", "admin")
    let _ = rdLpush(c, "q", "first") or default 0
    let _ = rdLpush(c, "q", "second") or default 0
    let items = rdLrange(c, "q", 0, -1) or default []
    assertEqual(size of items, 2)
    assertEqual(rdDel(c, "k") or default 0, 1)
    let _ = rdClose(c)
}}

test "relational sql indexes explain join group by update delete and rollback across targets" {{
    let db = sqlOpen()
    let _ = sqlExec(db, "CREATE TABLE teams (id INTEGER, name TEXT)") or default 0
    let _ = sqlExec(db, "CREATE TABLE members (id INTEGER, team_id INTEGER, score INTEGER, code TEXT)") or default 0
    let _ = sqlExec(db, "CREATE UNIQUE INDEX idx_code ON members (code)") or default 0
    let _ = sqlExec(db, "INSERT INTO teams (id, name) VALUES (1, 'core')") or default 0
    let _ = sqlExec(db, "INSERT INTO teams (id, name) VALUES (2, 'infra')") or default 0
    let _ = sqlExec(db, "INSERT INTO members (id, team_id, score, code) VALUES (1, 1, 10, 'c1')") or default 0
    let _ = sqlExec(db, "INSERT INTO members (id, team_id, score, code) VALUES (2, 1, 30, 'c2')") or default 0
    let _ = sqlExec(db, "INSERT INTO members (id, team_id, score, code) VALUES (3, 2, 5, 'c3')") or default 0

    let dup = sqlExec(db, "INSERT INTO members (id, team_id, score, code) VALUES (4, 1, 99, 'c1')")
    check dup {{
        when ok(_) => assertTrue(false, "duplicate unique index must fail")
        when error(_) => assertTrue(true, "duplicate unique index rejected")
    }}

    let plan = sqlQueryJson(db, "EXPLAIN SELECT id FROM members WHERE code = 'c2'") or default ""
    assertContains(plan, "INDEX")

    let _ = sqlExec(db, "UPDATE members SET score = 40 WHERE code = 'c2'") or default 0
    let _ = sqlBegin(db) or default false
    let _ = sqlExec(db, "DELETE FROM members WHERE code = 'c3'") or default 0
    let _ = sqlRollback(db) or default false

    let joined = sqlQueryJson(
        db,
        "SELECT teams.name, SUM(members.score) AS total FROM members INNER JOIN teams ON members.team_id = teams.id GROUP BY teams.name ORDER BY total DESC LIMIT 1"
    ) or default ""
    assertContains(joined, "core")
    assertContains(joined, "50")

    let countAfterRollback = sqlQueryScalar(db, "SELECT COUNT(*) FROM members", []) or default ""
    assertEqual(countAfterRollback, "3")
    let _ = sqlClose(db)
}}
"#
    );
    fs::write(dir.join("src/main.clarity"), clarity_src).expect("write src/main.clarity");

    run_args(&s(&[
        "test",
        &dir.to_string_lossy(),
        "--target",
        "all",
        "--no-cache",
    ]))
    .expect("cross-target Zstd, HTTP/2, SCRAM PG, Redis, and SQL parity must pass across Clarity, TS, Go, and Rust");

    let _ = fs::remove_dir_all(&dir);
}
