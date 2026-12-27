use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static COUNTER: AtomicU64 = AtomicU64::new(0);

fn clarity_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_clarity"))
}

fn temp_dir(prefix: &str) -> PathBuf {
    let n = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "clarity-beyond-{prefix}-{}-{n}",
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
        format!(
            "[project]\nname = \"{name}\"\nentry = \"src/main.clarity\"\n\n[targets]\n"
        ),
    )
    .expect("write clarity.toml");
    fs::write(src_dir.join("main.clarity"), main_clarity).expect("write main.clarity");
}

fn run_clarity(args: &[&str], dir: &Path) -> std::process::Output {
    Command::new(clarity_bin())
        .args(args)
        .current_dir(dir)
        .output()
        .expect("spawn clarity")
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

fn has_elf_phdr_type(elf: &[u8], want_type: u32) -> bool {
    if elf.len() < 64 || &elf[0..4] != b"\x7fELF" {
        return false;
    }
    let e_phoff = u64::from_le_bytes(elf[32..40].try_into().unwrap()) as usize;
    let e_phentsize = u16::from_le_bytes(elf[54..56].try_into().unwrap()) as usize;
    let e_phnum = u16::from_le_bytes(elf[56..58].try_into().unwrap()) as usize;
    for i in 0..e_phnum {
        let off = e_phoff + i * e_phentsize;
        if off + 4 <= elf.len() {
            let p_type = u32::from_le_bytes(elf[off..off + 4].try_into().unwrap());
            if p_type == want_type {
                return true;
            }
        }
    }
    false
}

#[test]
fn live_tls13_and_https_work_in_interpreter_and_native_elf64() {
    let dir = temp_dir("tls13-https");
    let src = r#"
from "clarity:tls" use {
    x25519Keypair, x25519Shared, chacha20Seal, chacha20Open,
    mockServerStart as tlsMockServerStart, connect as tlsConnect,
    send as tlsSend, recv as tlsRecv, close as tlsClose
}
from "clarity:http" use {
    routerNew, routerAdd, routerClose, httpsServerStart, get as httpGet
}
from "clarity:json" use { getText }
from "clarity:regex" use { captures }

function extractPort(addr: Text) returns Whole or error Text {
    let caps = captures(":([0-9]+)$", addr) or fail
    let portText = caps[1] or fail with "missing port"
    return parseInteger(portText)
}

public function main() {
    let kpA = x25519Keypair()
    let kpB = x25519Keypair()
    let secA = getText(kpA, "/secretHex") or default ""
    let pubA = getText(kpA, "/publicHex") or default ""
    let secB = getText(kpB, "/secretHex") or default ""
    let pubB = getText(kpB, "/publicHex") or default ""
    let shA = x25519Shared(secA, pubB) or default "errA"
    let shB = x25519Shared(secB, pubA) or default "errB"
    let ecdhMatch = shA == shB and length of shA == 64

    let nonce = "000102030405060708090a0b"
    let ct = chacha20Seal(shA, nonce, "hdr", "clarity-tls13") or default ""
    let pt = chacha20Open(shB, nonce, "hdr", ct) or default ""

    let tlsAddr = tlsMockServerStart("127.0.0.1:0", "TLS13:", 2) or default ""
    let tlsPort = extractPort(tlsAddr) or default 0
    let conn = tlsConnect("127.0.0.1", tlsPort, "http/1.1") or default 0
    let _ = tlsSend(conn, "ping-secure") or default 0
    let reply = tlsRecv(conn) or default ""
    let _ = tlsClose(conn)

    let router = routerNew()
    let _ = routerAdd(router, "GET", "/v1/health", 200, "application/json", "{{\"tls\":\"1.3\",\"ok\":true}}")
    let httpsAddr = httpsServerStart(router, "127.0.0.1:0", 2) or default ""
    let httpsResp = httpGet("{httpsAddr}/v1/health") or default ""
    let _ = routerClose(router)

    print("ecdh={ecdhMatch}")
    print("aead={pt}")
    print("tls={reply}")
    print("https={httpsResp}")
}
"#;
    write_project(&dir, "tls13-demo", src);

    // 1. Interpreter (`clarity run`)
    let interp_out = assert_ok_stdout(&run_clarity(&["run", "."], &dir), "clarity run tls13");
    assert!(interp_out.contains("ecdh=true"), "interp: {interp_out}");
    assert!(interp_out.contains("aead=clarity-tls13"), "interp: {interp_out}");
    assert!(interp_out.contains("tls=TLS13:ping-secure"), "interp: {interp_out}");
    assert!(interp_out.contains("\"status\":200"), "interp: {interp_out}");
    assert!(interp_out.contains("1.3"), "interp: {interp_out}");

    // 2. Native ELF64 (`clarity compile` + direct execution + `clarity inspect`)
    let bin_path = dir.join("tls13_native");
    let bin_str = bin_path.to_str().unwrap();
    let _ = assert_ok_stdout(
        &run_clarity(&["compile", ".", "--out", bin_str], &dir),
        "clarity compile tls13",
    );
    let inspect_out = assert_ok_stdout(
        &run_clarity(&["inspect", bin_str], &dir),
        "clarity inspect tls13",
    );
    assert!(
        inspect_out.contains("Proof Certificate") || inspect_out.contains("Merkle"),
        "inspect: {inspect_out}"
    );
    let native_out = assert_ok_stdout(
        &Command::new(&bin_path)
            .env("CLARITY_RT_BIN", clarity_bin())
            .output()
            .expect("run native tls13"),
        "native tls13 binary",
    );
    assert!(native_out.contains("ecdh=true"), "native: {native_out}");
    assert!(native_out.contains("aead=clarity-tls13"), "native: {native_out}");
    assert!(native_out.contains("tls=TLS13:ping-secure"), "native: {native_out}");
    assert!(native_out.contains("\"status\":200"), "native: {native_out}");
    assert!(native_out.contains("1.3"), "native: {native_out}");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn live_http2_hpack_and_grpc_h2_work_end_to_end() {
    let dir = temp_dir("h2-grpc");
    let src = r#"
from "clarity:http" use {
    routerNew, routerAdd, routerClose,
    h2ServerStart, h2Request, h2FrameEncode, h2FrameDecode,
    hpackEncode, hpackDecode
}
from "clarity:grpc" use {
    serviceNew, serviceAddMethod, h2ServerStart as grpcH2ServerStart,
    callH2 as grpcCallH2, serviceClose
}

public function main() {
    let hdrs = "{{\":method\":\"GET\",\":path\":\"/items\",\"x-clarity\":\"h2\"}}"
    let hpackB64 = hpackEncode(hdrs) or default ""
    let hpackBack = hpackDecode(hpackB64) or default ""

    let frameB64 = h2FrameEncode(0, 1, 3, "aGVsbG8=") or default ""
    let frameJson = h2FrameDecode(frameB64) or default ""

    let router = routerNew()
    let _ = routerAdd(router, "GET", "/h2/users/:id", 200, "application/json", "{{\"user\":\"{{id}}\",\"proto\":\"h2\"}}")
    let h2Addr = h2ServerStart(router, "127.0.0.1:0", 2) or default ""
    let h2Resp = h2Request(h2Addr, "GET", "/h2/users/42", "{{\"x-trace\":\"abc\"}}", "") or default ""
    let _ = routerClose(router)

    let svc = serviceNew("OrderService")
    let _ = serviceAddMethod(svc, "GetOrder", "{{\"order\":\"{{id}}\",\"state\":\"proved\"}}")
    let grpcAddr = grpcH2ServerStart(svc, "127.0.0.1:0", 2) or default ""
    let grpcResp = grpcCallH2(grpcAddr, "OrderService", "GetOrder", "{{\"id\":\"ORD-9\"}}") or default ""
    let _ = serviceClose(svc)

    print("hpack={hpackBack}")
    print("frame={frameJson}")
    print("h2={h2Resp}")
    print("grpc_h2={grpcResp}")
}
"#;
    write_project(&dir, "h2-grpc-demo", src);

    let interp_out = assert_ok_stdout(&run_clarity(&["run", "."], &dir), "clarity run h2+grpc");
    assert!(interp_out.contains("x-clarity"), "interp: {interp_out}");
    assert!(interp_out.contains("\"streamId\":3"), "interp: {interp_out}");
    assert!(interp_out.contains("42") && interp_out.contains("h2"), "interp: {interp_out}");
    assert!(interp_out.contains("ORD-9") && interp_out.contains("proved"), "interp: {interp_out}");

    let bin_path = dir.join("h2_grpc_native");
    let bin_str = bin_path.to_str().unwrap();
    let _ = assert_ok_stdout(
        &run_clarity(&["compile", ".", "--out", bin_str], &dir),
        "clarity compile h2+grpc",
    );
    let native_out = assert_ok_stdout(
        &Command::new(&bin_path)
            .env("CLARITY_RT_BIN", clarity_bin())
            .output()
            .expect("run native h2+grpc"),
        "native h2+grpc binary",
    );
    assert!(native_out.contains("x-clarity"), "native: {native_out}");
    assert!(native_out.contains("\"streamId\":3"), "native: {native_out}");
    assert!(native_out.contains("42") && native_out.contains("h2"), "native: {native_out}");
    assert!(native_out.contains("ORD-9") && native_out.contains("proved"), "native: {native_out}");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn live_pg_scram_sha256_auth_enforces_password_and_queries_sql() {
    let dir = temp_dir("pg-scram");
    let src = r#"
from "clarity:sql" use { openMemory as sqlOpen, exec as sqlExec, close as sqlClose }
from "clarity:pg" use {
    pbkdf2Sha256, mockServerStartScram, connect as pgConnect,
    queryJson as pgQueryJson, close as pgClose
}
from "clarity:regex" use { captures }

function extractPort(addr: Text) returns Whole or error Text {
    let caps = captures(":([0-9]+)$", addr) or fail
    let portText = caps[1] or fail with "missing port"
    return parseInteger(portText)
}

public function main() {
    let dk = pbkdf2Sha256("password", "salt", 1)
    let db = sqlOpen()
    let _ = sqlExec(db, "CREATE TABLE ledger (id INTEGER PRIMARY KEY, owner TEXT, balance INTEGER)") or default 0
    let _ = sqlExec(db, "INSERT INTO ledger (id, owner, balance) VALUES (1, 'Ada', 900)") or default 0

    let addr = mockServerStartScram("127.0.0.1:0", db, "scram-pass-256", 6) or default ""
    let port = extractPort(addr) or default 0

    let badStatus = match pgConnect("127.0.0.1", port, "postgres", "bank", "wrong-pass") {
        ok(_) => "unexpected-ok"
        error(_) => "rejected"
    }
    let conn = pgConnect("127.0.0.1", port, "postgres", "bank", "scram-pass-256") or default 0
    let rows = pgQueryJson(conn, "SELECT owner, balance FROM ledger WHERE id = 1") or default ""
    let _ = pgClose(conn)
    let _ = sqlClose(db)

    print("pbkdf2={dk}")
    print("bad={badStatus}")
    print("rows={rows}")
}
"#;
    write_project(&dir, "pg-scram-demo", src);

    let expected_dk = "120fb6cffcf8b32c43e7225256c4f837a86548c92ccc35480805987cb70be17b";
    let interp_out = assert_ok_stdout(&run_clarity(&["run", "."], &dir), "clarity run pg scram");
    assert!(interp_out.contains(&format!("pbkdf2={expected_dk}")), "interp: {interp_out}");
    assert!(interp_out.contains("bad=rejected"), "interp: {interp_out}");
    assert!(interp_out.contains("Ada") && interp_out.contains("900"), "interp: {interp_out}");

    let bin_path = dir.join("pg_scram_native");
    let bin_str = bin_path.to_str().unwrap();
    let _ = assert_ok_stdout(
        &run_clarity(&["compile", ".", "--out", bin_str], &dir),
        "clarity compile pg scram",
    );
    let native_out = assert_ok_stdout(
        &Command::new(&bin_path)
            .env("CLARITY_RT_BIN", clarity_bin())
            .output()
            .expect("run native pg scram"),
        "native pg scram binary",
    );
    assert!(native_out.contains(&format!("pbkdf2={expected_dk}")), "native: {native_out}");
    assert!(native_out.contains("bad=rejected"), "native: {native_out}");
    assert!(native_out.contains("Ada") && native_out.contains("900"), "native: {native_out}");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn sql_btree_indexes_explain_and_acid_wal_crash_recovery() {
    let dir = temp_dir("sql-wal");
    let db_path = dir.join("orders.db");
    let wal_path = dir.join("orders.db.wal");
    let db_str = db_path.to_str().unwrap().replace('\\', "/");

    let phase1 = format!(
        r#"
from "clarity:sql" use {{ openFile, exec, queryJson, close }}

public function main() {{
    let db = openFile("{db_str}") or default 0
    let _ = exec(db, "CREATE TABLE orders (id INTEGER PRIMARY KEY, sku TEXT, qty INTEGER)") or default 0
    let _ = exec(db, "INSERT INTO orders (id, sku, qty) VALUES (1, 'alpha', 10)") or default 0
    let _ = exec(db, "INSERT INTO orders (id, sku, qty) VALUES (2, 'beta', 20)") or default 0
    let _ = exec(db, "INSERT INTO orders (id, sku, qty) VALUES (3, 'delta', 30)") or default 0

    let planBefore = queryJson(db, "EXPLAIN SELECT id, sku FROM orders WHERE sku = 'beta'") or default ""
    let _ = exec(db, "CREATE UNIQUE INDEX idx_orders_sku ON orders (sku)") or default 0
    let dupStatus = match exec(db, "INSERT INTO orders (id, sku, qty) VALUES (4, 'beta', 99)") {{
        ok(_) => "dup-allowed"
        error(_) => "dup-blocked"
    }}
    let planAfter = queryJson(db, "EXPLAIN SELECT id, sku FROM orders WHERE sku = 'beta'") or default ""
    let rangeRows = queryJson(db, "SELECT sku FROM orders WHERE sku >= 'beta' AND sku <= 'delta' ORDER BY sku ASC") or default ""
    // Intentionally exit without close/checkpoint to simulate crash with uncheckpointed WAL on disk.

    print("before={{planBefore}}")
    print("dup={{dupStatus}}")
    print("after={{planAfter}}")
    print("range={{rangeRows}}")
}}
"#
    );
    write_project(&dir, "sql-wal-p1", &phase1);
    let out1 = assert_ok_stdout(&run_clarity(&["run", "."], &dir), "sql phase 1");
    assert!(out1.contains("FULL TABLE SCAN"), "before: {out1}");
    assert!(out1.contains("dup=dup-blocked"), "dup: {out1}");
    assert!(out1.contains("INDEX SCAN") && out1.contains("idx_orders_sku"), "after: {out1}");
    assert!(out1.contains("beta") && out1.contains("delta") && !out1.contains("alpha"), "range: {out1}");
    assert!(wal_path.exists(), "WAL file must exist at {}", wal_path.display());

    // Simulate power loss: append a torn/corrupted trailing WAL frame.
    let mut wal_bytes = fs::read(&wal_path).expect("read wal");
    wal_bytes.extend_from_slice(b"WAL1 deadbeef 999 partial_torn_write");
    fs::write(&wal_path, &wal_bytes).expect("write torn wal");

    // Reopen via Clarity, verify committed rows & index survive torn WAL frame, then checkpoint.
    let phase2 = format!(
        r#"
from "clarity:sql" use {{ openFile, queryJson, checkpoint, close }}

public function main() {{
    let db = openFile("{db_str}") or default 0
    let plan = queryJson(db, "EXPLAIN SELECT id, sku FROM orders WHERE sku = 'delta'") or default ""
    let row = queryJson(db, "SELECT id, qty FROM orders WHERE sku = 'delta'") or default ""
    let ck = checkpoint(db) or default false
    let _ = close(db)
    print("recovered_plan={{plan}}")
    print("recovered_row={{row}}")
    print("checkpoint={{ck}}")
}}
"#
    );
    write_project(&dir, "sql-wal-p2", &phase2);
    let out2 = assert_ok_stdout(&run_clarity(&["run", "."], &dir), "sql phase 2 recovery");
    assert!(out2.contains("INDEX SCAN") && out2.contains("idx_orders_sku"), "plan: {out2}");
    assert!(out2.contains("30"), "recovered row: {out2}");
    assert!(out2.contains("checkpoint=true"), "checkpoint: {out2}");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn zero_linker_dynamic_elf64_c_ffi_libc_libm_and_custom_shared_lib() {
    let dir = temp_dir("c-ffi-live");

    // Build a real C shared library exercising Whole, Decimal, Flag, Text return,
    // 8-arg System V stack overflow, and Nothing (void) side-effects.
    let c_src = dir.join("custom.c");
    let so_path = dir.join("libclarity_custom.so");
    fs::write(
        &c_src,
        r#"
#include <stdint.h>
#include <math.h>

static int64_t g_counter = 0;

int64_t add_mul(int64_t a, int64_t b, int64_t c) {
    return (a + b) * c;
}

double hypot_scaled(double x, double y, double s) {
    return sqrt(x * x + y * y) * s;
}

int is_even_i64(int64_t n) {
    return (n % 2) == 0 ? 1 : 0;
}

const char* greet_label(int64_t id) {
    return id == 7 ? "clarity-c-ffi-ok" : "other";
}

int64_t sum_8_args(int64_t a, int64_t b, int64_t c, int64_t d,
                   int64_t e, int64_t f, int64_t g, int64_t h) {
    return a + b + c + d + e + f + g + h;
}

void bump_counter(int64_t delta) {
    g_counter += delta;
}

int64_t read_counter(void) {
    return g_counter;
}
"#,
    )
    .expect("write custom.c");

    let cc_out = Command::new("cc")
        .args([
            "-shared",
            "-fPIC",
            "-O2",
            c_src.to_str().unwrap(),
            "-lm",
            "-o",
            so_path.to_str().unwrap(),
        ])
        .output()
        .expect("invoke cc");
    assert_ok_stdout(&cc_out, "compile libclarity_custom.so");

    let clarity_src = r#"
from c "libc.so.6" {
    function labs(x: Whole) returns Whole
    function strlen(s: Text) returns Whole
    function getpid() returns Whole
}

from c "libm.so.6" {
    function sqrt(x: Decimal) returns Decimal
    function pow(x: Decimal, y: Decimal) returns Decimal
}

from c "libclarity_custom.so" {
    function add_mul(a: Whole, b: Whole, c: Whole) returns Whole
    function hypot_scaled(x: Decimal, y: Decimal, s: Decimal) returns Decimal
    function is_even_i64(n: Whole) returns Boolean
    function greet_label(id: Whole) returns Text
    function sum_8_args(a: Whole, b: Whole, c: Whole, d: Whole, e: Whole, f: Whole, g: Whole, h: Whole) returns Whole
    function bump_counter(delta: Whole) returns Nothing
    function read_counter() returns Whole
}

pure function doublePositive(n: Whole) returns Whole
    require n > 0
    ensure result >= 2
{
    return n + n
}

public function main() {
    let proved = doublePositive(21)
    let a = labs(-42)
    let n = strlen("clarity-zero-linker")
    let pid = getpid()
    let r = sqrt(81.0)
    let p = pow(2.0, 10.0)
    let m = add_mul(3, 4, 6)
    let h = hypot_scaled(3.0, 4.0, 2.0)
    let ev = is_even_i64(42)
    let od = is_even_i64(43)
    let lbl = greet_label(7)
    let s8 = sum_8_args(1, 2, 3, 4, 5, 6, 7, 8)
    bump_counter(15)
    bump_counter(27)
    let cnt = read_counter()

    print("proved={proved}")
    print("labs={a}")
    print("strlen={n}")
    print("pid_ok={pid > 0}")
    print("sqrt={r}")
    print("pow={p}")
    print("add_mul={m}")
    print("hypot={h}")
    print("even={ev} odd={od}")
    print("label={lbl}")
    print("sum8={s8}")
    print("counter={cnt}")
}
"#;
    write_project(&dir, "c-ffi-live", clarity_src);

    let bin_path = dir.join("c_ffi_live_bin");
    let exe_path = dir.join("c_ffi_live.exe");
    let bin_str = bin_path.to_str().unwrap();
    let exe_str = exe_path.to_str().unwrap();

    // Compile BOTH Linux dynamic ELF64 AND Windows multi-DLL PE32+ in one shot (with full verification!)
    let compile_out = assert_ok_stdout(
        &run_clarity(
            &["compile", ".", "--out", bin_str, "--emit-windows-exe", exe_str],
            &dir,
        ),
        "clarity compile c-ffi",
    );
    assert!(compile_out.contains("2 contract(s) proved"), "compile: {compile_out}");

    // Verify dynamic ELF64 structure: PT_PHDR (6), PT_INTERP (3), PT_DYNAMIC (2), PT_NOTE (4).
    let elf_bytes = fs::read(&bin_path).expect("read dynamic ELF64");
    assert!(has_elf_phdr_type(&elf_bytes, 6), "missing PT_PHDR");
    assert!(has_elf_phdr_type(&elf_bytes, 3), "missing PT_INTERP");
    assert!(has_elf_phdr_type(&elf_bytes, 2), "missing PT_DYNAMIC");
    assert!(has_elf_phdr_type(&elf_bytes, 4), "missing PT_NOTE proof certificate");

    // Verify PE32+ contains our declared DLLs and proof certificate.
    let pe_bytes = fs::read(&exe_path).expect("read PE32+");
    assert_eq!(&pe_bytes[0..2], b"MZ");
    assert!(
        pe_bytes.windows(b"libclarity_custom.so".len()).any(|w| w == b"libclarity_custom.so"),
        "PE32+ import table missing custom library"
    );
    assert!(
        clarity::backend::pe::read_pe_proof_certificate(&pe_bytes).is_some(),
        "PE32+ missing .cproof certificate"
    );

    // Verify `clarity inspect` validates the embedded proof certificate on dynamic ELF64.
    let inspect_out = assert_ok_stdout(
        &run_clarity(&["inspect", bin_str], &dir),
        "clarity inspect dynamic ELF64",
    );
    assert!(
        inspect_out.contains("Proof Certificate") || inspect_out.contains("Merkle"),
        "inspect: {inspect_out}"
    );

    // Execute the standalone zero-linker dynamic ELF64 live on Linux!
    let exec_out = assert_ok_stdout(
        &Command::new(&bin_path)
            .env("LD_LIBRARY_PATH", &dir)
            .output()
            .expect("execute dynamic ELF64"),
        "execute dynamic ELF64",
    );
    assert_eq!(
        exec_out,
        "proved=42\nlabs=42\nstrlen=19\npid_ok=true\nsqrt=9\npow=1024\nadd_mul=42\nhypot=10\neven=true odd=false\nlabel=clarity-c-ffi-ok\nsum8=36\ncounter=42\n"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn unified_verified_native_elf64_mega_binary_combines_c_ffi_all_batteries_tui_and_gui() {
    let dir = temp_dir("mega-native");
    let src = r#"
from c "libc.so.6" {
    function labs(x: Whole) returns Whole
    function strlen(s: Text) returns Whole
}
from c "libm.so.6" {
    function sqrt(x: Decimal) returns Decimal
}
from "clarity:json" use { getText, merge }
from "clarity:sql" use { openMemory as sqlOpen, exec as sqlExec, queryJson as sqlQuery, close as sqlClose }
from "clarity:compress" use { zstdText, unzstdText }
from "clarity:data" use { blake3, cborEncode, cborDecode }
from "clarity:tls" use {
    x25519Keypair, x25519Shared, chacha20Seal, chacha20Open,
    mockServerStart as tlsMockServerStart, connect as tlsConnect,
    send as tlsSend, recv as tlsRecv, close as tlsClose
}
from "clarity:http" use {
    routerNew, routerAdd, routerClose, httpsServerStart, get as httpGet,
    h2ServerStart, h2Request
}
from "clarity:pg" use {
    mockServerStartScram, connect as pgConnect, queryJson as pgQuery, close as pgClose
}
from "clarity:grpc" use {
    serviceNew, serviceAddMethod, h2ServerStart as grpcH2Start, callH2 as grpcCallH2, serviceClose
}
from "clarity:tui" use { panel, heading, renderText }
from "clarity:gui" use { window, heading as guiHeading, renderHtml }
from "clarity:regex" use { captures }

pure function boundedScore(x: Whole) returns Whole
    require x >= 0
    ensure result >= 10
{
    return x + 10
}

function extractPort(addr: Text) returns Whole or error Text {
    let caps = captures(":([0-9]+)$", addr) or fail
    let portText = caps[1] or fail with "missing port"
    return parseInteger(portText)
}

public function main() {
    // 1. Formal verification + direct C FFI (libc + libm)
    let score = boundedScore(32)
    let cLen = strlen("beyond-blood")
    let cAbs = labs(-99)
    let cSqrt = sqrt(144.0)

    // 2. JSON + Compress (Zstd) + Data (BLAKE3 + CBOR)
    let merged = merge("{{\"a\":1}}", "{{\"lang\":\"clarity\"}}") or default ""
    let lang = getText(merged, "/lang") or default ""
    let z = zstdText("clarity-zstd-payload-clarity-zstd-payload")
    let uz = unzstdText(z) or default ""
    let h = blake3("clarity")
    let cb = cborEncode("{{\"v\":7}}") or default ""
    let cbBack = cborDecode(cb) or default ""

    // 3. SQL B-Tree Index + EXPLAIN
    let db = sqlOpen()
    let _ = sqlExec(db, "CREATE TABLE users (id INTEGER PRIMARY KEY, email TEXT)") or default 0
    let _ = sqlExec(db, "CREATE UNIQUE INDEX idx_email ON users (email)") or default 0
    let _ = sqlExec(db, "INSERT INTO users (id, email) VALUES (1, 'ada@clarity.dev')") or default 0
    let plan = sqlQuery(db, "EXPLAIN SELECT id FROM users WHERE email = 'ada@clarity.dev'") or default ""

    // 4. Live PostgreSQL SCRAM-SHA-256 over TCP backed by that SQL DB
    let pgAddr = mockServerStartScram("127.0.0.1:0", db, "mega-scram", 4) or default ""
    let pgPort = extractPort(pgAddr) or default 0
    let pgConn = pgConnect("127.0.0.1", pgPort, "postgres", "prod", "mega-scram") or default 0
    let pgRows = pgQuery(pgConn, "SELECT email FROM users WHERE id = 1") or default ""
    let _ = pgClose(pgConn)
    let _ = sqlClose(db)

    // 5. Live RFC 8446 TLS 1.3 + X25519 + ChaCha20-Poly1305
    let kp1 = x25519Keypair()
    let kp2 = x25519Keypair()
    let s1 = getText(kp1, "/secretHex") or default ""
    let p2 = getText(kp2, "/publicHex") or default ""
    let shared = x25519Shared(s1, p2) or default ""
    let ct = chacha20Seal(shared, "0102030405060708090a0b0c", "aad", "ok-aead") or default ""
    let pt = chacha20Open(shared, "0102030405060708090a0b0c", "aad", ct) or default ""
    let tlsAddr = tlsMockServerStart("127.0.0.1:0", "OK:", 2) or default ""
    let tlsPort = extractPort(tlsAddr) or default 0
    let tConn = tlsConnect("127.0.0.1", tlsPort, "http/1.1") or default 0
    let _ = tlsSend(tConn, "hello-tls") or default 0
    let tlsMsg = tlsRecv(tConn) or default ""
    let _ = tlsClose(tConn)

    // 6. Live HTTPS (TLS 1.3) + Live RFC 9113 HTTP/2
    let router = routerNew()
    let _ = routerAdd(router, "GET", "/ping", 200, "application/json", "{{\"pong\":true}}")
    let httpsAddr = httpsServerStart(router, "127.0.0.1:0", 2) or default ""
    let httpsRes = httpGet("{httpsAddr}/ping") or default ""
    let h2Addr = h2ServerStart(router, "127.0.0.1:0", 2) or default ""
    let h2Res = h2Request(h2Addr, "GET", "/ping", "{{}}", "") or default ""
    let _ = routerClose(router)

    // 7. Live HTTP/2 gRPC
    let svc = serviceNew("Verify")
    let _ = serviceAddMethod(svc, "Check", "{{\"status\":\"verified\",\"who\":\"{{who}}\"}}")
    let grpcAddr = grpcH2Start(svc, "127.0.0.1:0", 2) or default ""
    let grpcRes = grpcCallH2(grpcAddr, "Verify", "Check", "{{\"who\":\"native\"}}") or default ""
    let _ = serviceClose(svc)

    // 8. Opaque Handle Round-Trip: TUI + GUI
    let tuiNode = panel("Native TUI", heading("All Systems Proved"))
    let tuiTxt = renderText(tuiNode, 40, 6)
    let guiNode = window("Native GUI", [guiHeading("Clarity Native Studio")])
    let guiHtml = renderHtml(guiNode, "Clarity Native Studio", "dark")

    print("ffi={score},{cLen},{cAbs},{cSqrt}")
    print("codecs={lang}|{uz}|{length of h}|{cbBack}")
    print("sql_plan={plan}")
    print("pg_scram={pgRows}")
    print("tls={pt}|{tlsMsg}")
    print("https={httpsRes}")
    print("h2={h2Res}")
    print("grpc_h2={grpcRes}")
    print("tui={tuiTxt}")
    print("gui={guiHtml}")
}
"#;
    write_project(&dir, "mega-native", src);

    let bin_path = dir.join("mega_native_bin");
    let bin_str = bin_path.to_str().unwrap();

    // Compile with FULL formal verification enabled!
    let compile_out = assert_ok_stdout(
        &run_clarity(&["compile", ".", "--out", bin_str], &dir),
        "clarity compile mega native binary",
    );
    assert!(compile_out.contains("2 contract(s) proved"), "compile: {compile_out}");

    // Confirm BOTH dynamic ELF64 (C FFI) AND embedded PT_NOTE proof certificate!
    let elf_bytes = fs::read(&bin_path).expect("read mega ELF64");
    assert!(has_elf_phdr_type(&elf_bytes, 3), "mega binary missing PT_INTERP");
    assert!(has_elf_phdr_type(&elf_bytes, 2), "mega binary missing PT_DYNAMIC");
    assert!(has_elf_phdr_type(&elf_bytes, 4), "mega binary missing PT_NOTE");

    let inspect_out = assert_ok_stdout(
        &run_clarity(&["inspect", bin_str], &dir),
        "clarity inspect mega binary",
    );
    assert!(
        inspect_out.contains("Proof Certificate") || inspect_out.contains("Merkle"),
        "inspect: {inspect_out}"
    );

    // Execute the single standalone verified native ELF64 binary directly!
    let run_out = assert_ok_stdout(
        &Command::new(&bin_path)
            .env("CLARITY_RT_BIN", clarity_bin())
            .output()
            .expect("run mega native binary"),
        "execute mega native binary",
    );
    assert!(run_out.contains("ffi=42,12,99,12"), "ffi: {run_out}");
    assert!(run_out.contains("codecs=clarity|clarity-zstd-payload-clarity-zstd-payload|64|"), "codecs: {run_out}");
    assert!(run_out.contains("\"v\":7"), "cbor: {run_out}");
    assert!(run_out.contains("INDEX SCAN") && run_out.contains("idx_email"), "sql: {run_out}");
    assert!(run_out.contains("ada@clarity.dev"), "pg scram: {run_out}");
    assert!(run_out.contains("tls=ok-aead|OK:hello-tls"), "tls: {run_out}");
    assert!(run_out.contains("https=") && run_out.contains("pong"), "https: {run_out}");
    assert!(run_out.contains("h2=") && run_out.contains("pong"), "h2: {run_out}");
    assert!(run_out.contains("grpc_h2=") && run_out.contains("verified") && run_out.contains("native"), "grpc_h2: {run_out}");
    assert!(run_out.contains("All Systems Proved"), "tui: {run_out}");
    assert!(run_out.contains("Clarity Native Studio") && run_out.contains("<html"), "gui: {run_out}");

    let _ = fs::remove_dir_all(&dir);
}
