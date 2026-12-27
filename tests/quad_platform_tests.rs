use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
#[cfg(target_os = "linux")]
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};

static COUNTER: AtomicU64 = AtomicU64::new(0);

fn clarity_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_clarity"))
}

fn temp_dir(prefix: &str) -> PathBuf {
    let n = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir =
        std::env::temp_dir().join(format!("clarity-quad-{prefix}-{}-{n}", std::process::id()));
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

/// Wine command in one shared prefix, or `None` when Wine is not installed.
/// The file lock serializes creation across test binaries. `$HOME/.wine` and
/// desktop menus stay untouched.
#[cfg(target_os = "linux")]
fn wine(exe: &Path) -> Option<Command> {
    static PREFIX: OnceLock<Option<PathBuf>> = OnceLock::new();
    fn command(prefix: &Path) -> Command {
        let mut c = Command::new("wine");
        c.env("WINEPREFIX", prefix)
            .env("WINEDEBUG", "-all")
            .env("WINEDLLOVERRIDES", "winemenubuilder.exe=d;mscoree=;mshtml=")
            .env("DISPLAY", "")
            .env_remove("WAYLAND_DISPLAY");
        c
    }
    let prefix = PREFIX.get_or_init(|| {
        let installed = Command::new("wine")
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success());
        if !installed {
            eprintln!("skipping live Windows checks: wine is not installed");
            return None;
        }
        let user = std::env::var("USER").unwrap_or_default();
        let prefix = std::env::temp_dir().join(format!("clarity-wine-{user}"));
        let lock = fs::File::create(prefix.with_extension("lock")).expect("create wine lock");
        lock.lock().expect("lock wine prefix");
        let ready = prefix.join(".clarity-ready");
        if !ready.exists() {
            let _ = fs::remove_dir_all(&prefix);
            fs::create_dir_all(&prefix).expect("create wine prefix");
            let init = command(&prefix)
                .args(["wineboot", "--init"])
                .output()
                .expect("run wineboot");
            assert!(init.status.success(), "wineboot failed: {init:?}");
            fs::write(&ready, "").expect("mark wine prefix ready");
        }
        Some(prefix)
    });
    let mut c = command(prefix.as_deref()?);
    c.arg(exe).current_dir(exe.parent().unwrap());
    Some(c)
}

fn elf_machine(elf: &[u8]) -> u16 {
    assert!(elf.len() >= 64 && &elf[0..4] == b"\x7fELF", "not ELF64");
    u16::from_le_bytes(elf[18..20].try_into().unwrap())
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

fn contains_bytes(haystack: &[u8], needle: &[u8]) -> bool {
    haystack.windows(needle.len()).any(|w| w == needle)
}

/// Runs a compiled Clarity `.wasm` module live in Node.js with:
/// - `clarity_host.call(reqPtr, reqLen) -> respPtr` synchronously bridged over
///   `worker_threads` + `SharedArrayBuffer` + `Atomics.wait` into one persistent
///   real `clarity __native-rt` child process.
/// - `env.print_str` writing directly to stdout.
/// - `libc.so.6` and `libm.so.6` C FFI imports when the module declares them.
fn run_wasm_live_with_native_rt(wasm_path: &Path) -> String {
    let runner_js = r#"
const fs = require('node:fs');
const { Worker, isMainThread, parentPort, workerData } = require('node:worker_threads');
const { spawn } = require('node:child_process');

if (!isMainThread) {
    const { clarityBin, ctrlSab, dataSab } = workerData;
    const ctrl = new Int32Array(ctrlSab);
    const dataView = new Uint8Array(dataSab);
    const child = spawn(clarityBin, ['__native-rt'], { stdio: ['pipe', 'pipe', 'inherit'] });

    let acc = Buffer.alloc(0);
    let pending = null;

    function measureVal(buf, off, kind) {
        if (kind === 0) return off;
        if (kind === 1 || kind === 2 || kind === 3 || kind === 7) {
            return off + 8 <= buf.length ? off + 8 : -1;
        }
        if (kind === 4) {
            if (off + 4 > buf.length) return -1;
            const len = buf.readUInt32LE(off);
            return off + 4 + len <= buf.length ? off + 4 + len : -1;
        }
        if (kind === 5) {
            if (off + 4 > buf.length) return -1;
            const n = buf.readUInt32LE(off);
            let p = off + 4;
            for (let i = 0; i < n; i++) {
                p = measureVal(buf, p, 4);
                if (p < 0) return -1;
            }
            return p;
        }
        if (kind === 6 || kind === 8) {
            if (off + 4 > buf.length) return -1;
            const n = buf.readUInt32LE(off);
            const end = off + 4 + n * 8;
            return end <= buf.length ? end : -1;
        }
        if (kind === 9) {
            if (off + 4 > buf.length) return -1;
            const n = buf.readUInt32LE(off);
            let p = off + 4;
            for (let i = 0; i < n; i++) {
                p = measureVal(buf, p, 5);
                if (p < 0) return -1;
            }
            return p;
        }
        if (kind === 10 || kind === 11) {
            if (off + 1 > buf.length) return -1;
            const tag = buf[off];
            if (tag !== 0) return off + 1;
            return measureVal(buf, off + 1, kind === 10 ? 4 : 1);
        }
        if (kind >= 12 && kind <= 17) {
            if (off + 1 > buf.length) return -1;
            const tag = buf[off];
            if (tag !== 0) return measureVal(buf, off + 1, 4);
            const inner = [1, 2, 3, 4, 5, 10][kind - 12];
            return measureVal(buf, off + 1, inner);
        }
        return -1;
    }

    function measureResp(buf, retKind) {
        if (buf.length < 1) return -1;
        if (buf[0] !== 0) return measureVal(buf, 1, 4);
        return measureVal(buf, 1, retKind);
    }

    function tryFinish() {
        if (!pending) return;
        const need = measureResp(acc, pending.retKind);
        if (need < 0) return;
        const resp = acc.subarray(0, need);
        acc = acc.subarray(need);
        dataView.set(resp, 0);
        Atomics.store(ctrl, 1, resp.length);
        pending = null;
        Atomics.store(ctrl, 0, 1);
        Atomics.notify(ctrl, 0, 1);
    }

    child.stdout.on('data', (chunk) => {
        acc = Buffer.concat([acc, chunk]);
        tryFinish();
    });

    parentPort.on('message', (msg) => {
        if (msg === 'shutdown') {
            child.stdin.end();
            child.kill();
            process.exit(0);
        }
        const req = Buffer.from(msg);
        const modLen = req.readUInt32LE(0);
        const fnLen = req.readUInt32LE(4 + modLen);
        const retKind = req[4 + modLen + 4 + fnLen];
        pending = { retKind };
        child.stdin.write(req);
        tryFinish();
    });
} else {
    const wasmPath = process.argv[2];
    const clarityBin = process.argv[3];
    const wasmBytes = fs.readFileSync(wasmPath);
    const mod = new WebAssembly.Module(wasmBytes);

    const ctrlSab = new SharedArrayBuffer(16);
    const dataSab = new SharedArrayBuffer(4 * 1024 * 1024);
    const ctrl = new Int32Array(ctrlSab);
    const dataView = new Uint8Array(dataSab);

    const worker = new Worker(__filename, {
        eval: false,
        workerData: { clarityBin, ctrlSab, dataSab },
    });

    let exportsObj = null;

    function readCString(ptr) {
        const buf = Buffer.from(exportsObj.memory.buffer);
        const end = buf.indexOf(0, ptr);
        return buf.toString('utf8', ptr, end < 0 ? buf.length : end);
    }

    const imports = {
        env: {
            print_str(ptr, len) {
                const s = Buffer.from(exportsObj.memory.buffer, ptr, len).toString('utf8');
                process.stdout.write(s + '\n');
            },
        },
        clarity_host: {
            call(reqPtr, reqLen) {
                const reqCopy = new Uint8Array(reqLen);
                reqCopy.set(new Uint8Array(exportsObj.memory.buffer, reqPtr, reqLen));
                Atomics.store(ctrl, 0, 0);
                worker.postMessage(reqCopy);
                Atomics.wait(ctrl, 0, 0);
                const respLen = Atomics.load(ctrl, 1);
                const ptr = exportsObj.clarity_alloc(respLen);
                // Re-read memory.buffer after clarity_alloc in case memory grew.
                new Uint8Array(exportsObj.memory.buffer, ptr, respLen).set(
                    dataView.subarray(0, respLen)
                );
                return ptr;
            },
        },
        'libc.so.6': {
            labs(x) { return x < 0n ? -x : x; },
            strlen(ptr) { return BigInt(Buffer.byteLength(readCString(ptr), 'utf8')); },
        },
        'libm.so.6': {
            sqrt(x) { return Math.sqrt(x); },
            pow(x, y) { return Math.pow(x, y); },
        },
    };

    const instance = new WebAssembly.Instance(mod, imports);
    exportsObj = instance.exports;
    exportsObj.main();
    worker.postMessage('shutdown');
    worker.terminate();
}
"#;

    let script_path = wasm_path.with_extension("runner.cjs");
    fs::write(&script_path, runner_js).expect("write node runner");
    let out = Command::new("node")
        .arg(&script_path)
        .arg(wasm_path)
        .arg(clarity_bin())
        .output()
        .expect("spawn node for live wasm execution");
    let _ = fs::remove_file(&script_path);
    assert_ok_stdout(&out, "node live wasm + clarity __native-rt")
}

#[test]
fn single_program_compiles_to_all_five_targets_and_matches_live_on_linux_and_node_wasm() {
    let dir = temp_dir("all-five");
    let src = r#"
from c "libc.so.6" {
    function labs(x: Whole) returns Whole
    function strlen(s: Text) returns Whole
}
from c "libm.so.6" {
    function sqrt(x: Decimal) returns Decimal
    function pow(x: Decimal, y: Decimal) returns Decimal
}
from "clarity:json" use { getText }
from "clarity:data" use { blake3 }
from "clarity:compress" use { zstdText, unzstdText }
from "clarity:sql" use { openMemory as sqlOpen, exec as sqlExec, queryJson as sqlQuery, close as sqlClose }
from "clarity:tui" use { panel, heading, renderText }
from "clarity:gui" use { window, heading as guiHeading, renderHtml }

pure function verifiedBonus(n: Whole) returns Whole
    require n >= 0
    ensure result >= 100
{
    return n + 100
}

public function main() {
    let bonus = verifiedBonus(42)
    let cAbs = labs(-77)
    let cLen = strlen("quad-platform")
    let cSqrt = sqrt(144.0)
    let cPow = pow(2.0, 8.0)

    let digest = blake3("clarity-quad")
    let comp = zstdText("clarity-zstd-quad-clarity-zstd-quad")
    let uncomp = unzstdText(comp) or default ""
    let jVal = getText("{{\"platform\":\"quad\",\"verified\":true}}", "/platform") or default ""

    let db = sqlOpen()
    let _ = sqlExec(db, "CREATE TABLE nodes (id INTEGER PRIMARY KEY, region TEXT)")
    let _ = sqlExec(db, "CREATE UNIQUE INDEX idx_nodes_region ON nodes (region)")
    let _ = sqlExec(db, "INSERT INTO nodes VALUES (1, 'eu-west')")
    let _ = sqlExec(db, "INSERT INTO nodes VALUES (2, 'us-east')")
    let plan = sqlQuery(db, "EXPLAIN SELECT id FROM nodes WHERE region = 'eu-west'") or default ""
    let rows = sqlQuery(db, "SELECT id, region FROM nodes WHERE region = 'eu-west'") or default ""
    let _ = sqlClose(db)

    let tuiOut = renderText(panel("Quad", heading("Active")), 32, 4)
    let guiOut = renderHtml(window("Quad", [guiHeading("Verified")]), "Quad", "dark")

    print("bonus={bonus}")
    print("c={cAbs}|{cLen}|{cSqrt}|{cPow}")
    print("json={jVal}")
    print("zstd={uncomp}")
    print("blake3={digest}")
    print("plan={plan}")
    print("rows={rows}")
    print("tui={tuiOut}")
    print("gui={guiOut}")
}
"#;
    write_project(&dir, "quad-all-five", src);

    let x64_path = dir.join("app_x86_64");
    let arm64_elf_path = dir.join("app_arm64_elf");
    let macos_path = dir.join("app_macos_arm64");
    let win_path = dir.join("app_windows.exe");
    let wasm_path = dir.join("app.wasm");

    let compile_out = assert_ok_stdout(
        &run_clarity(
            &[
                "compile",
                ".",
                "--out",
                x64_path.to_str().unwrap(),
                "--emit-arm64-elf",
                arm64_elf_path.to_str().unwrap(),
                "--emit-macos-arm64",
                macos_path.to_str().unwrap(),
                "--emit-windows-exe",
                win_path.to_str().unwrap(),
                "--emit-wasm",
                wasm_path.to_str().unwrap(),
            ],
            &dir,
        ),
        "compile all five targets in one shot",
    );
    assert!(
        compile_out.contains("2 contract(s) proved"),
        "expected dvc4 proof in compile output:\n{compile_out}"
    );

    // 1. Linux x86_64 dynamic ELF64
    let x64_bytes = fs::read(&x64_path).expect("read x86_64 ELF64");
    assert_eq!(elf_machine(&x64_bytes), 62, "EM_X86_64");
    assert!(has_elf_phdr_type(&x64_bytes, 3), "x86_64 missing PT_INTERP");
    assert!(
        has_elf_phdr_type(&x64_bytes, 2),
        "x86_64 missing PT_DYNAMIC"
    );
    assert!(has_elf_phdr_type(&x64_bytes, 4), "x86_64 missing PT_NOTE");

    // 2. Linux ARM64 dynamic ELF64
    let arm64_bytes = fs::read(&arm64_elf_path).expect("read ARM64 ELF64");
    assert_eq!(elf_machine(&arm64_bytes), 183, "EM_AARCH64");
    assert!(
        has_elf_phdr_type(&arm64_bytes, 3),
        "ARM64 missing PT_INTERP"
    );
    assert!(
        has_elf_phdr_type(&arm64_bytes, 2),
        "ARM64 missing PT_DYNAMIC"
    );
    assert!(has_elf_phdr_type(&arm64_bytes, 4), "ARM64 missing PT_NOTE");
    assert!(
        contains_bytes(&arm64_bytes, b"/lib/ld-linux-aarch64.so.1"),
        "ARM64 missing ld-linux-aarch64 interpreter"
    );

    // 3. macOS Apple Silicon ARM64 dynamic Mach-O
    let macho_bytes = fs::read(&macos_path).expect("read macOS Mach-O");
    assert_eq!(&macho_bytes[0..4], &[0xCF, 0xFA, 0xED, 0xFE], "MH_MAGIC_64");
    assert!(
        contains_bytes(&macho_bytes, b"__DATA"),
        "Mach-O missing __DATA"
    );
    assert!(
        contains_bytes(&macho_bytes, b"__got"),
        "Mach-O missing __got"
    );
    assert!(
        contains_bytes(&macho_bytes, b"/usr/lib/libSystem.B.dylib"),
        "Mach-O missing libSystem.B.dylib"
    );
    assert!(
        contains_bytes(&macho_bytes, b"__clarity_proof"),
        "Mach-O missing __clarity_proof"
    );
    assert!(
        clarity::backend::aarch64::read_macho_proof_certificate(&macho_bytes).is_some(),
        "Mach-O proof cert failed to decode"
    );

    // 4. Windows x86_64 PE32+
    let pe_bytes = fs::read(&win_path).expect("read Windows PE32+");
    assert_eq!(&pe_bytes[0..2], b"MZ");
    assert!(
        contains_bytes(&pe_bytes, b"KERNEL32.dll"),
        "PE missing KERNEL32.dll"
    );
    assert!(
        contains_bytes(&pe_bytes, b"CreatePipe"),
        "PE missing CreatePipe"
    );
    assert!(
        contains_bytes(&pe_bytes, b"CreateProcessA"),
        "PE missing CreateProcessA"
    );
    assert!(
        clarity::backend::pe::read_pe_proof_certificate(&pe_bytes).is_some(),
        "PE missing .cproof"
    );

    // 5. WebAssembly
    let wasm_bytes = fs::read(&wasm_path).expect("read Wasm");
    assert_eq!(&wasm_bytes[0..4], b"\0asm");
    assert!(
        contains_bytes(&wasm_bytes, b"clarity_host"),
        "Wasm missing clarity_host import"
    );
    assert!(
        contains_bytes(&wasm_bytes, b"clarity_alloc"),
        "Wasm missing clarity_alloc export"
    );
    assert!(
        clarity::backend::wasm::read_wasm_proof_certificate(&wasm_bytes).is_some(),
        "Wasm missing proof section"
    );

    // 6. Verify `clarity inspect` validates the embedded proof certificate on ALL FIVE binaries!
    for (label, path) in [
        ("x86_64 ELF64", &x64_path),
        ("ARM64 ELF64", &arm64_elf_path),
        ("macOS ARM64 Mach-O", &macos_path),
        ("Windows PE32+", &win_path),
        ("WebAssembly", &wasm_path),
    ] {
        let out = assert_ok_stdout(
            &run_clarity(&["inspect", path.to_str().unwrap()], &dir),
            &format!("clarity inspect {label}"),
        );
        assert!(
            out.contains("Proof Certificate") || out.contains("Merkle"),
            "inspect {label} missing proof info:\n{out}"
        );
    }

    // 7. Execute BOTH Linux x86_64 dynamic ELF64 AND WebAssembly (Node.js + real `clarity __native-rt`) LIVE!
    let native_out = assert_ok_stdout(
        &Command::new(&x64_path)
            .env("CLARITY_RT_BIN", clarity_bin())
            .output()
            .expect("run native x86_64 ELF64"),
        "live native x86_64 ELF64",
    );
    let wasm_out = run_wasm_live_with_native_rt(&wasm_path);

    assert!(native_out.contains("bonus=142"), "native:\n{native_out}");
    assert!(
        native_out.contains("c=77|13|12|256"),
        "native:\n{native_out}"
    );
    assert!(native_out.contains("json=quad"), "native:\n{native_out}");
    assert!(
        native_out.contains("zstd=clarity-zstd-quad-clarity-zstd-quad"),
        "native:\n{native_out}"
    );
    assert!(
        native_out.contains("INDEX_SCAN"),
        "native EXPLAIN:\n{native_out}"
    );
    assert!(
        native_out.contains("eu-west"),
        "native SQL rows:\n{native_out}"
    );
    assert!(native_out.contains("Active"), "native TUI:\n{native_out}");
    assert!(native_out.contains("Verified"), "native GUI:\n{native_out}");

    assert_eq!(
        native_out, wasm_out,
        "Native Linux x86_64 ELF64 and Live Node.js WebAssembly outputs MUST match byte-for-byte!"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn live_h2s_http2_over_tls13_alpn_h2_across_interpreter_native_and_node_wasm() {
    let dir = temp_dir("h2s-tri-runtime");
    let src = r#"
from "clarity:http" use { routerNew, routerAdd, routerClose, h2sServerStart, h2sRequest }
from "clarity:json" use { getText, getInt }

public function main() {
    let router = routerNew()
    let _ = routerAdd(router, "GET", "/v2/items/:id", 200, "application/json", "{{\"item\":\"{{id}}\",\"transport\":\"h2-tls13\"}}")
    let addr = h2sServerStart(router, "127.0.0.1:0", 2) or default ""
    let resp = h2sRequest(addr, "GET", "/v2/items/42", "{{\"x-mode\":\"encrypted-h2\"}}", "") or default ""
    let _ = routerClose(router)

    let status = getInt(resp, "/status") or default 0
    let alpn = getText(resp, "/alpn") or default ""
    let body = getText(resp, "/body") or default ""

    print("status={status}")
    print("alpn={alpn}")
    print("body={body}")
}
"#;
    write_project(&dir, "h2s-live", src);

    let x64_path = dir.join("h2s_x64");
    let wasm_path = dir.join("h2s.wasm");

    let _ = assert_ok_stdout(
        &run_clarity(
            &[
                "compile",
                ".",
                "--out",
                x64_path.to_str().unwrap(),
                "--emit-wasm",
                wasm_path.to_str().unwrap(),
            ],
            &dir,
        ),
        "compile h2s x64 + wasm",
    );

    let interp_out = assert_ok_stdout(&run_clarity(&["run", "."], &dir), "clarity run h2s");
    let native_out = assert_ok_stdout(
        &Command::new(&x64_path)
            .env("CLARITY_RT_BIN", clarity_bin())
            .output()
            .expect("run native h2s"),
        "native x86_64 h2s",
    );
    let wasm_out = run_wasm_live_with_native_rt(&wasm_path);

    let expected = "status=200\nalpn=h2\nbody={\"item\":\"42\",\"transport\":\"h2-tls13\"}\n";
    assert_eq!(interp_out, expected, "interpreter h2s output mismatch");
    assert_eq!(native_out, expected, "native x86_64 h2s output mismatch");
    assert_eq!(wasm_out, expected, "live Node.js Wasm h2s output mismatch");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn macos_arm64_dynamic_custom_dylib_and_host_std_structure_and_proof() {
    let dir = temp_dir("macos-dylib");
    let src = r#"
from c "libSystem.B.dylib" {
    function labs(x: Whole) returns Whole
    function strlen(s: Text) returns Whole
    function sqrt(x: Decimal) returns Decimal
}
from c "@loader_path/libclarity_custom.dylib" {
    function add_mul(a: Whole, b: Whole, c: Whole) returns Whole
}
from "clarity:json" use { getText }

pure function clampPositive(x: Whole) returns Whole
    require x > 0
    ensure result >= 1
{
    return x
}

public function main() {
    let v = clampPositive(7)
    let a = labs(-42)
    let n = strlen("apple-silicon")
    let r = sqrt(81.0)
    let m = add_mul(3, 4, 6)
    let t = getText("{{\"arch\":\"arm64\"}}", "/arch") or default ""
    print("{v}|{a}|{n}|{r}|{m}|{t}")
}
"#;
    write_project(&dir, "macos-custom", src);

    let macho_path = dir.join("macos_custom");
    let _ = assert_ok_stdout(
        &run_clarity(
            &[
                "compile",
                ".",
                "--emit-macos-arm64",
                macho_path.to_str().unwrap(),
            ],
            &dir,
        ),
        "compile macOS ARM64 custom dylib Mach-O",
    );

    let bytes = fs::read(&macho_path).expect("read Mach-O");
    assert_eq!(&bytes[0..4], &[0xCF, 0xFA, 0xED, 0xFE]);
    assert!(contains_bytes(&bytes, b"/usr/lib/libSystem.B.dylib"));
    assert!(contains_bytes(
        &bytes,
        b"@loader_path/libclarity_custom.dylib"
    ));
    assert!(contains_bytes(&bytes, b"__DATA"));
    assert!(contains_bytes(&bytes, b"__got"));
    assert!(contains_bytes(&bytes, b"_add_mul"));
    assert!(contains_bytes(&bytes, b"_labs"));
    assert!(contains_bytes(&bytes, b"__clarity_proof"));

    let inspect_out = assert_ok_stdout(
        &run_clarity(&["inspect", macho_path.to_str().unwrap()], &dir),
        "inspect macOS custom Mach-O",
    );
    assert!(
        inspect_out.contains("Proof Certificate") || inspect_out.contains("Merkle"),
        "inspect:\n{inspect_out}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[cfg(target_os = "linux")]
fn compile_windows(dir: &Path, name: &str, options: &[&str]) -> PathBuf {
    let exe = dir.join(format!("{name}.exe"));
    let mut args = vec!["compile", ".", "--emit-windows-exe", exe.to_str().unwrap()];
    args.extend(options);
    assert_ok_stdout(&run_clarity(&args, dir), "compile Windows executable");
    exe
}

#[cfg(target_os = "linux")]
#[test]
fn wine_live_bare_scalar_exit_status() {
    let dir = temp_dir("wine-bare");
    write_project(&dir, "bare", "fn main() -> Int { return 42 }\n");
    for (name, options, size) in [
        ("bare", &["--skip-verify"][..], 1536),
        ("certified", &[][..], 2048),
    ] {
        let exe = compile_windows(&dir, name, options);
        assert_eq!(fs::metadata(&exe).unwrap().len(), size, "{name}");
        let Some(mut run) = wine(&exe) else { return };
        let out = run.output().expect("run wine");
        assert_eq!(out.status.code(), Some(42), "{name}: {out:?}");
        assert!(out.stdout.is_empty(), "{name}: {out:?}");
    }
    let _ = fs::remove_dir_all(&dir);
}

#[cfg(target_os = "linux")]
#[test]
fn wine_live_runtime_and_proof_certificate() {
    let dir = temp_dir("wine-runtime");
    write_project(
        &dir,
        "wine_runtime",
        r#"
public capability Label {
    function tag(msg: Text) returns Text
}

record Item { name: Text, cents: Integer }

pure function clampCents(cents: Integer) returns Integer
    require cents >= 0
    ensure result >= 1
{
    return cents + 1
}

// Recursion keeps the handler behind a function pointer.
function describe(n: Integer) returns Text uses { Label } {
    if n == 0 {
        return Label.tag("end")
    }
    return Label.tag("n") + describe(n - 1)
}

function depth(n: Integer) returns Integer {
    if n == 0 {
        return 0
    }
    return 1 + depth(n - 1)
}

function plus(v: Integer, rate: Integer) returns Integer {
    return v plus rate percent rounded to nearest
}

function minus(v: Integer, rate: Integer) returns Integer {
    return v minus rate percent rounded to nearest
}

function main() {
    // The file is absent, so these values stay unknown to the optimizer.
    let missing = readFile("missing.txt")
    mutable one = 1
    mutable unit = 1.0
    if missing contains "x" {
        one = 2
        unit = 2.0
    }

    let item = Item { name: "tea", cents: clampCents(249) }
    print("{item.name} {item.cents} {item.name contains "ea"} {item.name contains "coffee"}")

    mutable xs: List of Integer = []
    for each i from 0 to 200000 {
        append i * one to xs
    }
    let last = xs[199999] or default -1
    let outside = xs[200000] or default -2
    print("list {size of xs} {last} {outside}")

    mutable stock: Map of Text to Integer = {}
    stock["a"] = 5
    stock["b"] = 6
    print("map {size of stock} {stock["b"] or default 0} {stock["z"] or default -1}")

    print("float {3.25 * unit} {unit / 3.0} {2.9999999 * unit} {-0.000001 * unit} {1234567.0 * unit}")
    print("percent {plus(one, 50)} {minus(one, 50)} {minus(-3 * one, 50)} {plus(4000000000000000000 * one, 10)}")
    print("depth {depth(50000 * one)}")

    let prefix = "café"
    provide {
        Label: {
            function tag(msg: Text) returns Text { return "{prefix}:{msg}" }
        }
    } {
        print(describe(2))
    }

    writeFile("naïve.txt", "wörld")
    print("file {readFile("naïve.txt")} {readFile("large.txt") contains "END"}")
}
"#,
    );
    fs::write(dir.join("large.txt"), "a".repeat(200_000) + "END").unwrap();
    let exe = compile_windows(&dir, "runtime", &[]);

    let bytes = fs::read(&exe).unwrap();
    let certificate = clarity::backend::pe::read_pe_proof_certificate(&bytes)
        .expect("extract .cproof certificate");
    assert!(!certificate.is_empty());
    assert_ok_stdout(&run_clarity(&["verify", "."], &dir), "clarity verify");
    let inspect = assert_ok_stdout(
        &run_clarity(&["inspect", "runtime.exe", "--verify-source", "."], &dir),
        "clarity inspect",
    );
    assert!(
        inspect.contains("AUTHENTIC (BLAKE3 Merkle root verified)"),
        "{inspect}"
    );

    // ASLR can load the image anywhere. A second preferred base proves that the
    // code holds no absolute addresses.
    const IMAGE_BASE_OFFSET: usize = 0x80 + 24 + 24;
    let moved = dir.join("moved.exe");
    let mut image = bytes.clone();
    assert_eq!(
        image[IMAGE_BASE_OFFSET..][..8],
        0x1_4000_0000u64.to_le_bytes()
    );
    image[IMAGE_BASE_OFFSET..][..8].copy_from_slice(&0x1_8000_0000u64.to_le_bytes());
    fs::write(&moved, image).unwrap();

    for exe in [&exe, &moved] {
        let Some(mut run) = wine(exe) else { return };
        assert_eq!(
            assert_ok_stdout(&run.output().expect("run wine"), "runtime under Wine"),
            "tea 250 true false\n\
             list 200000 199999 -2\n\
             map 2 6 -1\n\
             float 3.25 0.333333 3 -0.000001 1234567\n\
             percent 2 1 -1 4400000000000000000\n\
             depth 50000\n\
             café:ncafé:ncafé:end\n\
             file wörld true\n"
        );
    }
    assert_eq!(fs::read_to_string(dir.join("naïve.txt")).unwrap(), "wörld");
    let _ = fs::remove_dir_all(&dir);
}

#[cfg(target_os = "linux")]
#[test]
fn wine_live_trap_reports_and_exits_one() {
    let dir = temp_dir("wine-trap");
    write_project(
        &dir,
        "wine_trap",
        r#"
fn split(a: Int, b: Int) -> Int { return a / b }
function main() {
    print("before")
    print(split(5, 0))
}
"#,
    );
    let exe = compile_windows(&dir, "trap", &["--skip-verify"]);
    let Some(mut run) = wine(&exe) else { return };
    let out = run.output().expect("run wine");
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    assert_eq!(out.stdout, b"before\n");
    assert_eq!(out.stderr, b"clarity runtime trap\n");
    let _ = fs::remove_dir_all(&dir);
}

#[cfg(target_os = "linux")]
#[test]
fn wine_live_batteries_through_the_linux_runtime() {
    let dir = temp_dir("wine-batteries");
    write_project(
        &dir,
        "wine_batteries",
        r#"
from "clarity:json" use { getText }
from "clarity:data" use { sha256 }
from "clarity:tls" use { chacha20Seal, chacha20Open }
from "node:fs" use { writeFileSync, readFileSync, existsSync }

function main() {
    print(getText("{{\"os\":\"windows\"}}", "/os") or default "none")
    print(sha256("abc"))

    let key = "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"
    let nonce = "0102030405060708090a0b0c"
    let sealed = chacha20Seal(key, nonce, "header", "clarity on wine") or default "failed"
    print(chacha20Open(key, nonce, "header", sealed) or default "failed")
    print(chacha20Open(key, nonce, "forged", sealed) or default "rejected")

    writeFileSync("battery.txt", "from wine")
    print("{readFileSync("battery.txt")} {existsSync("battery.txt")} {existsSync("absent.txt")}")

    // Larger than a pipe or socket buffer in both directions.
    let large = readFileSync("large.txt")
    writeFileSync("copy.txt", large)
    mutable calls = 0
    for each i from 0 to 300 {
        if sha256("abc") contains "ba7816bf" {
            calls = calls + 1
        }
    }
    print("calls {calls}")
}
"#,
    );
    let large = "0123456789abcdef".repeat(65_536);
    fs::write(dir.join("large.txt"), &large).unwrap();
    let exe = compile_windows(&dir, "batteries", &[]);
    let unix = clarity_bin().to_str().unwrap().to_string();
    let drive = format!("Z:{}", unix.replace('/', "\\"));
    for (variable, path) in [
        ("CLARITY_RT_BIN", &unix),
        ("CLARITY_RT_BIN", &drive),
        ("CLARITY_BIN", &unix),
        ("CLARITY_BIN", &drive),
    ] {
        let Some(mut run) = wine(&exe) else { return };
        let _ = fs::remove_file(dir.join("copy.txt"));
        let out = run
            .env_remove("CLARITY_RT_BIN")
            .env_remove("CLARITY_BIN")
            .env(variable, path)
            .output()
            .expect("run wine");
        assert_eq!(
            assert_ok_stdout(&out, &format!("{variable}={path}")),
            "windows\n\
             ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad\n\
             clarity on wine\n\
             rejected\n\
             from wine true false\n\
             calls 300\n"
        );
        assert!(fs::read_to_string(dir.join("copy.txt")).unwrap() == large);
    }

    let out = wine(&exe)
        .unwrap()
        .env("CLARITY_RT_BIN", "/nonexistent/clarity")
        .output()
        .expect("run wine");
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    assert_eq!(
        String::from_utf8_lossy(&out.stderr),
        "clarity: native stdlib runtime unavailable (set CLARITY_RT_BIN)\n"
    );
    let _ = fs::remove_dir_all(&dir);
}

/// On Windows the runtime is `clarity.exe`, which inherits anonymous pipes.
/// A small Windows process stands in for it and answers one `sha256` request.
#[cfg(target_os = "linux")]
#[test]
fn wine_live_host_pipes_between_windows_processes() {
    let dir = temp_dir("wine-pipes");
    let runtime = |status: u8| {
        format!(
            r#"
from c "kernel32.dll" {{
    function GetStdHandle(id: Integer) returns Integer
    function ReadFile(file: Integer, buf: Integer, size: Integer, count: Integer, overlapped: Integer) returns Integer
    function WriteFile(file: Integer, buf: Integer, size: Integer, count: Integer, overlapped: Integer) returns Integer
}}
from c "msvcrt.dll" {{
    function calloc(count: Integer, size: Integer) returns Integer
    function sprintf(buf: Integer, fmt: Text, ...) returns Integer
}}

function main() {{
    let request = calloc(1, 64)
    let count = calloc(1, 8)
    mutable got = 0
    while got < 36 {{
        let ok = ReadFile(GetStdHandle(-10), request + got, 36 - got, count, 0)
        got = got + c_read_i64(count)
    }}
    let response = calloc(1, 64)
    c_write_u8(response, {status})
    let size = sprintf(response + 5, "%s|%s", c_read_cstr(request + 20), c_read_cstr(request + 33))
    c_write_u8(response + 1, size)
    let sent = WriteFile(GetStdHandle(-11), response, size + 5, count, 0)
}}
"#
        )
    };
    let app = r#"
from "clarity:data" use { sha256 }
function main() { print(sha256("abc")) }
"#;
    for (status, code, stdout, stderr) in [
        (0, 0, "sha256\u{4}\u{1}\u{4}\u{3}|abc\n", ""),
        (1, 1, "", "sha256\u{4}\u{1}\u{4}\u{3}|abc\n"),
    ] {
        // CreateProcess finds clarity.exe next to the application.
        write_project(&dir, "runtime", &runtime(status));
        compile_windows(&dir, "clarity", &[]);
        write_project(&dir, "app", app);
        let exe = compile_windows(&dir, "app", &[]);
        let Some(mut run) = wine(&exe) else { return };
        let out = run
            .env_remove("CLARITY_RT_BIN")
            .env_remove("CLARITY_BIN")
            .output()
            .expect("run wine");
        assert_eq!(out.status.code(), Some(code), "{out:?}");
        assert_eq!(String::from_utf8_lossy(&out.stdout), stdout);
        assert_eq!(String::from_utf8_lossy(&out.stderr), stderr);
    }
    let _ = fs::remove_dir_all(&dir);
}

/// `qemu-aarch64` user-mode emulator on PATH. The emulator inside the ARM64
/// backend unit tests covers machines without it, and covers macOS.
#[cfg(target_os = "linux")]
fn qemu_aarch64(elf: &Path) -> Option<Command> {
    let installed = Command::new("qemu-aarch64")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    if !installed {
        eprintln!("skipping live ARM64 check: qemu-aarch64 is not installed");
        return None;
    }
    let mut c = Command::new("qemu-aarch64");
    c.arg(elf);
    Some(c)
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn integer_main_exit_status_matches_on_every_target() {
    let node = Command::new("node")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    for (name, body, status, x64_size, arm64_size) in [
        (
            "status",
            "function main() returns Integer { return 42 }\n",
            42,
            152,
            168,
        ),
        ("nothing", "function main() {\n}\n", 0, 152, 160),
    ] {
        let dir = temp_dir(name);
        write_project(&dir, name, body);
        let [x64, arm64, macos] = ["x64", "arm64", "macos"].map(|f| dir.join(f));
        let compiled = run_clarity(
            &[
                "compile",
                ".",
                "--skip-verify",
                "--out",
                x64.to_str().unwrap(),
                "--emit-arm64-elf",
                arm64.to_str().unwrap(),
                "--emit-macos-arm64",
                macos.to_str().unwrap(),
            ],
            &dir,
        );
        assert_ok_stdout(&compiled, "compile exit status program");
        let size = |path: &Path| fs::metadata(path).unwrap().len();
        assert_eq!(size(&x64), x64_size, "{name}: x86_64 ELF64");
        assert_eq!(size(&arm64), arm64_size, "{name}: ARM64 ELF64");
        assert_eq!(size(&macos), 16_628, "{name}: Mach-O");
        let exe = compile_windows(&dir, name, &["--skip-verify"]);
        assert_eq!(size(&exe), 1536, "{name}: PE32+");

        let mut runs = vec![
            ("interpreter", run_clarity(&["run", "."], &dir)),
            (
                "run --target native",
                run_clarity(&["run", ".", "--target", "native"], &dir),
            ),
            ("x86_64 ELF64", Command::new(&x64).output().unwrap()),
        ];
        if node {
            runs.push((
                "run --target wasm",
                run_clarity(&["run", ".", "--target", "wasm"], &dir),
            ));
        }
        if let Some(mut wine) = wine(&exe) {
            runs.push(("Wine", wine.output().unwrap()));
        }
        if let Some(mut qemu) = qemu_aarch64(&arm64) {
            runs.push(("ARM64 ELF64", qemu.output().unwrap()));
        }
        for (target, out) in runs {
            assert_eq!(
                out.status.code(),
                Some(status),
                "{name} on {target}: {out:?}"
            );
        }
        let _ = fs::remove_dir_all(&dir);
    }
}

#[cfg(target_os = "linux")]
#[test]
fn wine_live_http_server_answers_one_request() {
    use std::io::{Read, Write};
    use std::net::{TcpListener, TcpStream};
    use std::process::Stdio;
    use std::time::{Duration, Instant};

    // The certificate stays off so that both programs show the bare import table.
    let dir = temp_dir("wine-http");
    let reservation = TcpListener::bind(("127.0.0.1", 0)).unwrap();
    let address = reservation.local_addr().unwrap();
    let port = address.port();
    let imports_winsock = |exe: &Path| contains_bytes(&fs::read(exe).unwrap(), b"WS2_32.dll");

    write_project(&dir, "bare", "function main() {\n}\n");
    let bare = compile_windows(&dir, "bare", &["--skip-verify"]);
    assert!(!imports_winsock(&bare));

    write_project(
        &dir,
        "server",
        &format!(
            "function main() {{\n    print(serveHttpOnce({port}, \"hello-from-pe-http\"))\n}}\n"
        ),
    );
    let exe = compile_windows(&dir, "server", &["--skip-verify"]);
    assert!(imports_winsock(&exe));

    // The port is still taken: the server reports -1 and does not trap.
    let Some(mut busy) = wine(&exe) else { return };
    let busy = busy.output().expect("run wine");
    assert_eq!(assert_ok_stdout(&busy, "busy port under Wine"), "-1\n");

    drop(reservation);
    let mut server = wine(&exe)
        .unwrap()
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn wine");
    let deadline = Instant::now() + Duration::from_secs(60);
    let mut client = loop {
        match TcpStream::connect(address) {
            Ok(client) => break client,
            Err(error) => {
                if let Some(status) = server.try_wait().unwrap() {
                    panic!("server exited before accepting: {status}");
                }
                if Instant::now() > deadline {
                    let _ = server.kill();
                    panic!("server did not listen: {error}");
                }
                std::thread::sleep(Duration::from_millis(20));
            }
        }
    };
    client
        .set_read_timeout(Some(Duration::from_secs(30)))
        .unwrap();
    client
        .write_all(b"GET / HTTP/1.1\r\nHost: localhost\r\n\r\n")
        .unwrap();
    let mut response = String::new();
    let read = client.read_to_string(&mut response);
    if read.is_err() {
        let _ = server.kill();
    }
    read.expect("read response");
    assert_eq!(
        response,
        "HTTP/1.1 200 OK\r\nContent-Length: 18\r\nConnection: close\r\n\r\nhello-from-pe-http"
    );
    let out = server.wait_with_output().unwrap();
    assert_eq!(
        assert_ok_stdout(&out, "HTTP server under Wine"),
        format!("{}\n", response.len())
    );
    let _ = fs::remove_dir_all(&dir);
}
