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
    let dir = std::env::temp_dir().join(format!(
        "clarity-sysffi-{prefix}-{}-{n}",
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

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn linux_x86_64_live_c_structs_and_callbacks_and_glibc_qsort() {
    let dir = temp_dir("linux-x64");
    let c_src = r#"
#include <stdint.h>
#include <stdbool.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>

typedef struct { int64_t x; int64_t y; } Point;
typedef struct { double x; double y; } Vec2;
typedef struct { bool ok; double val; } PairMixed;
typedef struct { double val; bool ok; } PairMixedRev;
typedef struct { double x; double y; double z; } Vec3;
typedef struct { double x; double y; double w; double h; } Rect;
typedef struct { bool active; int64_t id; const char* label; } Flagged;
typedef struct { Point origin; double scale; } Nested;

Point add_points(Point a, Point b) {
    Point r = { a.x + b.x, a.y + b.y };
    return r;
}

Vec2 scale_vec2(Vec2 v, double k) {
    Vec2 r = { v.x * k, v.y * k };
    return r;
}

PairMixed flip_mixed(PairMixed m) {
    PairMixed r = { !m.ok, m.val + 10.5 };
    return r;
}

PairMixedRev flip_mixed_rev(PairMixedRev m) {
    PairMixedRev r = { m.val * 2.0, !m.ok };
    return r;
}

Vec3 add_vec3(Vec3 a, Vec3 b) {
    Vec3 r = { a.x + b.x, a.y + b.y, a.z + b.z };
    return r;
}

Rect grow_rect(Rect r, double delta) {
    Rect out = { r.x - delta, r.y - delta, r.w + 2.0 * delta, r.h + 2.0 * delta };
    return out;
}

Flagged transform_flagged(Flagged f, int64_t bonus) {
    static char buf[128];
    snprintf(buf, sizeof(buf), "%s:%lld", f.label ? f.label : "null", (long long)(f.id + bonus));
    Flagged out = { !f.active, f.id + bonus, buf };
    return out;
}

Nested shift_nested(Nested n, int64_t dx, int64_t dy) {
    Nested out = { { n.origin.x + dx, n.origin.y + dy }, n.scale * 3.0 };
    return out;
}

int64_t apply_i64_cb(int64_t a, int64_t b, int64_t (*cb)(int64_t, int64_t)) {
    return cb(a, b);
}

Point map_point_cb(Point p, Point (*cb)(Point)) {
    return cb(p);
}

Vec3 map_vec3_cb(Vec3 v, Vec3 (*cb)(Vec3)) {
    return cb(v);
}

int64_t call_alloc_cb_many(int64_t n, const char* (*cb)(int64_t)) {
    int64_t total_len = 0;
    for (int64_t i = 0; i < n; i++) {
        const char* s = cb(i);
        total_len += (int64_t)strlen(s);
    }
    return total_len;
}

static int64_t g_arr[6] = { 42, -7, 100, 3, 19, -20 };

void* get_sort_array(void) {
    return (void*)g_arr;
}

int64_t read_i64_ptr(const void* p) {
    return *(const int64_t*)p;
}

int64_t read_sort_elem(int64_t idx) {
    return g_arr[idx];
}

void run_qsort_i64(void* base, int64_t count, int (*cmp)(const void*, const void*)) {
    qsort(base, (size_t)count, sizeof(int64_t), cmp);
}
"#;
    let c_path = dir.join("sys_test.c");
    let so_path = dir.join("libclarity_sys_test.so");
    fs::write(&c_path, c_src).expect("write C test source");

    let cc_out = Command::new("cc")
        .args(["-O2", "-shared", "-fPIC", "-o"])
        .arg(&so_path)
        .arg(&c_path)
        .output()
        .expect("invoke cc");
    assert_ok_stdout(&cc_out, "compile libclarity_sys_test.so");

    let so_str = so_path.to_string_lossy().replace('\\', "/");
    let main_clarity = format!(
        r#"
from c "{so_str}" {{
    record Point {{ x: Integer, y: Integer }}
    record Vec2 {{ x: Float, y: Float }}
    record PairMixed {{ ok: Boolean, val: Float }}
    record PairMixedRev {{ val: Float, ok: Boolean }}
    record Vec3 {{ x: Float, y: Float, z: Float }}
    record Rect {{ x: Float, y: Float, w: Float, h: Float }}
    record Flagged {{ active: Boolean, id: Integer, label: Text }}
    record Nested {{ origin: Point, scale: Float }}

    function add_points(a: Point, b: Point) returns Point
    function scale_vec2(v: Vec2, k: Float) returns Vec2
    function flip_mixed(m: PairMixed) returns PairMixed
    function flip_mixed_rev(m: PairMixedRev) returns PairMixedRev
    function add_vec3(a: Vec3, b: Vec3) returns Vec3
    function grow_rect(r: Rect, delta: Float) returns Rect
    function transform_flagged(f: Flagged, bonus: Integer) returns Flagged
    function shift_nested(n: Nested, dx: Integer, dy: Integer) returns Nested
    function apply_i64_cb(a: Integer, b: Integer, cb: function(Integer, Integer) returns Integer) returns Integer
    function map_point_cb(p: Point, cb: function(Point) returns Point) returns Point
    function map_vec3_cb(v: Vec3, cb: function(Vec3) returns Vec3) returns Vec3
    function call_alloc_cb_many(n: Integer, cb: function(Integer) returns Text) returns Integer
    function get_sort_array() returns Integer
    function read_i64_ptr(p: Integer) returns Integer
    function read_sort_elem(idx: Integer) returns Integer
    function run_qsort_i64(base: Integer, count: Integer, cmp: function(Integer, Integer) returns Integer) returns Nothing
}}

from c "libc.so.6" {{
    function calloc(nmemb: Integer, size: Integer) returns Integer
    function memcpy(dst: Integer, src: Text, n: Integer) returns Integer
    function memcmp(a: Integer, b: Integer, n: Integer) returns Integer
    function strcmp(a: Integer, b: Text) returns Integer
    function qsort(base: Integer, nmemb: Integer, size: Integer, cmp: function(Integer, Integer) returns Integer) returns Nothing
    function free(p: Integer) returns Nothing
}}

function mul_add(a: Integer, b: Integer) returns Integer {{
    return a * 10 + b
}}

function rotate_point(p: Point) returns Point {{
    return Point {{ x: 0 - p.y, y: p.x }}
}}

function scale_vec3_cb(v: Vec3) returns Vec3 {{
    return Vec3 {{ x: v.x * 2.0, y: v.y * 3.0, z: v.z * 4.0 }}
}}

function make_label(i: Integer) returns Text {{
    return "item-" + to_text(i)
}}

pure function sign_diff(a: Integer, b: Integer) returns Integer
    ensure result >= -1 and result <= 1
{{
    if a < b {{
        return -1
    }}
    if a > b {{
        return 1
    }}
    return 0
}}

function cmp_i64_asc(a: Integer, b: Integer) returns Integer {{
    return sign_diff(read_i64_ptr(a), read_i64_ptr(b))
}}

function cmp_byte_desc(a: Integer, b: Integer) returns Integer {{
    return 0 - memcmp(a, b, 1)
}}

function main() returns Nothing {{
    let p = add_points(Point {{ x: 10, y: 20 }}, Point {{ x: 5, y: -3 }})
    print("point:" + to_text(p.x) + "," + to_text(p.y))

    let v2 = scale_vec2(Vec2 {{ x: 1.5, y: -2.0 }}, 4.0)
    print("vec2:" + to_text(v2.x) + "," + to_text(v2.y))

    let m1 = flip_mixed(PairMixed {{ ok: true, val: 2.0 }})
    print("mix1:" + to_text(m1.ok) + "," + to_text(m1.val))

    let m2 = flip_mixed_rev(PairMixedRev {{ val: 3.5, ok: false }})
    print("mix2:" + to_text(m2.val) + "," + to_text(m2.ok))

    let v3 = add_vec3(Vec3 {{ x: 1.0, y: 2.0, z: 3.0 }}, Vec3 {{ x: 4.5, y: 5.5, z: 6.5 }})
    print("vec3:" + to_text(v3.x) + "," + to_text(v3.y) + "," + to_text(v3.z))

    let rc = grow_rect(Rect {{ x: 10.0, y: 20.0, w: 30.0, h: 40.0 }}, 2.5)
    print("rect:" + to_text(rc.x) + "," + to_text(rc.y) + "," + to_text(rc.w) + "," + to_text(rc.h))

    let fl = transform_flagged(Flagged {{ active: true, id: 7, label: "clarity" }}, 35)
    print("flag:" + to_text(fl.active) + "," + to_text(fl.id) + "," + fl.label)

    let ns = shift_nested(Nested {{ origin: Point {{ x: 3, y: 4 }}, scale: 2.0 }}, 7, 6)
    print("nest:" + to_text(ns.origin.x) + "," + to_text(ns.origin.y) + "," + to_text(ns.scale))

    let r1 = apply_i64_cb(7, 5, mul_add)
    let r2 = apply_i64_cb(7, 5, (a, b) => a + b * 3)
    print("cb_i64:" + to_text(r1) + "," + to_text(r2))

    let rp = map_point_cb(Point {{ x: 3, y: 9 }}, rotate_point)
    print("cb_pt:" + to_text(rp.x) + "," + to_text(rp.y))

    let rv3 = map_vec3_cb(Vec3 {{ x: 1.5, y: 2.0, z: 2.5 }}, scale_vec3_cb)
    print("cb_v3:" + to_text(rv3.x) + "," + to_text(rv3.y) + "," + to_text(rv3.z))

    let alloc_sum = call_alloc_cb_many(25, make_label)
    print("cb_alloc:" + to_text(alloc_sum))

    // Real glibc qsort sorting int64_t array via Clarity comparator callback
    let arr = get_sort_array()
    run_qsort_i64(arr, 6, cmp_i64_asc)
    print("qsort_i64:" + to_text(read_sort_elem(0)) + "," + to_text(read_sort_elem(1)) + "," + to_text(read_sort_elem(2)) + "," + to_text(read_sort_elem(3)) + "," + to_text(read_sort_elem(4)) + "," + to_text(read_sort_elem(5)))

    // Real glibc libc.so.6 qsort directly (re-entrant Clarity callback calling libc memcmp!)
    let buf = calloc(1, 8)
    let _ = memcpy(buf, "clarity", 7)
    qsort(buf, 7, 1, cmp_byte_desc)
    let check_eq = strcmp(buf, "ytrlica")
    free(buf)
    print("qsort_libc_eq:" + to_text(check_eq))
}}
"#
    );
    write_project(&dir, "sysffi_x64", &main_clarity);

    let bin_path = dir.join("sysffi_x64_bin");
    let compile_out = Command::new(clarity_bin())
        .args(["compile", ".", "-o"])
        .arg(&bin_path)
        .current_dir(&dir)
        .output()
        .expect("run clarity compile");
    let compile_stdout = assert_ok_stdout(&compile_out, "clarity compile (C structs + callbacks)");
    assert!(
        compile_stdout.contains("3 contract(s) proved"),
        "expected dvc4 contract proof in compile output:\n{compile_stdout}"
    );

    let inspect_out = Command::new(clarity_bin())
        .args(["inspect"])
        .arg(&bin_path)
        .output()
        .expect("run clarity inspect");
    let inspect_stdout = assert_ok_stdout(&inspect_out, "clarity inspect x86_64 ELF64");
    assert!(
        inspect_stdout.contains("AUTHENTIC (BLAKE3 Merkle root verified)"),
        "unexpected inspect output:\n{inspect_stdout}"
    );

    let run_out = Command::new(&bin_path)
        .output()
        .expect("execute native ELF64 binary");
    let stdout = assert_ok_stdout(
        &run_out,
        "execute native Linux x86_64 C structs + callbacks",
    );
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(
        lines,
        vec![
            "point:15,17",
            "vec2:6,-8",
            "mix1:false,12.5",
            "mix2:7,true",
            "vec3:5.5,7.5,9.5",
            "rect:7.5,17.5,35,45",
            "flag:false,42,clarity:42",
            "nest:10,10,6",
            "cb_i64:75,22",
            "cb_pt:-9,3",
            "cb_v3:3,6,10",
            "cb_alloc:165",
            "qsort_i64:-20,-7,3,19,42,100",
            "qsort_libc_eq:0",
        ],
        "unexpected stdout:\n{stdout}"
    );
}

#[test]
fn wasm_live_c_structs_and_indirect_table_callbacks() {
    let node_ok = Command::new("node")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    if !node_ok {
        return;
    }

    let dir = temp_dir("wasm-sysffi");
    let main_clarity = r#"
from c "sysmod" {
    record Point { x: Integer, y: Integer }
    record Vec3 { x: Float, y: Float, z: Float }
    record Flagged { active: Boolean, id: Integer, label: Text }
    record Nested { origin: Point, scale: Float }

    function add_points(a: Point, b: Point) returns Point
    function add_vec3(a: Vec3, b: Vec3) returns Vec3
    function transform_flagged(f: Flagged, bonus: Integer) returns Flagged
    function shift_nested(n: Nested, dx: Integer, dy: Integer) returns Nested
    function apply_i64_cb(a: Integer, b: Integer, cb: function(Integer, Integer) returns Integer) returns Integer
    function map_point_cb(p: Point, cb: function(Point) returns Point) returns Point
    function call_alloc_cb_many(n: Integer, cb: function(Integer) returns Text) returns Integer
}

function mul_add(a: Integer, b: Integer) returns Integer {
    return a * 10 + b
}

function rotate_point(p: Point) returns Point {
    return Point { x: 0 - p.y, y: p.x }
}

function make_label(i: Integer) returns Text {
    return "item-" + to_text(i)
}

function main() returns Nothing {
    let p = add_points(Point { x: 10, y: 20 }, Point { x: 5, y: -3 })
    print("point:" + to_text(p.x) + "," + to_text(p.y))

    let v = add_vec3(Vec3 { x: 1.0, y: 2.0, z: 3.0 }, Vec3 { x: 4.5, y: 5.5, z: 6.5 })
    print("vec3:" + to_text(v.x) + "," + to_text(v.y) + "," + to_text(v.z))

    let fl = transform_flagged(Flagged { active: true, id: 7, label: "clarity" }, 35)
    print("flag:" + to_text(fl.active) + "," + to_text(fl.id) + "," + fl.label)

    let ns = shift_nested(Nested { origin: Point { x: 3, y: 4 }, scale: 2.0 }, 7, 6)
    print("nest:" + to_text(ns.origin.x) + "," + to_text(ns.origin.y) + "," + to_text(ns.scale))

    let r1 = apply_i64_cb(7, 5, mul_add)
    let r2 = apply_i64_cb(7, 5, (a, b) => a + b * 3)
    print("cb_i64:" + to_text(r1) + "," + to_text(r2))

    let rp = map_point_cb(Point { x: 3, y: 9 }, rotate_point)
    print("cb_pt:" + to_text(rp.x) + "," + to_text(rp.y))

    let alloc_sum = call_alloc_cb_many(25, make_label)
    print("cb_alloc:" + to_text(alloc_sum))
}
"#;
    write_project(&dir, "sysffi_wasm", main_clarity);

    let wasm_path = dir.join("sysffi.wasm");
    let comp = Command::new(clarity_bin())
        .args(["compile", ".", "--emit-wasm"])
        .arg(&wasm_path)
        .current_dir(&dir)
        .output()
        .expect("compile wasm");
    assert_ok_stdout(&comp, "compile wasm C structs + callbacks");

    let runner_js = r#"
const fs = require('node:fs');
const assert = require('node:assert/strict');
const wasmBytes = fs.readFileSync(process.argv[2]);
let e;
const buf = () => Buffer.from(e.memory.buffer);
const dv = () => new DataView(e.memory.buffer);
function readClarityStr(ptr) {
  const len = Number(dv().getBigUint64(ptr, true));
  return Buffer.from(e.memory.buffer, ptr + 8, len).toString('utf8');
}
function readCstr(ptr) {
  const b = buf();
  let end = ptr;
  while (b[end] !== 0) end++;
  return b.subarray(ptr, end).toString('utf8');
}
function writeCstr(str) {
  const bytes = Buffer.from(str, 'utf8');
  const ptr = e.clarity_alloc(bytes.length + 1);
  bytes.copy(buf(), ptr);
  buf()[ptr + bytes.length] = 0;
  return ptr;
}
const imports = {
  env: {
    print_str(ptr, len) {
      process.stdout.write(Buffer.from(e.memory.buffer, ptr, len).toString('utf8') + '\n');
    }
  },
  sysmod: {
    add_points(sret, pa, pb) {
      const v = dv();
      const x = v.getBigInt64(pa, true) + v.getBigInt64(pb, true);
      const y = v.getBigInt64(pa + 8, true) + v.getBigInt64(pb + 8, true);
      v.setBigInt64(sret, x, true);
      v.setBigInt64(sret + 8, y, true);
    },
    add_vec3(sret, pa, pb) {
      const v = dv();
      for (let i = 0; i < 3; i++) {
        v.setFloat64(sret + i * 8, v.getFloat64(pa + i * 8, true) + v.getFloat64(pb + i * 8, true), true);
      }
    },
    transform_flagged(sret, pf, bonus) {
      // wasm32 layout: active @ 0 (1B), id @ 8 (8B), label @ 16 (4B), size 24
      const v = dv();
      const active = v.getUint8(pf) !== 0;
      const id = v.getBigInt64(pf + 8, true);
      const labelPtr = v.getUint32(pf + 16, true);
      const label = readCstr(labelPtr);
      const newId = id + bonus;
      const outLabelPtr = writeCstr(`${label}:${newId}`);
      const v2 = dv();
      v2.setUint8(sret, active ? 0 : 1);
      v2.setBigInt64(sret + 8, newId, true);
      v2.setUint32(sret + 16, outLabelPtr, true);
    },
    shift_nested(sret, pn, dx, dy) {
      const v = dv();
      v.setBigInt64(sret, v.getBigInt64(pn, true) + dx, true);
      v.setBigInt64(sret + 8, v.getBigInt64(pn + 8, true) + dy, true);
      v.setFloat64(sret + 16, v.getFloat64(pn + 16, true) * 3.0, true);
    },
    apply_i64_cb(a, b, cbIdx) {
      assert.equal(e.__indirect_function_table.get(0), null);
      return e.__indirect_function_table.get(cbIdx)(a, b);
    },
    map_point_cb(sret, p, cbIdx) {
      e.__indirect_function_table.get(cbIdx)(sret, p);
    },
    call_alloc_cb_many(n, cbIdx) {
      let total = 0n;
      const fn = e.__indirect_function_table.get(cbIdx);
      for (let i = 0n; i < n; i++) {
        const cstrPtr = fn(i);
        total += BigInt(readCstr(cstrPtr).length);
      }
      return total;
    }
  }
};
WebAssembly.instantiate(wasmBytes, imports).then(({ instance }) => {
  e = instance.exports;
  assert.ok(e.__indirect_function_table, 'missing __indirect_function_table export');
  (e._start || e.main)();
});
"#;
    let runner_path = dir.join("runner.cjs");
    fs::write(&runner_path, runner_js).expect("write runner.cjs");
    let run_out = Command::new("node")
        .arg(&runner_path)
        .arg(&wasm_path)
        .output()
        .expect("run node");
    let stdout = assert_ok_stdout(&run_out, "execute live Node.js Wasm C structs + callbacks");
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(
        lines,
        vec![
            "point:15,17",
            "vec3:5.5,7.5,9.5",
            "flag:false,42,clarity:42",
            "nest:10,10,6",
            "cb_i64:75,22",
            "cb_pt:-9,3",
            "cb_alloc:165",
        ],
        "unexpected wasm stdout:\n{stdout}"
    );
}

#[test]
fn quad_platform_c_structs_and_callbacks_emission_and_proof_inspect() {
    let dir = temp_dir("quad-sysffi");
    let main_clarity = r#"
from c "libdemo.so" {
    record Point { x: Integer, y: Integer }
    record Vec3 { x: Float, y: Float, z: Float }
    record Rect { x: Float, y: Float, w: Float, h: Float }
    record Flagged { active: Boolean, id: Integer, label: Text }

    function add_points(a: Point, b: Point) returns Point
    function add_vec3(a: Vec3, b: Vec3) returns Vec3
    function grow_rect(r: Rect, d: Float) returns Rect
    function transform_flagged(f: Flagged, bonus: Integer) returns Flagged
    function apply_cb(a: Integer, b: Integer, cb: function(Integer, Integer) returns Integer) returns Integer
    function map_point_cb(p: Point, cb: function(Point) returns Point) returns Point
    function snprintf(buf: Integer, cap: Integer, fmt: Text, ...) returns Integer
}

pure function checked_add(a: Integer, b: Integer) returns Integer
    require a >= 0 and b >= 0
    ensure result >= a
{
    return a + b
}

function flip_pt(p: Point) returns Point {
    return Point { x: p.y, y: p.x }
}

function touch_mem(ptr: Integer) returns Text {
    c_write_i64(ptr, 42)
    let x = c_read_i64(ptr)
    c_write_f64(ptr + 8, 3.5)
    let y = c_read_f64(ptr + 8)
    c_write_u8(ptr + 16, 65)
    let b = c_read_u8(ptr + 16)
    let n = snprintf(ptr + 24, 64, "%lld:%.1f:%lld", x, y, b)
    let s = c_read_cstr(ptr + 24)
    return s + ":" + to_text(n)
}

function main() returns Nothing {
    let p = add_points(Point { x: 1, y: 2 }, Point { x: 3, y: 4 })
    let v = add_vec3(Vec3 { x: 1.0, y: 2.0, z: 3.0 }, Vec3 { x: 4.0, y: 5.0, z: 6.0 })
    let r = grow_rect(Rect { x: 0.0, y: 0.0, w: 10.0, h: 20.0 }, 1.0)
    let f = transform_flagged(Flagged { active: true, id: 1, label: "ok" }, 2)
    let c = apply_cb(3, 4, checked_add)
    let q = map_point_cb(p, flip_pt)
    let _ = touch_mem(0)
    print(to_text(q.x + f.id + c) + ":" + to_text(v.z + r.w))
}
"#;
    write_project(&dir, "quad_sysffi", main_clarity);

    let elf_x64 = dir.join("out_x64.elf");
    let elf_arm64 = dir.join("out_arm64.elf");
    let macho_arm64 = dir.join("out_macos.macho");
    let pe_x64 = dir.join("out_win.exe");
    let wasm = dir.join("out.wasm");

    let comp = Command::new(clarity_bin())
        .args([
            "compile",
            ".",
            "-o",
            elf_x64.to_str().unwrap(),
            "--emit-arm64-elf",
            elf_arm64.to_str().unwrap(),
            "--emit-macos-arm64",
            macho_arm64.to_str().unwrap(),
            "--emit-windows-exe",
            pe_x64.to_str().unwrap(),
            "--emit-wasm",
            wasm.to_str().unwrap(),
        ])
        .current_dir(&dir)
        .output()
        .expect("compile all 5 targets");
    assert_ok_stdout(
        &comp,
        "compile C structs + callbacks + variadic + cmem across all 5 targets",
    );

    // Verify magic headers and embedded proof certificates via `clarity inspect` on all 5 outputs!
    assert_eq!(&fs::read(&elf_x64).unwrap()[0..4], b"\x7fELF");
    assert_eq!(&fs::read(&elf_arm64).unwrap()[0..4], b"\x7fELF");
    assert_eq!(
        &fs::read(&macho_arm64).unwrap()[0..4],
        &0xFEEDFACFu32.to_le_bytes()
    );
    assert_eq!(&fs::read(&pe_x64).unwrap()[0..2], b"MZ");
    assert_eq!(&fs::read(&wasm).unwrap()[0..4], b"\x00asm");

    for (label, path) in [
        ("x86_64 ELF64", &elf_x64),
        ("ARM64 ELF64", &elf_arm64),
        ("macOS ARM64 Mach-O", &macho_arm64),
        ("Windows PE32+", &pe_x64),
        ("WebAssembly", &wasm),
    ] {
        let insp = Command::new(clarity_bin())
            .args(["inspect"])
            .arg(path)
            .output()
            .expect("clarity inspect");
        let out = assert_ok_stdout(&insp, &format!("clarity inspect {label}"));
        assert!(
            out.contains("AUTHENTIC (BLAKE3 Merkle root verified)")
                && out.contains("Contracts proved:       1"),
            "{label} inspect missing proof:\n{out}"
        );
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn linux_x86_64_pure_clarity_zero_c_file_variadic_and_cmem() {
    let dir = temp_dir("linux-x64-zero-c");
    let main_clarity = r#"
from c "libc.so.6" {
    function calloc(nmemb: Integer, size: Integer) returns Integer
    function qsort(base: Integer, nmemb: Integer, size: Integer, cmp: function(Integer, Integer) returns Integer) returns Nothing
    function snprintf(buf: Integer, cap: Integer, fmt: Text, ...) returns Integer
    function free(p: Integer) returns Nothing
}

pure function cmp_order(a: Integer, b: Integer) returns Integer
    ensure result >= -1 and result <= 1
{
    if a < b {
        return -1
    }
    if a > b {
        return 1
    }
    return 0
}

function cmp_i64(pa: Integer, pb: Integer) returns Integer {
    return cmp_order(c_read_i64(pa), c_read_i64(pb))
}

function main() returns Nothing {
    // 1. Allocate C heap buffer directly from libc, fill via c_write_i64, sort with qsort + proved comparator!
    let arr = calloc(5, 8)
    c_write_i64(arr + 0, 50)
    c_write_i64(arr + 8, -12)
    c_write_i64(arr + 16, 7)
    c_write_i64(arr + 24, 99)
    c_write_i64(arr + 32, 0)
    qsort(arr, 5, 8, cmp_i64)
    print("qsort:" + to_text(c_read_i64(arr)) + "," + to_text(c_read_i64(arr + 8)) + "," + to_text(c_read_i64(arr + 16)) + "," + to_text(c_read_i64(arr + 24)) + "," + to_text(c_read_i64(arr + 32)))
    free(arr)

    // 2. Float64 and U8 direct C memory intrinsics + c_read_cstr
    let mem = calloc(1, 64)
    c_write_f64(mem, 3.25)
    c_write_u8(mem + 8, 79)
    c_write_u8(mem + 9, 75)
    c_write_u8(mem + 10, 0)
    print("cmem:" + to_text(c_read_f64(mem)) + ":" + to_text(c_read_u8(mem + 8)) + ":" + c_read_cstr(mem + 8))
    free(mem)

    // 3. Variadic libc snprintf called twice with different arg lists (Text, Integer, Float, Boolean)
    let buf = calloc(1, 128)
    let n1 = snprintf(buf, 128, "%s:%lld:%.2f:%lld", "clarity", 42, 3.25, true)
    let s1 = c_read_cstr(buf)
    let n2 = snprintf(buf, 128, "sum=%lld", 100 + 23)
    let s2 = c_read_cstr(buf)
    free(buf)

    let has = s1 contains "clarity:42"
    let no = s1 contains "missing"
    let empty_n = s1 contains ""
    let end_n = s1 contains "3.25:1"
    let too_long = s2 contains "sum=123456789"
    print("var1:" + to_text(n1) + ":" + s1)
    print("var2:" + to_text(n2) + ":" + s2)
    print("contains:" + to_text(has) + ":" + to_text(no) + ":" + to_text(empty_n) + ":" + to_text(end_n) + ":" + to_text(too_long))
}
"#;
    write_project(&dir, "pure_libc_zero_c", main_clarity);

    let bin_path = dir.join("pure_libc_bin");
    let comp = Command::new(clarity_bin())
        .args(["compile", ".", "-o"])
        .arg(&bin_path)
        .current_dir(&dir)
        .output()
        .expect("compile pure libc binary");
    assert_ok_stdout(&comp, "compile pure-Clarity zero-C-file libc binary");

    let bin_bytes = fs::read(&bin_path).expect("read pure libc binary");
    assert!(
        !bin_bytes
            .windows(b"__native-rt".len())
            .any(|w| w == b"__native-rt"),
        "pure-Clarity binary using Text `contains` must NOT depend on __native-rt"
    );

    let run = Command::new(&bin_path)
        .env("PATH", "")
        .output()
        .expect("execute pure libc binary");
    let stdout = assert_ok_stdout(&run, "execute pure-Clarity zero-C-file libc binary");
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(
        lines,
        vec![
            "qsort:-12,0,7,50,99",
            "cmem:3.25:79:OK",
            "var1:17:clarity:42:3.25:1",
            "var2:7:sum=123",
            "contains:true:false:true:true:false",
        ],
        "unexpected pure-Clarity libc stdout:\n{stdout}"
    );

    let insp = Command::new(clarity_bin())
        .args(["inspect"])
        .arg(&bin_path)
        .output()
        .expect("inspect pure libc binary");
    let insp_out = assert_ok_stdout(&insp, "inspect pure libc binary");
    assert!(
        insp_out.contains("AUTHENTIC (BLAKE3 Merkle root verified)")
            && insp_out.contains("Contracts proved:       3"),
        "expected authentic proof:\n{insp_out}"
    );
}

#[test]
fn wasm_live_node_variadic_and_cmem() {
    let node_ok = Command::new("node")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    if !node_ok {
        return;
    }

    let dir = temp_dir("wasm-variadic-cmem");
    let main_clarity = r#"
from c "libdemo.so" {
    record Point { x: Integer, y: Integer }
    function alloc_buf(size: Integer) returns Integer
    function format_var(buf: Integer, cap: Integer, tag: Text, ...) returns Integer
}

function main() returns Nothing {
    let buf = alloc_buf(128)
    c_write_i64(buf, -9876543210)
    c_write_f64(buf + 8, 6.25)
    c_write_u8(buf + 16, 72)
    c_write_u8(buf + 17, 105)
    c_write_u8(buf + 18, 0)
    print("cmem:" + to_text(c_read_i64(buf)) + ":" + to_text(c_read_f64(buf + 8)) + ":" + to_text(c_read_u8(buf + 16)) + ":" + c_read_cstr(buf + 16))

    let out = alloc_buf(128)
    let n1 = format_var(out, 128, "mix", 42, "hello", 3.5, true)
    let s1 = c_read_cstr(out)
    let n2 = format_var(out, 128, "pt", Point { x: 7, y: -3 })
    let s2 = c_read_cstr(out)
    let c1 = s1 contains "hello:3.5"
    let c2 = s1 contains "nope"
    let c3 = s1 contains ""
    let c4 = s2 contains "7,-3"
    let c5 = s2 contains "pt:7,-3-extra"
    print("var1:" + to_text(n1) + ":" + s1)
    print("var2:" + to_text(n2) + ":" + s2)
    print("contains:" + to_text(c1) + ":" + to_text(c2) + ":" + to_text(c3) + ":" + to_text(c4) + ":" + to_text(c5))
}
"#;
    write_project(&dir, "wasm_variadic_cmem", main_clarity);

    let wasm_path = dir.join("wasm_variadic_cmem.wasm");
    let comp = Command::new(clarity_bin())
        .args(["compile", ".", "--emit-wasm"])
        .arg(&wasm_path)
        .current_dir(&dir)
        .output()
        .expect("compile wasm variadic");
    assert_ok_stdout(&comp, "compile wasm variadic + cmem");

    let runner_js = r#"
const fs = require('fs');
const assert = require('assert');
const wasmBytes = fs.readFileSync(process.argv[2]);
const mod = new WebAssembly.Module(wasmBytes);
const formatImports = WebAssembly.Module.imports(mod).filter(i => i.name === 'format_var');
assert.equal(formatImports.length, 1, 'variadic format_var must be deduplicated to ONE import');

let e;
function mem() { return new Uint8Array(e.memory.buffer); }
function dv() { return new DataView(e.memory.buffer); }
function readCstr(ptr) {
  const m = mem();
  let end = ptr;
  while (m[end] !== 0) end++;
  return Buffer.from(m.subarray(ptr, end)).toString('utf8');
}
function writeCstrAt(ptr, s) {
  const bytes = Buffer.from(s + '\0', 'utf8');
  mem().set(bytes, ptr);
  return bytes.length - 1;
}

const imports = {
  env: {
    print_str(ptr, len) {
      process.stdout.write(Buffer.from(mem().subarray(ptr, ptr + len)).toString('utf8') + '\n');
    }
  },
  'libdemo.so': {
    alloc_buf(size) {
      return BigInt(e.clarity_alloc(Number(size)));
    },
    format_var(buf, cap, tagPtr, vaPtr) {
      const tag = readCstr(tagPtr);
      const v = dv();
      let msg;
      if (tag === 'mix') {
        // wasm32 packed va_list: i64@0, cstr(u32)@8, f64@16 (aligned to 8), promoted bool(i64)@24
        const n = v.getBigInt64(vaPtr + 0, true);
        const sp = v.getUint32(vaPtr + 8, true);
        const s = readCstr(sp);
        const f = v.getFloat64(vaPtr + 16, true);
        const b = v.getBigInt64(vaPtr + 24, true);
        msg = `${tag}:${n}:${s}:${f}:${b}`;
      } else if (tag === 'pt') {
        // Point { x: i64@0, y: i64@8 }
        const x = v.getBigInt64(vaPtr + 0, true);
        const y = v.getBigInt64(vaPtr + 8, true);
        msg = `${tag}:${x},${y}`;
      } else {
        throw new Error('unexpected tag ' + tag);
      }
      assert.ok(msg.length < Number(cap));
      return BigInt(writeCstrAt(Number(buf), msg));
    }
  }
};
WebAssembly.instantiate(mod, imports).then((instance) => {
  e = instance.exports;
  (e._start || e.main)();
});
"#;
    let runner_path = dir.join("runner.cjs");
    fs::write(&runner_path, runner_js).expect("write runner.cjs");
    let run_out = Command::new("node")
        .arg(&runner_path)
        .arg(&wasm_path)
        .output()
        .expect("run node");
    let stdout = assert_ok_stdout(&run_out, "execute live Node.js Wasm variadic + cmem");
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(
        lines,
        vec![
            "cmem:-9876543210:6.25:72:Hi",
            "var1:18:mix:42:hello:3.5:1",
            "var2:7:pt:7,-3",
            "contains:true:false:true:true:false",
        ],
        "unexpected wasm variadic stdout:\n{stdout}"
    );
}

#[cfg(target_os = "linux")]
fn compile_windows(dir: &Path, name: &str) -> PathBuf {
    let exe = dir.join(format!("{name}.exe"));
    let out = Command::new(clarity_bin())
        .args(["compile", ".", "--emit-windows-exe"])
        .arg(&exe)
        .current_dir(dir)
        .output()
        .expect("compile Windows executable");
    assert_ok_stdout(&out, "compile Windows executable");
    exe
}

#[cfg(target_os = "linux")]
#[test]
fn wine_live_msvcrt_memory_qsort_callback_and_variadic() {
    let dir = temp_dir("wine-msvcrt");
    write_project(
        &dir,
        "wine_msvcrt",
        r#"
from c "msvcrt.dll" {
    function calloc(count: Integer, size: Integer) returns Integer
    function free(p: Integer) returns Nothing
    function qsort(base: Integer, count: Integer, size: Integer, cmp: function(Integer, Integer) returns Integer) returns Nothing
    function _snprintf(buf: Integer, cap: Integer, fmt: Text, ...) returns Integer
    function sprintf(buf: Integer, fmt: Text, ...) returns Integer
}

pure function cmp_order(a: Integer, b: Integer) returns Integer
    ensure result >= -1 and result <= 1
{
    if a < b {
        return -1
    }
    if a > b {
        return 1
    }
    return 0
}

function cmp(a: Integer, b: Integer) returns Integer {
    return cmp_order(c_read_i64(a), c_read_i64(b))
}

function main() returns Nothing {
    let arr = calloc(6, 8)
    c_write_i64(arr, 50)
    c_write_i64(arr + 8, -12)
    c_write_i64(arr + 16, 7)
    c_write_i64(arr + 24, 9999999999)
    c_write_i64(arr + 32, 0)
    c_write_i64(arr + 40, -9999999999)
    qsort(arr, 6, 8, cmp)
    for each i from 0 to 6 {
        print(c_read_i64(arr + i * 8))
    }
    free(arr)

    let mem = calloc(1, 256)
    c_write_f64(mem, -3.25)
    c_write_u8(mem + 8, 79)
    c_write_u8(mem + 9, 75)
    print("mem {c_read_f64(mem)} {c_read_u8(mem + 8)} {c_read_u8(mem + 10)} {c_read_cstr(mem + 8)}")

    let mixed = _snprintf(mem, 256, "%s:%I64d:%.2f:%d", "clarity", 42, 3.25, true)
    print("{mixed} {c_read_cstr(mem)}")
    let leading = _snprintf(mem, 256, "%.3f:%s:%.1f:%I64d", 2.125, "x", -7.5, 9999999999)
    print("{leading} {c_read_cstr(mem)}")
    let registers = sprintf(mem, "%.3f:%.4f:%.1f", 2.125, 6.0625, 0.5)
    print("{registers} {c_read_cstr(mem)}")
    free(mem)
}
"#,
    );
    let exe = compile_windows(&dir, "msvcrt");
    let Some(mut run) = wine(&exe) else { return };
    let stdout = assert_ok_stdout(&run.output().expect("run wine"), "msvcrt under Wine");
    assert_eq!(
        stdout,
        "-9999999999\n-12\n0\n7\n50\n9999999999\n\
         mem -3.25 79 0 OK\n\
         17 clarity:42:3.25:1\n\
         23 2.125:x:-7.5:9999999999\n\
         16 2.125:6.0625:0.5\n"
    );
    let _ = fs::remove_dir_all(&dir);
}

/// First candidate that runs, from PATH and then from mise installs. A mise
/// shim without an active version exists on PATH but fails to run.
#[cfg(target_os = "linux")]
fn find_tool(name: &str, version_args: &[&str], install_dirs: &[&str]) -> Option<PathBuf> {
    let mut candidates = vec![PathBuf::from(name)];
    if let Some(home) = std::env::var_os("HOME") {
        let installs = Path::new(&home).join(".local/share/mise/installs");
        for pattern in install_dirs {
            let mut dirs = vec![installs.clone()];
            for part in pattern.split('/') {
                dirs = dirs
                    .iter()
                    .flat_map(|dir| match part {
                        "*" => fs::read_dir(dir)
                            .into_iter()
                            .flatten()
                            .flatten()
                            .map(|entry| entry.path())
                            .collect(),
                        _ => vec![dir.join(part)],
                    })
                    .collect();
            }
            dirs.sort();
            candidates.extend(dirs.into_iter().rev().map(|dir| dir.join(name)));
        }
    }
    candidates.into_iter().find(|tool| {
        Command::new(tool)
            .args(version_args)
            .output()
            .is_ok_and(|out| out.status.success())
    })
}

/// Build `demo.dll` in `dir` from freestanding C. False when a tool is missing.
#[cfg(target_os = "linux")]
fn build_windows_dll(dir: &Path, c_source: &str) -> bool {
    let clang = find_tool("clang", &["--version"], &["*/*/bin", "*/*/usr/bin"]);
    let lld = find_tool(
        "lld",
        &["-flavor", "link", "--version"],
        &["android-sdk/*/build-tools/*", "*/*/usr/bin"],
    );
    let (Some(clang), Some(lld)) = (clang, lld) else {
        eprintln!("skipping the Win64 DLL check: clang and lld are not available");
        return false;
    };
    let source = dir.join("demo.c");
    let object = dir.join("demo.obj");
    fs::write(&source, c_source).expect("write demo.c");
    let tool_ok = |out: std::io::Result<std::process::Output>, label: &str| {
        let _ = assert_ok_stdout(&out.expect(label), label);
    };
    tool_ok(
        Command::new(&clang)
            .args([
                "--target=x86_64-pc-windows-msvc",
                "-c",
                "-O2",
                "-ffreestanding",
            ])
            .args(["-fno-stack-protector", "-mno-stack-arg-probe", "-o"])
            .args([&object, &source])
            .output(),
        "compile demo.dll source",
    );
    tool_ok(
        Command::new(&lld)
            .args(["-flavor", "link", "/dll", "/noentry", "/nodefaultlib"])
            .arg(format!("/out:{}", dir.join("demo.dll").display()))
            .arg(&object)
            .output(),
        "link demo.dll",
    );
    true
}

#[cfg(target_os = "linux")]
#[test]
fn wine_live_win64_dll_structs_and_callbacks() {
    let dir = temp_dir("wine-dll");
    let exe = dir.join("structs.exe");
    if wine(&exe).is_none() {
        return;
    }
    let built = build_windows_dll(
        &dir,
        r#"
typedef long long i64;
typedef unsigned long long u64;
typedef struct { i64 v; } Small;
typedef struct { double v; } SmallF;
typedef struct { _Bool ok; } Flag;
typedef struct { i64 x, y; } Point;
typedef struct { Point origin; double scale; } Nested;
typedef struct { _Bool active; i64 id; const char *label; } Flagged;
#define EXPORT __declspec(dllexport)
int _fltused;

EXPORT Small small_add(Small a, Small b) { return (Small){a.v + b.v}; }
EXPORT SmallF small_scale(SmallF a, double k) { return (SmallF){a.v * k}; }
EXPORT Flag flag_not(Flag f) { return (Flag){!f.ok}; }
EXPORT Point point_add(Point a, Point b) {
    Point r = {a.x + b.x, a.y + b.y};
    a.x = b.y = -1; /* the callee owns the argument copies */
    return r;
}
/* sret shifts every argument by one slot. The last four use the stack. */
EXPORT Nested mix(double a, Point p, Small s, Nested n, i64 k, Flag f, double z) {
    return (Nested){{p.x + n.origin.x + s.v, p.y + n.origin.y + k + f.ok}, a + n.scale + z};
}
EXPORT Flagged relabel(Flagged f, const char *label) {
    return (Flagged){!f.active, f.id + 1, label};
}
EXPORT Point fold_points(Point p, i64 n, Point (*cb)(Point, double)) {
    for (i64 i = 0; i < n; i++) p = cb(p, (double)i);
    return p;
}
EXPORT Small five(Small (*cb)(Nested, Small, double, Flag, i64)) {
    return cb((Nested){{1, 2}, 0.5}, (Small){3}, 4.0, (Flag){1}, 5);
}
EXPORT Nested nest(Nested n, Nested (*cb)(Nested)) { return cb(n); }
EXPORT i64 total_length(i64 n, const char *(*cb)(i64)) {
    i64 total = 0;
    for (i64 i = 0; i < n; i++)
        for (const char *s = cb(i); *s; s++) total++;
    return total;
}
/* Fill every nonvolatile register the callback could clobber, call it with a
   correctly aligned stack, and count the registers that changed. */
EXPORT i64 clobbered(i64 (*cb)(i64)) {
    i64 bad = 0;
    __asm__ volatile(
        "movq %[cb], %%rax\n"
        "movq $11, %%rbx\n movq $12, %%rsi\n movq $13, %%rdi\n"
        "movq $14, %%r12\n movq $15, %%r13\n movq $16, %%r14\n movq $17, %%r15\n"
        "movq %%r12, %%xmm6\n movq %%r12, %%xmm7\n movq %%r12, %%xmm8\n movq %%r12, %%xmm9\n"
        "movq %%r12, %%xmm10\n movq %%r12, %%xmm11\n movq %%r12, %%xmm12\n movq %%r12, %%xmm13\n"
        "movq %%r12, %%xmm14\n movq %%r12, %%xmm15\n"
        "pushq %%rbp\n movq %%rsp, %%rbp\n andq $-16, %%rsp\n subq $32, %%rsp\n"
        "movl $7, %%ecx\n callq *%%rax\n"
        "movq %%rbp, %%rsp\n popq %%rbp\n"
        "xorl %%eax, %%eax\n"
        "cmpq $11, %%rbx\n setne %%cl\n addb %%cl, %%al\n"
        "cmpq $12, %%rsi\n setne %%cl\n addb %%cl, %%al\n"
        "cmpq $13, %%rdi\n setne %%cl\n addb %%cl, %%al\n"
        "cmpq $14, %%r12\n setne %%cl\n addb %%cl, %%al\n"
        "cmpq $15, %%r13\n setne %%cl\n addb %%cl, %%al\n"
        "cmpq $16, %%r14\n setne %%cl\n addb %%cl, %%al\n"
        "cmpq $17, %%r15\n setne %%cl\n addb %%cl, %%al\n"
        ".irp n,6,7,8,9,10,11,12,13,14,15\n"
        "movq %%xmm\\n, %%rdx\n cmpq $14, %%rdx\n setne %%cl\n addb %%cl, %%al\n"
        ".endr\n"
        "movzbl %%al, %%eax\n"
        : "=a"(bad)
        : [cb] "r"(cb)
        : "rbx", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14",
          "r15", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8", "xmm9",
          "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15", "memory", "cc");
    return bad;
}
"#,
    );
    if !built {
        return;
    }

    write_project(
        &dir,
        "wine_structs",
        r#"
from c "demo.dll" {
    record Small { v: Integer }
    record SmallF { v: Float }
    record Toggle { ok: Boolean }
    record Point { x: Integer, y: Integer }
    record Nested { origin: Point, scale: Float }
    record Flagged { active: Boolean, id: Integer, label: Text }

    function small_add(a: Small, b: Small) returns Small
    function small_scale(a: SmallF, k: Float) returns SmallF
    function flag_not(f: Toggle) returns Toggle
    function point_add(a: Point, b: Point) returns Point
    function mix(a: Float, p: Point, s: Small, n: Nested, k: Integer, f: Toggle, z: Float) returns Nested
    function relabel(f: Flagged, label: Text) returns Flagged
    function fold_points(p: Point, n: Integer, cb: function(Point, Float) returns Point) returns Point
    function five(cb: function(Nested, Small, Float, Toggle, Integer) returns Small) returns Small
    function nest(n: Nested, cb: function(Nested) returns Nested) returns Nested
    function total_length(n: Integer, cb: function(Integer) returns Text) returns Integer
    function clobbered(cb: function(Integer) returns Integer) returns Integer
}

function step(p: Point, k: Float) returns Point {
    if k > 1.5 {
        return Point { x: p.y, y: p.x }
    }
    return point_add(p, Point { x: 1, y: 10 })
}

function combine(n: Nested, s: Small, k: Float, f: Toggle, last: Integer) returns Small {
    mutable total = n.origin.x * 10000 + n.origin.y * 1000 + s.v * 100 + last
    if k * n.scale == 2.0 and f.ok {
        total = total + 20
    }
    return Small { v: total }
}

function grow(n: Nested) returns Nested {
    return Nested { origin: Point { x: n.origin.y, y: n.origin.x }, scale: n.scale * 2.0 }
}

function label(i: Integer) returns Text {
    mutable parts: List of Integer = []
    for each j from 0 to 20 {
        append i to parts
    }
    return "item-" + to_text(size of parts)
}

function busy(i: Integer) returns Integer {
    let text = label(i) + to_text(0.25)
    if text contains "item" {
        return i
    }
    return 0
}

function main() returns Nothing {
    let s = small_add(Small { v: 40 }, Small { v: 2 })
    let sf = small_scale(SmallF { v: 1.5 }, 3.0)
    let f = flag_not(Toggle { ok: false })
    print("small {s.v} {sf.v} {f.ok}")
    let a = Point { x: 1, y: 2 }
    let p = point_add(a, Point { x: 10, y: 20 })
    print("large {p.x} {p.y} kept {a.x}")
    let n = mix(0.5, a, s, Nested { origin: p, scale: 2.25 }, 100, f, 0.125)
    print("nested {n.origin.x} {n.origin.y} {n.scale}")
    let r = relabel(Flagged { active: true, id: 6, label: "old" }, "héllo")
    print("text {r.active} {r.id} {r.label}")
    let folded = fold_points(a, 3, step)
    print("fold {folded.x} {folded.y}")
    print("five {five(combine).v}")
    let g = nest(n, grow)
    print("nest {g.origin.x} {g.origin.y} {g.scale}")
    print("alloc {total_length(20000, label)}")
    print("clobbered {clobbered(busy)}")
}
"#,
    );
    assert_eq!(compile_windows(&dir, "structs"), exe);
    let run = wine(&exe).unwrap().output().expect("run wine");
    assert_eq!(
        assert_ok_stdout(&run, "Win64 DLL under Wine"),
        "small 42 4.5 true\n\
         large 11 22 kept 1\n\
         nested 54 125 2.875\n\
         text false 7 héllo\n\
         fold 22 3\n\
         five 12325\n\
         nest 125 54 5.75\n\
         alloc 140000\n\
         clobbered 0\n"
    );
    let _ = fs::remove_dir_all(&dir);
}

const INT32_C_SOURCE: &str = r#"
#ifdef _WIN32
#define EXPORT __declspec(dllexport)
int _fltused;
#else
#define EXPORT
#endif
typedef int i32;
typedef long long i64;
typedef struct { i32 a, b; } Pair32;
typedef struct { i32 a, b, c; } Triple32;
typedef struct { i32 a; double v; } Mixed32;
typedef struct { _Bool on; i32 a; Pair32 p; i64 w; i32 z; } Large32;

_Static_assert(sizeof(Pair32) == 8 && sizeof(Triple32) == 12, "packing");
_Static_assert(sizeof(Mixed32) == 16 && sizeof(Large32) == 32, "packing");

EXPORT i32 minus_one(void) { return -1; }
EXPORT i32 large_negative(void) { return -123456; }
EXPORT i32 negate32(i32 x) { return -x; }
EXPORT Pair32 pair_swap(Pair32 p, i32 d) { return (Pair32){p.b - d, p.a + d}; }
EXPORT Triple32 triple_rotate(Triple32 t) { return (Triple32){t.c, t.a, t.b}; }
EXPORT Mixed32 mixed_flip(Mixed32 m) { return (Mixed32){-m.a, m.v * 2}; }
EXPORT Large32 large_shift(Large32 l) {
    return (Large32){!l.on, l.z, {l.p.b, l.p.a}, l.w - 1, l.a};
}
/* The last arguments travel on the stack on every target. */
EXPORT i32 weigh(i32 a, i32 b, i32 c, i32 d, i32 e, i32 f, i32 g, i32 h, i32 i, i32 j) {
    return a + 2*b + 3*c + 4*d + 5*e + 6*f + 7*g + 8*h + 9*i + 10*j;
}
EXPORT i32 apply32(i32 a, i32 b, i32 (*cb)(i32, i32)) {
    i32 r = cb(a, b);
    return r < 0 ? r : -1000000;
}
EXPORT i32 apply_many(i32 (*cb)(i32, i32, i32, i32, i32, i32, i32, i32)) {
    return cb(-1, 2, -3, 4, -5, 6, -7, -8);
}
EXPORT Pair32 map_pair(Pair32 p, Pair32 (*cb)(Pair32)) { return cb(p); }
EXPORT Triple32 map_triple(Triple32 p, Triple32 (*cb)(Triple32)) { return cb(p); }
"#;

/// Clarity program for `INT32_C_SOURCE`, with `library` as the C library name.
fn int32_program(library: &str) -> String {
    r#"
from c "LIBRARY" {
    record Pair32 { a: Int32, b: Int32 }
    record Triple32 { a: Int32, b: Int32, c: Int32 }
    record Mixed32 { a: Int32, v: Float }
    record Large32 { on: Boolean, a: Int32, p: Pair32, w: Integer, z: Int32 }

    function minus_one() returns Int32
    function large_negative() returns CInt
    function negate32(x: Int32) returns Int32
    function pair_swap(p: Pair32, d: Int32) returns Pair32
    function triple_rotate(t: Triple32) returns Triple32
    function mixed_flip(m: Mixed32) returns Mixed32
    function large_shift(l: Large32) returns Large32
    function weigh(a: Int32, b: Int32, c: Int32, d: Int32, e: Int32, f: Int32, g: Int32, h: Int32, i: Int32, j: Int32) returns Int32
    function apply32(a: Int32, b: Int32, cb: function(Int32, Int32) returns Int32) returns Int32
    function apply_many(cb: function(Int32, Int32, Int32, Int32, Int32, Int32, Int32, Int32) returns Int32) returns Int32
    function map_pair(p: Pair32, cb: function(Pair32) returns Pair32) returns Pair32
    function map_triple(t: Triple32, cb: function(Triple32) returns Triple32) returns Triple32
}

function subtract(a: Integer, b: Integer) returns Integer {
    if a < 0 {
        return a - b
    }
    return 0
}

function many(a: Integer, b: Integer, c: Integer, d: Integer, e: Integer, f: Integer, g: Integer, h: Integer) returns Integer {
    print("many {a} {b} {c} {d} {e} {f} {g} {h}")
    return a + b + c + d + e + f + g + h
}

function lower(p: Pair32) returns Pair32 {
    return Pair32 { a: p.b - 100, b: p.a - 1 }
}

function turn(t: Triple32) returns Triple32 {
    return Triple32 { a: t.b, b: t.c, c: t.a }
}

function main() returns Nothing {
    print("scalar {minus_one()} {large_negative()} {negate32(7)} {minus_one() < 0}")
    let p = pair_swap(Pair32 { a: -5, b: 9 }, 10)
    print("pair {p.a} {p.b}")
    let t = triple_rotate(Triple32 { a: -1, b: 2, c: -2147483648 })
    print("triple {t.a} {t.b} {t.c}")
    let m = mixed_flip(Mixed32 { a: 6, v: -1.25 })
    print("mixed {m.a} {m.v}")
    let l = large_shift(Large32 { on: true, a: -3, p: Pair32 { a: -1, b: 5 }, w: -9999999999, z: -4 })
    print("large {l.on} {l.a} {l.p.a} {l.p.b} {l.w} {l.z}")
    print("stack {weigh(-1, 2, -3, 4, -5, 6, -7, 8, -9, -10)}")
    print("callback {apply32(-40, 2, subtract)} {apply_many(many)}")
    let q = map_pair(Pair32 { a: -7, b: 3 }, lower)
    print("map {q.a} {q.b}")
    let r = map_triple(Triple32 { a: -1, b: -2, c: 3 }, turn)
    print("map3 {r.a} {r.b} {r.c}")
}
"#
    .replace("LIBRARY", library)
}

// weigh: -1 + 4 - 9 + 16 - 25 + 36 - 49 + 64 - 81 - 100 = -145
const INT32_OUTPUT: &str = "scalar -1 -123456 -7 true\n\
    pair -1 5\n\
    triple -2147483648 -1 2\n\
    mixed -6 -2.5\n\
    large false -4 5 -1 -10000000000 -3\n\
    stack -145\n\
    many -1 2 -3 4 -5 6 -7 -8\n\
    callback -42 -12\n\
    map -97 -8\n\
    map3 -2 3 -1\n";

fn strcmp_program(library: &str) -> String {
    format!(
        r#"
from c "{library}" {{
    function strcmp(a: Text, b: Text) returns Int32
}}
function main() returns Nothing {{
    let order = strcmp("apple", "banana")
    print("{{order}} {{order < 0}} {{strcmp("same", "same")}} {{strcmp("b", "a") > 0}}")
}}
"#
    )
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn linux_x86_64_live_int32_ffi() {
    let dir = temp_dir("linux-int32");
    let run = |name: &str, program: &str| {
        write_project(&dir, name, program);
        let elf = dir.join(name);
        let out = Command::new(clarity_bin())
            .args(["compile", ".", "-o"])
            .arg(&elf)
            .current_dir(&dir)
            .output()
            .expect("compile ELF64");
        assert_ok_stdout(&out, "compile Int32 ELF64");
        assert_ok_stdout(&Command::new(&elf).output().unwrap(), name)
    };
    assert_eq!(
        run("strcmp", &strcmp_program("libc.so.6")),
        "-1 true 0 true\n"
    );

    let source = dir.join("demo.c");
    let library = dir.join("libdemo32.so");
    fs::write(&source, INT32_C_SOURCE).unwrap();
    let cc = Command::new("cc")
        .args(["-O2", "-shared", "-fPIC", "-o"])
        .args([&library, &source])
        .output()
        .expect("invoke cc");
    assert_ok_stdout(&cc, "compile libdemo32.so");
    assert_eq!(
        run("int32", &int32_program(library.to_str().unwrap())),
        INT32_OUTPUT
    );
    let _ = fs::remove_dir_all(&dir);
}

#[cfg(target_os = "linux")]
#[test]
fn wine_live_int32_ffi() {
    let dir = temp_dir("wine-int32");
    write_project(&dir, "strcmp", &strcmp_program("msvcrt.dll"));
    let exe = compile_windows(&dir, "strcmp");
    let Some(mut run) = wine(&exe) else { return };
    let stdout = assert_ok_stdout(&run.output().expect("run wine"), "strcmp under Wine");
    assert_eq!(stdout, "-1 true 0 true\n");

    if !build_windows_dll(&dir, INT32_C_SOURCE) {
        return;
    }
    write_project(&dir, "int32", &int32_program("demo.dll"));
    let exe = compile_windows(&dir, "int32");
    let run = wine(&exe).unwrap().output().expect("run wine");
    assert_eq!(assert_ok_stdout(&run, "Int32 DLL under Wine"), INT32_OUTPUT);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wasm_live_int32_ffi() {
    let node = Command::new("node")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    if !node {
        return;
    }
    let dir = temp_dir("wasm-int32");
    write_project(&dir, "int32", &int32_program("demo"));
    let wasm = dir.join("int32.wasm");
    let out = Command::new(clarity_bin())
        .args(["compile", ".", "--emit-wasm"])
        .arg(&wasm)
        .current_dir(&dir)
        .output()
        .expect("compile wasm");
    assert_ok_stdout(&out, "compile Int32 wasm");
    let runner = dir.join("runner.cjs");
    fs::write(
        &runner,
        r#"
const fs = require('node:fs');
const assert = require('node:assert/strict');
let e;
const view = () => new DataView(e.memory.buffer);
const read = (p, n) => Array.from({ length: n }, (_, i) => view().getInt32(p + 4 * i, true));
const write = (p, ...xs) => xs.forEach((x, i) => view().setInt32(p + 4 * i, x, true));
// Every scalar must arrive as a Wasm i32, which JavaScript sees as a number.
const i32 = f => (...xs) => {
  for (const x of xs) assert.equal(x, x | 0);
  return f(...xs);
};
const callback = i => e.__indirect_function_table.get(i);
const demo = {
  minus_one: () => -1,
  large_negative: () => -123456,
  negate32: i32(x => -x),
  pair_swap: i32((out, p, d) => { const [a, b] = read(p, 2); write(out, b - d, a + d); }),
  triple_rotate: i32((out, p) => { const [a, b, c] = read(p, 3); write(out, c, a, b); }),
  mixed_flip: i32((out, p) => {
    write(out, -read(p, 1)[0]);
    view().setFloat64(out + 8, view().getFloat64(p + 8, true) * 2, true);
  }),
  large_shift: i32((out, p) => {
    const [on, a, x, y] = read(p, 4);
    const w = view().getBigInt64(p + 16, true), z = read(p + 24, 1)[0];
    assert.equal(on, 1);
    write(out, 0, z, y, x);
    view().setBigInt64(out + 16, w - 1n, true);
    write(out + 24, a);
  }),
  weigh: i32((...xs) => xs.reduce((sum, x, i) => sum + x * (i + 1), 0)),
  apply32: i32((a, b, cb) => { const r = callback(cb)(a, b); return r < 0 ? r : -1000000; }),
  apply_many: i32(cb => callback(cb)(-1, 2, -3, 4, -5, 6, -7, -8)),
  map_pair: i32((out, p, cb) => { callback(cb)(out, p); }),
  map_triple: i32((out, p, cb) => { callback(cb)(out, p); }),
};
const env = {
  print_str: (p, n) => process.stdout.write(Buffer.from(e.memory.buffer, p, n) + '\n'),
};
const mod = new WebAssembly.Module(fs.readFileSync(process.argv[2]));
e = new WebAssembly.Instance(mod, { env, demo }).exports;
(e._start || e.main)();
"#,
    )
    .unwrap();
    let run = Command::new("node")
        .arg(&runner)
        .arg(&wasm)
        .output()
        .unwrap();
    assert_eq!(
        assert_ok_stdout(&run, "Int32 wasm under Node.js"),
        INT32_OUTPUT
    );
    let _ = fs::remove_dir_all(&dir);
}
