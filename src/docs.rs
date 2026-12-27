use std::fmt::Write as _;
use std::fs;
use std::io::{self, IsTerminal};
use std::path::PathBuf;

const EMBEDDED_README: &str = include_str!("../README.md");
const EMBEDDED_AGENT_GUIDE: &str = include_str!("../docs/AGENT_GUIDE.md");
const EMBEDDED_EDITOR_SETUP: &str = include_str!("../docs/EDITOR_SETUP.md");
const EMBEDDED_GITHUB_ACTION: &str = include_str!("../docs/GITHUB_ACTION.md");

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DocsFormat {
    Text,
    Markdown,
    Html,
}

impl DocsFormat {
    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "text" | "plain" | "term" => Ok(Self::Text),
            "md" | "markdown" => Ok(Self::Markdown),
            "html" => Ok(Self::Html),
            other => Err(format!(
                "Invalid --format '{other}'. Expected 'text', 'markdown', or 'html'."
            )),
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub struct DocTopic {
    pub id: &'static str,
    pub title: &'static str,
    pub category: &'static str,
    pub summary: &'static str,
    pub body: &'static str,
}

#[derive(Debug, Clone, Copy)]
pub struct ErrorDoc {
    pub code: &'static str,
    pub name: &'static str,
    pub stage: &'static str,
    pub summary: &'static str,
    pub explanation: &'static str,
    pub fix_hint: &'static str,
}

#[derive(Debug, Clone)]
pub struct SearchHit {
    pub kind: &'static str,
    pub id: String,
    pub title: String,
    pub snippet: String,
}

const TOPICS: &[DocTopic] = &[
    DocTopic {
        id: "quickstart",
        title: "Quickstart Guide",
        category: "Getting Started",
        summary: "Create, run, test, formally verify, and compile your first Clarity project.",
        body: r#"# Quickstart Guide

Clarity is a statically typed, formally verified systems and application language that compiles to native binaries (Linux x86_64/ARM64 ELF64, macOS ARM64 Mach-O, Windows x86_64 PE32+, WebAssembly 1.0) and idiomatic TypeScript, Go, and Rust with zero runtime overhead for proofs.

## 1. Create a project

```bash
clarity init hello-clarity
cd hello-clarity
```

This creates `clarity.toml` and `src/main.clarity`.

## 2. Run directly with the built-in Clarity runtime

```bash
clarity run src/main.clarity
```

You can also execute on a specific backend at any time:

```bash
clarity run src/main.clarity --target native
clarity run src/main.clarity --target wasm
clarity run src/main.clarity --target ts
clarity run src/main.clarity --target go
clarity run src/main.clarity --target rust
```

## 3. Write and run tests

```clarity
from "clarity:test" use { assertEqual }

pure function double(n: Whole) returns Whole
    ensure result == n * 2
{
    return n * 2
}

test "double multiplies by two" {
    assertEqual(double(21), 42)
}
```

Run tests, SMT contract proofs, models, properties, and static budgets in one command:

```bash
clarity test src/main.clarity
clarity test src/main.clarity --target all
```

## 4. Compile a standalone native binary with an embedded proof certificate

```bash
clarity compile src/main.clarity -o ./hello
./hello
clarity inspect ./hello
```

## 5. Learn interactively

```bash
clarity learn
clarity docs --list
```
"#,
    },
    DocTopic {
        id: "syntax",
        title: "Language Syntax and Control Flow",
        category: "Language",
        summary: "Variables, functions, loops, pattern matching, queries, and string interpolation.",
        body: r#"# Language Syntax and Control Flow

## Bindings

Variables are immutable by default with `let`. Use `variable` when mutation is required.

```clarity
let host = "127.0.0.1"
variable count = 0
set count to count + 1
```

## Functions

```clarity
pure function clamp(x: Integer, lo: Integer, hi: Integer) returns Integer
    require lo <= hi
    ensure result >= lo and result <= hi
{
    if x < lo { return lo }
    if x > hi { return hi }
    return x
}
```

Short syntax aliases: `fn` for `function`, `returns` or `->` for return types, `Integer` or `Whole` for 64-bit signed integers, `Boolean` or `Flag` for booleans, `Text` for UTF-8 strings, `Float` or `Decimal` for IEEE-754 floats.

## Control Flow

```clarity
for each item in items {
    if item < 0 { continue }
    if item == 99 { break }
    print("item={item}")
}

for each i from 0 up to 10 {
    set total to total + i
}

while remaining > 0 {
    set remaining to remaining - 1
}
```

## Pattern Matching

`check ... { when ... => ... }` enforces exhaustiveness on choices, booleans, options, results, and refined integer ranges.

```clarity
check status {
    when pending => return "waiting"
    when active(workers) => return "running on {workers}"
    when failed(reason) => return "error: {reason}"
}
```

## Collection Queries

Clarity includes declarative SQL-style collection queries:

```clarity
let topNames = from users
    where score >= 80
    order by score descending
    take 5
    select name
```
"#,
    },
    DocTopic {
        id: "types",
        title: "Type System, Records, Choices, and Refinements",
        category: "Language",
        summary: "Records, algebraic choices, generics, refinement predicates, and linear types.",
        body: r#"# Type System, Records, Choices, and Refinements

## Primitive and Composite Types

- `Whole` / `Integer`: 64-bit signed integer
- `Decimal`: 64-bit floating point number
- `Text`: UTF-8 string with `{expr}` interpolation
- `Flag` / `Boolean`: `true` or `false`
- `Nothing`: unit / void type
- `List of T`, `Map from K to V`, `Optional T`, `T or error E`

## Records with Invariants

```clarity
public record Account {
    owner: Text
    balance: Integer
    invariant balance is at least 0
}
```

Record invariants are verified statically at construction sites by the built-in `dvc4` SMT solver.

## Algebraic Choices (Tagged Unions)

```clarity
public choice PaymentState {
    draft
    authorized(amount: Integer)
    settled(txId: Text)
}
```

## Generics

```clarity
public record Box<T> {
    value: T
}

function unwrapBox<T>(b: Box<T>) returns T {
    return b.value
}
```

## Linear (Single-Use) Resources

Mark resources `linear` to enforce at compile time that handles are consumed exactly once across every branch (prevents leaks and use-after-close, checked via `E330`, `E331`, `E332`, `E333`).
"#,
    },
    DocTopic {
        id: "errors",
        title: "Error Handling and Optionals",
        category: "Language",
        summary: "Typed Result values, Optional handling, require guards, and propagation.",
        body: r#"# Error Handling and Optionals

Clarity makes failure explicit in function signatures. There are no hidden null pointer crashes or unchecked exceptions.

## Fallible Functions (`T or error E`)

```clarity
function parsePort(raw: Text) returns Whole or error Text {
    require raw is not empty otherwise fail with "Port cannot be empty"
    let port = parseWhole(raw) or fail
    if port < 1 or port > 65535 {
        fail with "Port {port} is out of range (1..65535)"
    }
    return port
}
```

## Recovering and Propagating

- `expr or fail`: propagate the error to the enclosing fallible function
- `expr or default fallback`: substitute a fallback value on `error` or `none`
- `expr or fail with "context"`: replace the error payload on failure
- `expr or return val`: return early on error or `none`
- `check res { when ok(v) { ... } when error(e) { ... } }`

## Optionals (`optional T`)

```clarity
let first = names[0] or default "anonymous"
let wrapped: optional Integer = some(42)
let empty: optional Integer = none
```
"#,
    },
    DocTopic {
        id: "capabilities",
        title: "Capabilities and Algebraic Effects",
        category: "Language",
        summary: "Declare typed capabilities, enforce purity, and inject deterministic handlers.",
        body: r#"# Capabilities and Algebraic Effects

Capabilities declare the external effects a function depends on, keeping business logic pure and testable.

## Declaring and Using a Capability

```clarity
capability Clock {
    function nowMs() returns Integer
}

function isExpired(deadlineMs: Integer) returns Boolean uses { Clock } {
    return Clock.nowMs() > deadlineMs
}
```

## Providing Handlers in Production and Tests

```clarity
test "detects expired deadline deterministically" {
    provide {
        Clock: {
            function nowMs() returns Integer { return 5000 }
        }
    } {
        assertTrue(isExpired(4000), "5000ms is past 4000ms deadline")
    }
}
```

## Resumable Effect Handlers

Use `handle ...` and `resume(value)` for resumable algebraic effects across Clarity's runtime, TypeScript, Go, and Rust targets.

## Purity

Functions marked `pure` cannot call capabilities or I/O builtins, making them eligible for full SMT verification and pure optimization.
"#,
    },
    DocTopic {
        id: "testing",
        title: "Built-In Testing Framework",
        category: "Libraries & Testing",
        summary: "First-class test blocks, clarity:test assertions, snapshots, BLAKE3 caching, and multi-target execution.",
        body: r##"# Built-In Testing Framework

Clarity ships with a zero-dependency testing framework integrated into the parser, typechecker, incremental BLAKE3 cache, and all four execution targets (Clarity runtime, TypeScript `node:test`, Go `testing`, and Rust `#[test]`).

## First-Class `test` Declarations

```clarity
from "clarity:test" use {
    assertEqual, assertNotEqual, assertTrue, assertFalse,
    assertContains, assertBetween, assertApprox,
    assertOk, assertError, assertSome, assertNone,
    assertSnapshot, failTest
}

test "basic arithmetic" tag "unit" {
    assertEqual(2 + 2, 4)
    assertBetween(42, 0, 100)
}

test "snapshot comparison" tag "ui" {
    assertSnapshot("banner", "Clarity\nv1", "Clarity\nv1")
}

skip test "pending integration hook" tag "slow" {
    assertTrue(false, "skipped until staging is ready")
}
```

## Running Tests

```bash
clarity test src/main.clarity                 # Fast Clarity runtime + contracts + models + properties
clarity test src/main.clarity -k arithmetic   # Filter by test name
clarity test src/main.clarity -k "#unit"      # Filter by tag
clarity test src/main.clarity --target ts     # Compile & run via TypeScript + node:test
clarity test src/main.clarity --target go     # Compile & run via go test
clarity test src/main.clarity --target rust   # Compile & run via cargo test
clarity test src/main.clarity --target all    # Run Clarity + TS + Go + Rust
clarity test src/main.clarity --junit out.xml # Export CI JUnit XML report
clarity test src/main.clarity --no-cache      # Bypass BLAKE3 incremental cache
```

## Assertions Reference (`clarity:test`)

- `assertTrue(cond, msg)` / `assertFalse(cond, msg)`
- `assertEqual(actual, expected)` / `assertNotEqual(actual, unexpected)`
- `assertContains(text, sub)` / `assertStartsWith(text, prefix)` / `assertEndsWith(text, suffix)`
- `assertBetween(value, low, high)` / `assertApprox(actual, expected, tol)`
- `assertOk(res) -> T` / `assertError(res) -> E`
- `assertSome(opt) -> T` / `assertNone(opt)`
- `assertSnapshot(name, actual, expected)` (line-by-line unified diff on mismatch)
- `failTest(reason)`
"##,
    },
    DocTopic {
        id: "formal",
        title: "Formal Verification and Proof Certificates",
        category: "Verification",
        summary: "Built-in dvc4 SMT solver, require/ensure contracts, model checking, property tests, budgets, and simulation.",
        body: r#"# Formal Verification and Proof Certificates

Clarity includes `dvc4`, an in-process SMT solver and model checker written in pure safe Rust with zero external dependencies.

## Function Contracts and Termination

```clarity
pure function factorial(n: Whole) returns Whole
    require n >= 0
    ensure result >= 1
    decreases n
{
    if n == 0 { return 1 }
    return n * factorial(n - 1)
}
```

## State-Machine Models

```clarity
model TrafficLight {
    state {
        phase: Integer = 0
    }
    always "valid phase": phase is between 0 and 2
    transition advance when phase < 2 { set phase to phase + 1 }
    transition reset when phase == 2 { set phase to 0 }
}
```

## Property-Based Testing with Shrinking

```clarity
property "abs is non-negative" trials 100 seed 1 for (x: Integer in -500..=500) {
    prove absVal(x) >= 0
}
```

## Static Resource Budgets

```clarity
pure function hashStep(x: Whole) returns Whole
    budget allocs <= 0, steps <= 64
{
    return (x * 31) + 7
}
```

## Verification CLI Commands

```bash
clarity verify src/main.clarity                  # Contracts, models, properties, budgets
clarity verify src/main.clarity --format sarif   # GitHub Code Scanning SARIF output
clarity sim src/main.clarity --trials 50         # Deterministic chaos simulation
clarity compile src/main.clarity -o app --cert app.cert
clarity inspect app --verify-source src/main.clarity
```
"#,
    },
    DocTopic {
        id: "tui",
        title: "Terminal UI Library (clarity:tui)",
        category: "Libraries & Testing",
        summary: "Zero-dependency declarative ANSI/Unicode terminal interfaces with headless testability.",
        body: r#"# Terminal UI Library (`clarity:tui`)

`clarity:tui` builds structured terminal interfaces with Unicode box drawing, ANSI colors, layout primitives, raw TTY keyboard input, and deterministic headless testing across Clarity, TypeScript, Go, and Rust.

## Widgets and Layout

- `text(s)`, `styledText(s, fg, bold)`, `heading(title)`, `badge(label, tone)`
- `divider()`, `spacer(lines)`, `progress(label, value, max)`
- `list(items, selected)`, `tabs(items, active)`, `table(headers, rows)`
- `inputBox(label, value, placeholder, focused)`, `keyHints(hints)`
- `panel(title, child)`, `column(children)`, `row(children)`

## Interactive Elm-Style Loop

```clarity
from "clarity:tui" use {
    TuiNode, TuiKeyEvent, panel, column, heading, text, progress, keyHints,
    runApp, stepApp, renderText, keyEvent
}

record Counter {
    count: Integer
}

function view(s: Counter) returns TuiNode {
    return panel("Clarity TUI", column([
        heading("Counter"),
        text("Value: {s.count}"),
        progress("Goal", s.count, 10),
        keyHints(["+ increment", "- decrement", "q quit"])
    ]))
}

function update(s: Counter, ev: TuiKeyEvent) returns optional Counter {
    if ev.key == "q" { return none }
    if ev.key == "+" { return some(Counter { count: s.count + 1 }) }
    if ev.key == "-" { return some(Counter { count: s.count - 1 }) }
    return some(s)
}
```

## Headless Snapshot Testing

`stepApp(initial, events, view, update)` replays synthetic `keyEvent(...)` lists without touching a TTY, and `renderText(node, width, height)` produces clean plain text for `assertContains` or `assertSnapshot`.
"#,
    },
    DocTopic {
        id: "gui",
        title: "Graphical UI Library (clarity:gui)",
        category: "Libraries & Testing",
        summary: "Native OS GUI bindings by default plus opt-in Chromium app and Electron shells, with zero dependencies.",
        body: r#"# Graphical UI Library (`clarity:gui`)

`clarity:gui` lets you write declarative desktop and local-web interfaces once in Clarity and run them across Clarity's runtime, TypeScript, Go, and Rust with zero external crates or packages.

## Backend Selection Architecture

1. **Native OS GUI bindings (default)**: `defaultOptions("Title")` uses `backend: "native"`.
   - Linux: GTK3 (`gi.repository.Gtk 3.0`) with automatic Tk fallback.
   - macOS: Cocoa / AppKit via system JXA (`osascript -l JavaScript`).
   - Windows: WinForms via system PowerShell (`System.Windows.Forms`).
2. **Opt-in Chromium (`--app`) shell**: `chromiumOptions("Title", 1024, 720)` launches the host Chromium/Chrome/Edge/Brave binary in frameless desktop `--app=` mode over an authenticated loopback `127.0.0.1` session bridge.
3. **Opt-in Electron shell**: `electronOptions("Title", 1024, 720)` launches a hardened Electron `BrowserWindow` (`contextIsolation: true`, `nodeIntegration: false`) when `electron` is installed (or `CLARITY_ELECTRON_BIN` is set).
4. **GPU Canvas & Motion**: `gpuOptions("Title", 1024, 720)` selects hardware-accelerated canvas rendering (with automatic headless fallback when no display is active). Use `canvas(id, width, height, drawCommands)`, `springStep(pos, vel, target, stiffness, damping, dt)`, `easing(name, t)`, and `renderPng(node, width, height)` for deterministic PNG rasterization.
5. **Local Web & Headless**: `webOptions("Title", port)` serves the reactive UI on loopback HTTP; `headlessOptions("Title")` or `CLARITY_GUI_HEADLESS=1` renders deterministically without opening a window.

## Environment Overrides

- `CLARITY_GUI_BACKEND=native|chromium|gpu|electron|web|headless|auto`
- `CLARITY_GUI_HEADLESS=1`
- `CLARITY_CHROMIUM_BIN=/path/to/chromium`
- `CLARITY_ELECTRON_BIN=/path/to/electron`

## Declarative Widgets

- Containers: `window(title, children)`, `column(children)`, `row(children)`, `card(title, children)`, `modal(id, title, open, children)`
- Display: `heading(text)`, `text(content)`, `badge(label, tone)`, `divider()`, `spacer(px)`, `progress(label, value, max)`, `table(headers, rows)`, `barChart(title, labels, values)`, `canvas(id, width, height, commands)`
- Inputs & Actions: `button(id, label, tone)`, `input(id, label, value, placeholder)`, `checkbox(id, label, checked)`, `select(id, label, options, selected)`, `slider(id, label, value, min, max)`, `tabs(id, labels, active)`
- Motion & Rasterization: `springStep(...)`, `easing(curve, t)`, `renderPng(node, width, height)`

## Headless Testing and Inspection

```clarity
let info = detectBackends()
let node = stepApp(initial, [event("click", "inc", "")], view, update)
let tree = renderTree(node)
let html = renderHtml(node, "Demo", "dark")
let pngBase64 = renderPng(node, 480, 320)
```
"#,
    },
    DocTopic {
        id: "native",
        title: "Native Compilation and Proof-Carrying Code",
        category: "Compiler",
        summary: "Direct x86_64/ARM64 ELF64, macOS Mach-O, Windows PE32+, Wasm, and BLAKE3 proof certificates.",
        body: r#"# Native Compilation and Proof-Carrying Code

Clarity compiles directly from SSA IR to machine code without LLVM or a C compiler.

## Supported Binary Formats

- **Linux x86_64 ELF64**: `clarity compile app.clarity -o app` (as small as 264 bytes for bare scalar programs)
- **Linux ARM64 ELF64**: `clarity compile app.clarity --emit-arm64-elf app-arm64`
- **macOS Apple Silicon Mach-O (ad-hoc signed)**: `clarity compile app.clarity --emit-macos-arm64 app-mac`
- **Windows x86_64 PE32+**: `clarity compile app.clarity --emit-windows-exe app.exe`
- **WebAssembly 1.0**: `clarity compile app.clarity --emit-wasm app.wasm`

## Proof-Carrying Optimization and Attestation

Before code emission, `dvc4` verifies declared contracts, models, budgets, and termination measures. The optimizer eliminates proved redundant checks and translation-validates optimizations. A BLAKE3 Merkle proof certificate is embedded directly into the binary and can be audited offline:

```bash
clarity inspect ./app
clarity inspect ./app --verify-source app.clarity --json
```
"#,
    },
    DocTopic {
        id: "cli",
        title: "CLI Command Reference",
        category: "Reference",
        summary: "Every Clarity subcommand and its flags.",
        body: r#"# CLI Command Reference

- `clarity init <dir>`: Scaffold a new Clarity project (`clarity.toml` + `src/main.clarity`).
- `clarity run <path> [--target clarity|native|wasm|ts|go|rust] [--out <dir>]`: Run a Clarity file or project (defaults to built-in Clarity runtime).
- `clarity test <path> [-k <filter>] [--target clarity|ts|go|rust|all] [--junit <file>] [--solver ...] [--seed <n>] [--trials <n>] [--no-cache] [--json]`: Run unit tests, contracts, models, properties, and static budgets.
- `clarity docs [topic|E-code] [--list] [--search <query>] [--all] [--format text|markdown|html] [--out <file>] [--no-color]`: Read the bundled offline documentation, guide, and error encyclopedia (`clarity guide` is an alias).
- `clarity learn [list|start|check|hint|solution|reset] [lesson|--all] [--apply] [--dir <path>]`: Interactive hands-on 15-lesson Clarity tutorial verified by the real compiler and SMT solver.
- `clarity verify <path> [--solver dvc4|auto|z3|cvc5] [--format text|json|sarif] [--sim]`: Run formal verification (contracts, models, properties, budgets, optional simulation).
- `clarity sim (<path> | --builtin kv-raft|kv-skip-fsync|kv-stale-read) [--trials <n>] [--fault-profile mild|chaos|extreme]`: Run deterministic chaos simulation with shrinking and exact replay tokens.
- `clarity compile <path> [-o <out>] [--emit-wasm ...] [--emit-arm64-elf ...] [--emit-macos-arm64 ...] [--emit-windows-exe ...] [--cert <file>]`: Compile to native binaries or Wasm with proof certificates.
- `clarity inspect <binary> [--json] [--verify-source <path>]`: Audit embedded BLAKE3 proof certificates.
- `clarity check <path> [--target ts|go|rust|all] [--clarity-only] [--verify]`: Typecheck Clarity and optionally host targets.
- `clarity build <path> [--target ts|go|rust|all] [--out <dir>] [--verify]`: Emit TypeScript, Go, or Rust projects.
- `clarity profile <path> [--static] [--against <cmd>] [--runs <n>]`: Static resource profiling or interleaved A/B runtime profiling.
- `clarity bench <path> [--samples <n>] [--save <tag>] [--compare <tag>]`: Native benchmark runner with baseline regression gating.
- `clarity migrate <path> [--from ts|go|rust|auto]`: Migrate TypeScript, Go, or Rust source to Clarity.
- `clarity review <path|->` / `clarity diff [<range>]`: Clarity code review and proof-aware diffing.
- `clarity transpile <file | --package lang:pkg> [--target ts|go|rust]`: Transpile single files or polyglot packages.
- `clarity lsp`: Start the Language Server Protocol stdio server.
- `clarity go <run|test|build|vet|list>`: Transparent Go overlay toolchain runner.
"#,
    },
    DocTopic {
        id: "diagnostics",
        title: "Diagnostic Error Codes Overview",
        category: "Reference",
        summary: "Index of Clarity error code families E1xx through E6xx.",
        body: r#"# Diagnostic Error Codes Overview

Clarity groups all compiler, host-verification, and formal-verification diagnostics into six families:

- `E101` to `E106`: Lexer errors (unexpected characters, unterminated comments, invalid escapes, unterminated strings, out-of-range numeric literals).
- `E110` to `E113`: Parser errors (unexpected tokens, missing identifiers or strings, unknown target names).
- `E200` to `E207`: Project, manifest, import, and symbol resolution errors (invalid `clarity.toml`, missing files, circular imports, unknown or private imports, duplicate declarations).
- `E301` to `E333`: Static typechecking, exhaustiveness, immutability, purity, capabilities, streams, and linear resource errors.
- `E401` to `E404`: Multi-target external binding and target-specific implementation errors.
- `E501` to `E502`: Host compiler (`tsc`, `go`, `cargo`) verification failures.
- `E601` to `E615`: Formal verification, model checking, property testing, resource budget, chaos simulation, and unit test failures.

Look up any specific error code offline:

```bash
clarity docs E310
clarity docs E601
clarity docs E615
clarity docs --list
```
"#,
    },
    DocTopic {
        id: "batteries",
        title: "Batteries-Included Standard Library (clarity:*)",
        category: "Libraries & Testing",
        summary: "14 zero-dependency stdlib modules for JSON, SQL, HTTP/2, TLS 1.3, Async, Compression, Regex, Data formats, KV, Media, Telemetry, PostgreSQL, Redis, and gRPC.",
        body: r#"# Batteries-Included Standard Library (`clarity:*`)

Clarity ships 14 zero-dependency battery modules (17 total `clarity:*` modules including `clarity:test`, `clarity:tui`, and `clarity:gui`) implemented in `#![forbid(unsafe_code)]` Rust and mapped identically across Clarity's interpreter, direct-native `clarity compile` binaries (Linux x86_64 ELF64, Linux ARM64 ELF64, macOS Apple Silicon ARM64 Mach-O, Windows x86_64 PE32+, and WebAssembly), TypeScript, Go, and Rust targets:

- `clarity:json`: RFC 8259 parser, pretty-printer, JSON Pointer (`getPath`), and RFC 7396 merge patch (`merge`).
- `clarity:sql`: Embedded relational SQL engine (`openMemory`, `openFile`, `exec`, `execParams`, `queryJson`, `queryParamsJson`, `queryScalar`, `begin`, `commit`, `rollback`, `checkpoint`, `tables`) supporting `CREATE TABLE`, `CREATE [UNIQUE] INDEX`, `DROP INDEX`, `EXPLAIN` (`INDEX SCAN` vs `FULL TABLE SCAN`), `INSERT`, `UPDATE`, `DELETE`, `SELECT`, `WHERE` (`AND`/`OR`/`LIKE`/`IS [NOT] NULL`), `JOIN`/`LEFT JOIN`, `GROUP BY` + aggregates, numeric-aware `ORDER BY`, `LIMIT`/`OFFSET`, transactions, and CRC-32 checksummed ACID WAL crash recovery (`<path>.wal`) across Rust, TypeScript, and Go.
- `clarity:http`: HTTP/1.1 router (`routerNew`, `routerAdd`, `routerDispatch`, `matchRoute`, `parseQuery`), TCP HTTP/1.1 + chunked HTTPS (`https://`) + RFC 9113 HTTP/2 (`h2ServerStart`, `h2Request`, `h2sServerStart`, `h2sRequest`, `h2sRequestVerified` over TLS 1.3 ALPN `"h2"`, `h2FrameEncode`, `h2FrameDecode`) + RFC 7541 HPACK with Huffman decoding and dynamic tables (`hpackEncode`, `hpackDecode`), `httpsServerStart`, `serverStart`, `get`, `postJson`, `fetch`, and JSON-RPC 2.0 framing across Rust, TypeScript (`node:http2`), and Go.
- `clarity:tls`: Pure-Rust RFC 8446 TLS 1.3 (`TLS_AES_128_GCM_SHA256`, `TLS_AES_256_GCM_SHA384`, and `TLS_CHACHA20_POLY1305_SHA256`, constant-time bitsliced AES-128/256-GCM and branchless GHASH, X25519 ECDHE, HKDF-SHA256/SHA384, bidirectional HelloRetryRequest, KeyUpdate, ALPN, and Mutual TLS 1.3 client/server authentication) plus RFC 5280 X.509 v3 chain verification (Ed25519, ECDSA P-256/P-384, RSA PKCS#1 v1.5, RSA-PSS, RFC 5280 `directoryName` constraints, RFC 6125 wildcard/IP SAN matching, OS root CAs) and RFC 6960 OCSP + RFC 5280 CRL revocation (`checkRevocation`), with full TypeScript (`node:tls`/`node:crypto`) and Go (`crypto/tls`/`crypto/x509` + constant-time Poly1305) target parity: `connect`, `connectVerified`, `connectMtls`, `send`, `recv`, `close`, `mockServerStart`, `httpsServerStart`, `httpsFetch`, `httpsFetchVerified`, `httpsFetchMtls`, `verifyCertChain`, `checkRevocation`, `x25519Keypair`, `x25519Shared`, `chacha20Seal`, `chacha20Open`, `aes128GcmSeal`, `aes128GcmOpen`, `aes256GcmSeal`, and `aes256GcmOpen`.
- `clarity:async`: Deterministic virtual clock (`setDeterministic`, `isDeterministic`, `nowMs`, `advanceClock`, `sleep`, `raceTwo`, `raceWithTimeout`, `parallelAll`).
- `clarity:compress`: RFC 1951 Deflate, RFC 1950 Zlib, RFC 1952 Gzip, full RFC 8878 Zstandard compressed-block decoding (`zstdText`, `unzstdText` across Rust, TypeScript, and Go), Google Snappy (`snappyText`, `unsnappyText`), LZ4, POSIX TAR, and PKZIP archives.
- `clarity:regex`: Linear-time Thompson NFA / PikeVM regular expression engine (`isMatch`, `find`, `findAll`, `captures`, `replaceAll`, `split`), immune to catastrophic backtracking (ReDoS).
- `clarity:data`: TOML, YAML, CSV, RFC 8949 CBOR (`cborEncode`, `cborDecode`), MessagePack (`msgpackEncode`, `msgpackDecode`), Base64, Hex, SHA-256, HMAC-SHA256, BLAKE3-256 (`blake3`), CRC-32, unified line diff (`diffLines`), fuzzy matching (`fuzzyScore`, `fuzzyFilter`), Markdown-to-HTML (`markdownToHtml`), and syntax highlighting (`highlightCode`).
- `clarity:kv`: In-memory and file-persisted key-value store with TTL expiration (`openMemory`, `openFile`, `put`, `setEx`, `get`, `delete`, `incr`, `prefixScan`, `close`).
- `clarity:media`: RGBA pixel canvas, PNG encoder, SVG generator, WAV audio synthesizer, color conversion and WCAG contrast ratios, plus vector math helpers.
- `clarity:telemetry`: Distributed trace spans (`spanStart`, `spanEnd`, `spansExportJson`) and Prometheus text format export (`counterInc`, `gaugeSet`, `histogramObserve`, `exportPrometheus`).
- `clarity:pg`, `clarity:redis`, `clarity:grpc`: Native wire protocol clients and loopback/TCP servers (see `clarity docs protocols`).

## Direct-Native & WebAssembly Execution (`clarity compile`)

Standalone binaries built with `clarity compile` invoke all `clarity:*` and `node:*` built-ins directly via a lazy binary-framed `clarity __native-rt` coprocessor across all five output formats:
- **Linux x86_64 ELF64** (`--out`): raw Linux syscalls (`pipe`, `fork`, `dup2`, `execve`, `read`, `write`) + `PT_NOTE` proof certificate.
- **Linux ARM64 ELF64** (`--emit-arm64-elf`): raw `SVC #0` syscalls (`pipe2`, `clone`, `dup3`, `execve`, `read`, `write`) + `PT_NOTE` proof certificate.
- **macOS Apple Silicon ARM64 Mach-O** (`--emit-macos-arm64`): raw `SVC #0x80` syscalls (`pipe`, `fork`, `dup2`, `execve`, `read`, `write`) with `LC_MAIN` `X2` `envp` capture, ad-hoc SHA-256 `LC_CODE_SIGNATURE`, and `__clarity_proof` section.
- **Windows x86_64 PE32+** (`--emit-windows-exe`): `KERNEL32.dll` (`CreatePipe`, `SetHandleInformation`, `CreateProcessA`, `ReadFile`, `WriteFile`, `CloseHandle`, `GetEnvironmentVariableA`, `CreateFileW`) plus on-demand `WS2_32.dll` for native `serveHttpOnce` and the Wine host-runtime bridge, with `.cproof` section.
- **WebAssembly** (`--emit-wasm`): synchronous `clarity_host.call(reqPtr, reqLen) -> respPtr` import + exported `memory` and `clarity_alloc(size) -> ptr` using the identical binary wire format + custom proof section.

Returning an `Integer` from `main()` sets the process exit code uniformly across `clarity run` (interpreter, `--target native`, `--target wasm`), Linux x86_64/ARM64 ELF64, macOS ARM64 Mach-O, and Windows PE32+. Programs that do not invoke `clarity:*` / `node:*`, `serveHttpOnce`, or `from c` keep their compact static footprints (51-byte Wasm, 152-byte bare x86_64 ELF64, 160-byte ARM64 ELF64, 1,536-byte PE32+, 16,628-byte Mach-O).
"#,
    },
    DocTopic {
        id: "protocols",
        title: "Native Wire Protocols (clarity:tls, clarity:http, clarity:pg, clarity:redis, clarity:grpc)",
        category: "Libraries & Testing",
        summary: "Zero-dependency RFC 8446 TLS 1.3, RFC 9113 HTTP/2 + HPACK, PostgreSQL v3.0 SCRAM-SHA-256, Redis RESP2, and HTTP/2 gRPC/Protobuf.",
        body: r#"# Native Wire Protocols (`clarity:tls`, `clarity:http`, `clarity:pg`, `clarity:redis`, `clarity:grpc`)

Clarity implements production binary wire protocols in pure `#![forbid(unsafe_code)]` Rust without external drivers or crates:

## TLS 1.3 (`clarity:tls`) and HTTP/2 (`clarity:http`)

- TLS 1.3 (RFC 8446) + X.509 v3 (RFC 5280) + OCSP/CRL (RFC 6960): X25519 key exchange (`x25519Keypair`, `x25519Shared`), HKDF-SHA256/SHA384 key schedule, constant-time bitsliced AES-128/256-GCM and branchless GHASH across `TLS_AES_128_GCM_SHA256` (`aes128GcmSeal`, `aes128GcmOpen`), `TLS_AES_256_GCM_SHA384` (`aes256GcmSeal`, `aes256GcmOpen`), and `TLS_CHACHA20_POLY1305_SHA256` (`chacha20Seal`, `chacha20Open`), encrypted handshake records, client and server HelloRetryRequest (including PQ-default clients), KeyUpdate, Mutual TLS 1.3 (`connectMtls`, `httpsFetchMtls`), ALPN negotiation, full X.509 v3 chain, signature (Ed25519, ECDSA P-256/P-384, RSA PKCS#1 v1.5, RSA-PSS), RFC 5280 `directoryName` constraints, RFC 6125 hostname verification (`verifyCertChain`, `connect`, `connectVerified`, `send`, `recv`, `close`, `mockServerStart`, `httpsServerStart`, `httpsFetch`, `httpsFetchVerified`), and RFC 6960 OCSP + RFC 5280 CRL revocation (`checkRevocation`), with full TypeScript and Go target parity. Non-loopback connections verify against the OS root CA store automatically.
- HTTP/2 (RFC 9113) + HPACK (RFC 7541): binary frame codec (`h2FrameEncode`, `h2FrameDecode`), static/dynamic Huffman header compression (`hpackEncode`, `hpackDecode`), CONTINUATION and flow-control handling, cleartext `h2c` server/client (`h2ServerStart`, `h2Request`), and encrypted `h2` over RFC 8446 TLS 1.3 with ALPN `"h2"` negotiation (`h2sServerStart`, `h2sRequest`, `h2sRequestVerified`). `clarity:http.get` / `fetch` automatically route `https://` URLs through `clarity:tls`.

## PostgreSQL v3.0 (`clarity:pg`)

- Wire framing: `encodeStartup(user, database)` and `encodeQuery(sql)` emit exact PG v3.0 protocol frames.
- Authentication: StartupMessage, Cleartext, MD5, and RFC 5802 / RFC 7677 **SCRAM-SHA-256** (`pbkdf2Sha256`) with mutual server-signature verification.
- TCP client and test servers: `connect(host, port, user, database, password)`, `queryJson(handle, sql)`, `exec(handle, sql)`, `close(handle)`, `mockServerStart(addr, sqlHandle, maxQueries)`, and `mockServerStartScram(addr, sqlHandle, password, maxQueries)`.

## Redis RESP2 (`clarity:redis`)

- Wire codec: `encodeResp(parts)` and `decodeResp(raw)` encode and decode RESP2 Simple Strings, Errors, Integers, Bulk Strings, and Arrays.
- TCP client: `connect(host, port)`, `ping`, `put`, `setEx`, `get`, `del`, `incr`, `hset`, `hget`, `lpush`, `lrange`, `command`, and `close`.
- Embedded server for testing: `mockServerStart(addr, maxCommands)` binds a real background TCP RESP2 server.

## gRPC + Protobuf over HTTP/2 (`clarity:grpc`)

- Protobuf binary codec: `protoEncode(json)` and `protoDecode(base64)` encode and decode varints, 64-bit doubles, length-delimited strings/nested messages, and repeated fields.
- gRPC framing: `frameEncode(payloadBase64, compressed)` and `frameDecode(frameBase64)` implement the 5-byte Length-Prefixed-Message header.
- Loopback, TCP, and HTTP/2 RPC: `serviceNew(name)`, `serviceAddMethod(...)`, `callLoopback(...)`, `serverStart(...)`, `callTcp(...)`, `h2ServerStart(handle, addr, maxRequests)`, and `callH2(addr, service, method, requestJson)` (using real HTTP/2 `POST /Service/Method`, `application/grpc+json`, 5-byte LPM `DATA` frames, and `grpc-status` trailing `HEADERS`).
"#,
    },
    DocTopic {
        id: "ffi",
        title: "Zero-Linker C FFI (from c \"<lib>\")",
        category: "Native & Interop",
        summary: "Declarative C shared-library FFI emitting dynamic ELF64 (Linux x86_64 & ARM64), signed dynamic Mach-O (macOS ARM64), multi-DLL PE32+ (Windows x64), and Wasm imports with zero external linker.",
        body: r#"# Zero-Linker C FFI (`from c "<lib>"`)

Clarity compiles C shared-library calls directly into standalone native and WebAssembly binaries without `ld`, `ld64`, `gcc`, `clang`, or LLVM:

```clarity
from c "libc.so.6" {
    function calloc(nmemb: Integer, size: Integer) returns Integer
    function snprintf(buf: Integer, cap: Integer, fmt: Text, ...) returns Integer
    function qsort(base: Integer, nmemb: Integer, size: Integer, cmp: function(Integer, Integer) returns Integer) returns Nothing
    function free(p: Integer) returns Nothing
}

from c "libmygeom.so" {
    record Point { x: Integer, y: Integer }
    record Vec3 { x: Float, y: Float, z: Float }
    function add_points(a: Point, b: Point) returns Point
    function map_vec3(v: Vec3, cb: function(Vec3) returns Vec3) returns Vec3
}
```

## Supported Types, Variadics, Raw C Memory Intrinsics & ABI Mapping

- `Whole` / `Integer` <-> `int64_t` (`rdi..r9` on System V AMD64, `x0..x7` on AAPCS64, `rcx..r9` on Microsoft x64, `i64` on Wasm)
- `Int32` / `CInt` <-> signed 32-bit `int32_t` / C `int` (4-byte, 4-byte aligned in C structs; sign-extended to Clarity `Integer` on function returns, struct reads, and callback parameters across System V AMD64, AAPCS64 including 4-byte macOS stack packing, Microsoft x64, and Wasm32 `i32` imports)
- `Decimal` / `Float` <-> `double` (`xmm0..xmm7` on System V AMD64, `d0..d7` on AAPCS64, `xmm0..xmm3` on Microsoft x64, `f64` on Wasm)
- `Boolean` <-> `bool` / `_Bool` (1 byte in structs, normalized `0`/`1`, Apple ARM64 packed stack alignment on macOS)
- `Text` <-> NUL-terminated `const char*` (automatic conversion in parameters, return values, struct fields, and callbacks)
- `record` C-layout structs (declared inside or outside `from c`, including nested structs): System V AMD64 eightbyte classification (`<= 16 B` in GPR/XMM, `> 16 B` stack/`rdi` sret), AAPCS64 HFA (`1..=4` doubles in `D0..D3`), `<= 16 B` GP regs and `> 16 B` hidden ptr/`X8` sret, Microsoft x64 (`1/2/4/8 B` in GPR/`rax`, all others hidden ptr/`rcx` sret), and Wasm32 linear-memory buffers + `sret`
- `function(A, ...) returns R` callbacks: named Clarity functions and non-capturing lambdas compile to W^X AOT C-ABI trampolines (with RW `cb_state` heap preservation on native targets, or exported `__indirect_function_table` entries on Wasm) so C libraries like `qsort` call back into Clarity safely with zero JIT or RWX pages
- Variadic C functions (`...` trailing parameter, e.g. `snprintf`, `printf`, `fcntl`): System V AMD64 (`AL` = XMM register count), Linux AAPCS64 (register + stack), macOS Apple Silicon ARM64 (all variadic args on 8-byte aligned stack slots per Apple ABI), Microsoft x64 (dual GPR + XMM register load for variadic floats in slots 0..3), and Wasm32 (deduplicated single import receiving a linear-memory `va_list` buffer)
- Direct C memory intrinsics (zero helper C file needed): `c_read_i64(ptr)`, `c_write_i64(ptr, val)`, `c_read_f64(ptr)`, `c_write_f64(ptr, val)`, `c_read_u8(ptr)`, `c_write_u8(ptr, byte)`, and `c_read_cstr(ptr)` compile to single native load/store instructions across x86_64, ARM64, PE32+, and Wasm32
- `Nothing` <-> `void`
- Optional renaming: `function c_strlen(s: Text) returns Whole as "strlen"` or `function strlen(s: Text) returns Whole as cStrlen`

## Binary Formats

- **Linux x86_64 (`--out`)**: Upgrades from static ELF64 to dynamic ELF64 (`PT_PHDR`, `PT_INTERP`, RX/RW `PT_LOAD`, `.dynamic`, `.got`, `PT_DYNAMIC`, `.dynstr`, `.dynsym`, `.hash`, `R_X86_64_GLOB_DAT`, `DT_FLAGS = DF_BIND_NOW`) with embedded `PT_NOTE` proof certificates.
- **Linux ARM64 (`--emit-arm64-elf`)**: Dynamic ELF64 (`EM_AARCH64`, `/lib/ld-linux-aarch64.so.1`, 64 KiB page-aligned RW `.dynamic`/`.got`, `R_AARCH64_GLOB_DAT`, AAPCS64 `ADRP`+`LDR`+`BLR X16`) with embedded `PT_NOTE` proof certificates.
- **macOS Apple Silicon ARM64 (`--emit-macos-arm64`)**: Dynamic Mach-O (`__DATA,__got`, `LC_LOAD_DYLIB` mapping libc/libm to `/usr/lib/libSystem.B.dylib` plus custom `.dylib` libraries, `LC_DYLD_INFO_ONLY` bind opcodes, ad-hoc SHA-256 `LC_CODE_SIGNATURE`, and `__clarity_proof`).
- **Windows x86_64 (`--emit-windows-exe`)**: Multi-DLL PE32+ import tables (`.rdata` IAT entries for every declared DLL alongside `KERNEL32.dll`) with Microsoft x64 shadow space and `.cproof` certificates.
- **WebAssembly (`--emit-wasm`)**: Standard Wasm function imports `(import "<library>" "<symbol>" ...)` plus exported `memory` and `clarity_alloc(i32) -> i32` alongside the embedded proof custom section.
- Programs without `from c` declarations stay byte-identical static binaries (51-byte Wasm, 152-byte bare x86_64 ELF64, 160-byte ARM64 ELF64, 1,536-byte PE32+, 16,628-byte Mach-O).
"#,
    },
    DocTopic {
        id: "derives",
        title: "Compile-Time Derives (Eq, Show, Json, SqlRow, Cli, HttpApi)",
        category: "Language",
        summary: "Zero-boilerplate compile-time code synthesis on records and capabilities across all targets.",
        body: r#"# Compile-Time Derives

Clarity synthesizes pure, type-checked, multi-target helper functions directly at parse time so derived helpers work identically in Clarity's runtime, TypeScript, Go, Rust, and native ELF/Mach-O/PE/Wasm binaries.

## Record Derives

```clarity
public record User derives Eq, Show, Json, SqlRow, Cli {
    id: Integer
    name: Text
    active: Boolean
}
```

- `Eq`: `userEquals(a: User, b: User) returns Boolean`
- `Show`: `userShow(value: User) returns Text`
- `Json`: `userToJson(value: User) returns Text` (RFC 8259 string escaping via `jsonEscape`)
- `SqlRow`: `userSqlColumns() returns List of Text`, `userSqlCreateTable(table: Text) returns Text`, and `userToSqlInsert(table: Text, value: User) returns Text` (SQL-escaped via `sqlEscape`)
- `Cli`: `userCliFlags() returns List of Text` and `userCliUsage() returns Text`

## Capability Derives

```clarity
public capability BillingService derives HttpApi {
    function charge(orderId: Text, cents: Integer) returns Boolean
    function refund(orderId: Text) returns Boolean
}
```

- `HttpApi`: generates `billingServiceHttpRoutes() returns List of Text` (`POST /billingService/charge`, ...) and `billingServiceHttpSpecJson() returns Text` (JSON route manifest).
"#,
    },
    DocTopic {
        id: "concurrency",
        title: "Structured Concurrency (together, race, clarity:async)",
        category: "Language",
        summary: "Structured fan-out, first-to-finish race blocks, and deterministic virtual-clock scheduling.",
        body: r#"# Structured Concurrency (`together`, `race`, `clarity:async`)

Clarity provides structured concurrency primitives that work across Clarity's runtime, TypeScript, Go, Rust, and native IR:

- `together { ... }`: Runs independent operations and binds every result once all complete.
- `race { ... }`: Evaluates competing branches and binds the winning branch result:

```clarity
let fastest = race {
    primary: fetchPrimary()
    backup: fetchBackup()
}
```

- Deterministic virtual clock (`clarity:async`): Call `setDeterministic(true)` to test timeouts and races deterministically without wall-clock sleeps. Inside a deterministic `race { ... }`, the branch with the smallest virtual `sleep(...)` latency wins every time.
- Lazy pull-for-pull streams (`stream function`, `emit`, `await for`): Cold single-use async generators checked statically by `E317` and `E319`..`E321`.
"#,
    },
    DocTopic {
        id: "self-hosting",
        title: "Self-Hosting Compiler and Multi-Editor Support",
        category: "Compiler",
        summary: "The Clarity-in-Clarity compiler in compiler/ and editor packages for VS Code, Zed, Neovim, and Sublime.",
        body: r#"# Self-Hosting Compiler and Multi-Editor Support

## Self-Hosting Compiler (`compiler/`)

`compiler/src/main.clarity` implements a formally verified Clarity compiler written in Clarity itself:
- Lexer (`tokenize` via `clarity:regex`)
- Recursive-descent function and statement parser (`parseFunctions`)
- Static type and purity checker (`checkFunctions`)
- SSA IR emitter (`emitIr`)
- Multi-target code generators (`emitTypeScript`, `emitGo`, `emitRust`)
- Content-addressed BLAKE3 module digest (`clarity:data`)
- Proven `dvc4` postconditions (`operatorPrecedence`, `clampIndex`) and property tests

Verify and test it across all four targets:

```bash
clarity verify compiler
clarity run compiler
clarity test compiler --target all
```

## Multi-Editor Support (`editors/`)

Every editor connects to the built-in zero-dependency `clarity lsp` server:
- VS Code: `editors/vscode/`
- Zed: `editors/zed/` (`extension.toml`, language config, `highlights.scm`)
- Neovim: `editors/neovim/` (`ftdetect/clarity.lua`, `syntax/clarity.vim`, `lsp/clarity.lua`)
- Sublime Text: `editors/sublime/` (`Clarity.sublime-syntax`, `Clarity.sublime-settings`)
"#,
    },
    DocTopic {
        id: "readme",
        title: "Repository README",
        category: "Bundled Docs",
        summary: "Complete project overview embedded directly from README.md.",
        body: EMBEDDED_README,
    },
    DocTopic {
        id: "agent-guide",
        title: "Agent and Contributor Guide",
        category: "Bundled Docs",
        summary: "Architecture, grammar, stdlib, and workflows embedded from docs/AGENT_GUIDE.md.",
        body: EMBEDDED_AGENT_GUIDE,
    },
    DocTopic {
        id: "editor-setup",
        title: "Editor and LSP Setup",
        category: "Bundled Docs",
        summary: "VS Code, Neovim, Zed, and Helix setup embedded from docs/EDITOR_SETUP.md.",
        body: EMBEDDED_EDITOR_SETUP,
    },
    DocTopic {
        id: "github-action",
        title: "GitHub Actions CI Guide",
        category: "Bundled Docs",
        summary: "CI workflow integration embedded from docs/GITHUB_ACTION.md.",
        body: EMBEDDED_GITHUB_ACTION,
    },
];

const ERROR_DOCS: &[ErrorDoc] = &[
    ErrorDoc {
        code: "E101",
        name: "UnexpectedCharacter",
        stage: "Lexer",
        summary: "Unexpected character encountered while tokenizing source.",
        explanation: "The lexer encountered a character or symbol outside a string or comment that is not part of Clarity syntax.",
        fix_hint: "Remove stray punctuation or wrap raw text inside double quotes.",
    },
    ErrorDoc {
        code: "E102",
        name: "UnterminatedBlockComment",
        stage: "Lexer",
        summary: "Block comment `/* ...` was never closed.",
        explanation: "Every `/*` comment delimiter must have a matching `*/` before the end of the file.",
        fix_hint: "Add the closing `*/` delimiter.",
    },
    ErrorDoc {
        code: "E103",
        name: "UnterminatedEscape",
        stage: "Lexer",
        summary: "Backslash escape sequence reached end of string or file.",
        explanation: "A `\\` appeared at the end of a string literal without a following escape character.",
        fix_hint: "Escape a literal backslash as `\\\\` or complete the escape sequence.",
    },
    ErrorDoc {
        code: "E104",
        name: "InvalidStringEscape",
        stage: "Lexer",
        summary: "Invalid escape sequence or unmatched `}` in text literal.",
        explanation: "Clarity supports `\\n`, `\\r`, `\\t`, `\\\\`, `\\\"`, `\\{`, `\\}`, `\\xNN`, and `\\u{...}` escapes. A bare `}` inside a string is rejected to prevent interpolation typos.",
        fix_hint: "Use `\\}` for a literal closing brace or fix the hex digits in `\\x` / `\\u{...}`.",
    },
    ErrorDoc {
        code: "E105",
        name: "UnterminatedTextLiteral",
        stage: "Lexer",
        summary: "Text literal was not closed with `\"`.",
        explanation: "A quoted string reached end-of-line or end-of-file without a closing quote.",
        fix_hint: "Close the text literal with `\"` or escape inner quotes as `\\\"`.",
    },
    ErrorDoc {
        code: "E106",
        name: "InvalidNumberLiteral",
        stage: "Lexer",
        summary: "Integer or decimal literal is malformed or overflows 64-bit bounds.",
        explanation: "Whole number literals must fit inside signed 64-bit integer range (`i64`), and decimals must be valid finite floating-point numbers.",
        fix_hint: "Keep integer literals within signed 64-bit bounds and check decimal notation.",
    },
    ErrorDoc {
        code: "E110",
        name: "UnexpectedToken",
        stage: "Parser",
        summary: "Syntax error: unexpected token in declaration, statement, or expression.",
        explanation: "The parser encountered a token that does not match Clarity grammar rules at this position.",
        fix_hint: "Check braces, keywords (`from ... use { ... }`, `returns`, `when`), and surrounding syntax.",
    },
    ErrorDoc {
        code: "E111",
        name: "ExpectedIdentifier",
        stage: "Parser",
        summary: "Expected an identifier name.",
        explanation: "A declaration, field, parameter, or binding position required a valid identifier.",
        fix_hint: "Provide a non-keyword identifier starting with a letter or underscore.",
    },
    ErrorDoc {
        code: "E112",
        name: "ExpectedTextLiteral",
        stage: "Parser",
        summary: "Expected a quoted text literal.",
        explanation: "Constructs such as `from \"module\" use { ... }`, `test \"name\"`, and `property \"name\"` require a double-quoted string.",
        fix_hint: "Wrap the path, test name, or tag in double quotes.",
    },
    ErrorDoc {
        code: "E113",
        name: "UnknownTargetName",
        stage: "Parser",
        summary: "Unknown target or source language name.",
        explanation: "Target-specific blocks and `use` bindings accept `typescript`/`ts`, `go`, or `rust`.",
        fix_hint: "Use one of `ts`, `typescript`, `go`, or `rust`.",
    },
    ErrorDoc {
        code: "E200",
        name: "InvalidManifest",
        stage: "Project",
        summary: "Failed to read or parse `clarity.toml`.",
        explanation: "The project manifest is unreadable or contains an invalid key, section, or value type.",
        fix_hint: "Verify TOML syntax in `clarity.toml` (`[project]`, `name`, `entry`, `[targets.*]`).",
    },
    ErrorDoc {
        code: "E201",
        name: "MissingEntryFile",
        stage: "Project",
        summary: "Could not open the configured Clarity entry source file.",
        explanation: "The file path passed on the CLI or set in `clarity.toml` `entry` does not exist or cannot be read.",
        fix_hint: "Check the path and `entry` field in `clarity.toml`.",
    },
    ErrorDoc {
        code: "E202",
        name: "ModuleLoadFailed",
        stage: "Project",
        summary: "Could not resolve or load an imported module or package.",
        explanation: "An imported `.clarity` file, virtual `clarity:*` / `node:*` module, or local native file could not be found.",
        fix_hint: "Check relative import paths (`./foo.clarity`), built-in module names (`clarity:test`, `clarity:tui`, `clarity:gui`), or installed packages.",
    },
    ErrorDoc {
        code: "E203",
        name: "CircularImport",
        stage: "Project",
        summary: "Circular module import detected.",
        explanation: "Two or more modules import each other directly or transitively, forming a cycle.",
        fix_hint: "Extract shared types or helpers into a third module imported by both.",
    },
    ErrorDoc {
        code: "E204",
        name: "UnknownImportSymbol",
        stage: "Resolver",
        summary: "Imported symbol does not exist in the target module.",
        explanation: "The symbol named in `from ... use { ... }` is not declared in that module.",
        fix_hint: "Check spelling and casing, or inspect the module's exported declarations.",
    },
    ErrorDoc {
        code: "E205",
        name: "PrivateSymbolImport",
        stage: "Resolver",
        summary: "Attempted to import a non-public symbol from another module.",
        explanation: "Declarations in Clarity are module-private unless marked `public`.",
        fix_hint: "Add `public` to the declaration in the exporting module.",
    },
    ErrorDoc {
        code: "E206",
        name: "DuplicateDeclaration",
        stage: "Resolver",
        summary: "Duplicate type, class, or function name in the same module.",
        explanation: "Two top-level declarations share the same name within a single module.",
        fix_hint: "Rename one of the declarations or remove the duplicate.",
    },
    ErrorDoc {
        code: "E207",
        name: "DuplicateMember",
        stage: "Resolver",
        summary: "Duplicate field or variant name inside a type declaration.",
        explanation: "A record defines two fields with the same name, or a choice defines two variants with the same name.",
        fix_hint: "Give each field or variant a distinct name.",
    },
    ErrorDoc {
        code: "E301",
        name: "UnknownType",
        stage: "Typechecker",
        summary: "Referenced type or record name is not in scope.",
        explanation: "A type annotation or record literal names a type that has not been declared or imported.",
        fix_hint: "Import the type with `from ... use { TypeName }` or fix the spelling.",
    },
    ErrorDoc {
        code: "E302",
        name: "InvalidTypeUsage",
        stage: "Typechecker",
        summary: "Type mismatch or invalid type in this position (such as non-comparable Map key).",
        explanation: "An expression, argument, return value, or Map key does not satisfy the required type.",
        fix_hint: "Match the declared parameter/return types or use `Text`/`Whole`/`Flag` as Map keys.",
    },
    ErrorDoc {
        code: "E303",
        name: "NonBooleanCondition",
        stage: "Typechecker",
        summary: "Condition, contract, or refinement predicate is not a `Flag`/`Boolean`.",
        explanation: "Conditions in `if`, `while`, `require`, `ensure`, `invariant`, `prove`, and `where` clauses must evaluate to `Boolean`.",
        fix_hint: "Replace the expression with an explicit comparison such as `x > 0` or `s is not empty`.",
    },
    ErrorDoc {
        code: "E304",
        name: "UnknownIdentifier",
        stage: "Typechecker",
        summary: "Unknown variable, function, field, or model state name.",
        explanation: "An identifier was referenced before declaration or outside its scope.",
        fix_hint: "Declare the variable with `let`, import the function, or check the field name.",
    },
    ErrorDoc {
        code: "E305",
        name: "ImmutableMutation",
        stage: "Typechecker",
        summary: "Cannot reassign or mutate an immutable `let` variable.",
        explanation: "Variables declared with `let` are immutable by default in Clarity.",
        fix_hint: "Declare the binding with `let mutable name = ...` if mutation is intended.",
    },
    ErrorDoc {
        code: "E306",
        name: "InvalidLoopBinding",
        stage: "Typechecker",
        summary: "Invalid `for` loop iterable or binding arity.",
        explanation: "Range loops bind a single variable; iterating over non-iterable values is rejected.",
        fix_hint: "Use `for i in 0..n` for ranges, `for item in list` for lists, or `for k, v in map` for maps.",
    },
    ErrorDoc {
        code: "E307",
        name: "LoopControlOutsideLoop",
        stage: "Typechecker",
        summary: "`stop`/`break` or `skip`/`continue` used outside a loop.",
        explanation: "Loop control statements are only valid inside `for` or `while` loops.",
        fix_hint: "Use `return` to exit a function early, or move the statement inside a loop.",
    },
    ErrorDoc {
        code: "E308",
        name: "InvalidRecordLiteral",
        stage: "Typechecker",
        summary: "Missing, unknown, or duplicate field in a record literal.",
        explanation: "Every record literal must initialize each declared field exactly once.",
        fix_hint: "Ensure all fields match the record definition with no duplicates or omissions.",
    },
    ErrorDoc {
        code: "E309",
        name: "InvalidPattern",
        stage: "Typechecker",
        summary: "Pattern in `when` arm does not match the subject type.",
        explanation: "A literal, variant, or destructuring pattern is incompatible with the type being checked.",
        fix_hint: "Match against valid variants or literals of the subject type.",
    },
    ErrorDoc {
        code: "E310",
        name: "NonExhaustiveMatch",
        stage: "Typechecker",
        summary: "`check` expression or statement does not cover all possible cases.",
        explanation: "Clarity requires every choice variant, boolean value, Option/Result branch, or refined integer range to be handled.",
        fix_hint: "Add the missing `when` arms or a wildcard `when _` fallback arm.",
    },
    ErrorDoc {
        code: "E311",
        name: "UnreachableArm",
        stage: "Typechecker",
        summary: "`when` arm is shadowed by earlier patterns and can never run.",
        explanation: "An earlier wildcard or identical pattern already matched all values handled by this arm.",
        fix_hint: "Reorder specific patterns above wildcards or remove the dead arm.",
    },
    ErrorDoc {
        code: "E312",
        name: "MissingReturn",
        stage: "Typechecker",
        summary: "Function or method does not return a value on every control-flow path.",
        explanation: "A function declaring a non-`Nothing` return type can fall off the end of its body without returning.",
        fix_hint: "Add a `return` statement on all branches (including the `else` path).",
    },
    ErrorDoc {
        code: "E313",
        name: "InvalidErrorPropagation",
        stage: "Typechecker",
        summary: "`or fail` or `fail with` used outside a fallible function.",
        explanation: "Propagating or raising an error requires the enclosing function to return `T or error E`.",
        fix_hint: "Update the return signature to `returns T or error E`, or handle the error locally with `or default` / `check`.",
    },
    ErrorDoc {
        code: "E314",
        name: "UnknownMember",
        stage: "Typechecker",
        summary: "Field or method does not exist on the target record or class.",
        explanation: "Member access `obj.field` or `obj.method()` referenced a member not declared on that type.",
        fix_hint: "Check the record or class definition for the exact member name.",
    },
    ErrorDoc {
        code: "E315",
        name: "UninferredType",
        stage: "Typechecker",
        summary: "Could not infer a concrete type for an empty literal or binding.",
        explanation: "Values like `[]`, `{}`, `none`, or generic type parameters need context or an explicit type annotation.",
        fix_hint: "Add a type annotation, such as `let items: List of Whole = []`.",
    },
    ErrorDoc {
        code: "E316",
        name: "CapturedMutation",
        stage: "Typechecker",
        summary: "Cannot mutate a captured outer variable inside a lambda.",
        explanation: "Clarity prevents shared mutable closure captures so lambdas remain portable across Rust, Go, and TypeScript.",
        fix_hint: "Return the updated value from the lambda or pass state explicitly.",
    },
    ErrorDoc {
        code: "E317",
        name: "MovedSingleUseValue",
        stage: "Typechecker",
        summary: "Single-use value was already moved and cannot be reused.",
        explanation: "An affine/single-use value was consumed earlier in the same scope.",
        fix_hint: "Avoid referencing the value after passing or moving it.",
    },
    ErrorDoc {
        code: "E318",
        name: "MutationDuringIteration",
        stage: "Typechecker",
        summary: "Cannot mutate a collection while iterating over it.",
        explanation: "Modifying a list or map during a `for` loop causes invalidation bugs across targets.",
        fix_hint: "Collect updates into a new list or apply mutations after the loop finishes.",
    },
    ErrorDoc {
        code: "E319",
        name: "InvalidRetryable",
        stage: "Typechecker",
        summary: "`retryable` requires an `async` function with an explicit error type.",
        explanation: "Retry policies can only wrap asynchronous operations that return `T or error E`.",
        fix_hint: "Mark the function `async` and return `T or error E`.",
    },
    ErrorDoc {
        code: "E320",
        name: "YieldOutsideStream",
        stage: "Typechecker",
        summary: "`yield` or `yield all` used outside a `stream fn`.",
        explanation: "Only generator functions declared with `stream fn` may yield elements.",
        fix_hint: "Change the declaration to `stream fn` or build a `List` and `return` it.",
    },
    ErrorDoc {
        code: "E321",
        name: "ReturnValueInGenerator",
        stage: "Typechecker",
        summary: "Cannot `return` a value from a `stream fn`.",
        explanation: "Generators emit items via `yield` and terminate with a bare `return`.",
        fix_hint: "Replace `return value` with `yield value` followed by `return` if ending early.",
    },
    ErrorDoc {
        code: "E325",
        name: "MissingCapabilityHandler",
        stage: "Typechecker",
        summary: "Capability requires runtime handlers or missing capability declaration.",
        explanation: "A function invokes a capability that is neither declared in its `needs` list nor satisfied by an enclosing `provide` / `handle` block.",
        fix_hint: "Add `needs CapName` to the function signature or wrap the call in `provide CapName { ... } in { ... }`.",
    },
    ErrorDoc {
        code: "E326",
        name: "PurityViolation",
        stage: "Typechecker",
        summary: "`pure` function cannot be `async` or call effectful operations.",
        explanation: "Pure functions must be deterministic and free of side effects.",
        fix_hint: "Remove `pure` if effects are needed, or move side effects to an outer caller.",
    },
    ErrorDoc {
        code: "E327",
        name: "ResumeOutsideHandler",
        stage: "Typechecker",
        summary: "`resume` used outside a `handle` effect handler.",
        explanation: "Resuming a delimited continuation is only valid inside a `handle` arm.",
        fix_hint: "Move `resume(...)` into the handler body for the effect method.",
    },
    ErrorDoc {
        code: "E330",
        name: "LinearResourceLeak",
        stage: "Linearity",
        summary: "Linear variable was not consumed before leaving scope.",
        explanation: "Values of a `linear` type must be passed to a consuming function on every path.",
        fix_hint: "Consume or close the linear handle before returning or exiting the block.",
    },
    ErrorDoc {
        code: "E331",
        name: "LinearUseAfterMove",
        stage: "Linearity",
        summary: "Linear variable used after it was already moved.",
        explanation: "A `linear` value can only be consumed once.",
        fix_hint: "Remove the second use or pass a borrowed/non-linear view instead.",
    },
    ErrorDoc {
        code: "E332",
        name: "LinearBranchMismatch",
        stage: "Linearity",
        summary: "Linear variable consumed on one branch of `if`/`check` but not another.",
        explanation: "All branches of a conditional must leave every outer linear resource in the same consumed or unconsumed state.",
        fix_hint: "Consume the linear value consistently in every branch, or consume it after the conditional.",
    },
    ErrorDoc {
        code: "E333",
        name: "LinearOverwrite",
        stage: "Linearity",
        summary: "Linear variable overwritten before its previous value was consumed.",
        explanation: "Reassigning an unconsumed linear variable would drop the held resource.",
        fix_hint: "Consume the existing linear value before assigning a new one.",
    },
    ErrorDoc {
        code: "E401",
        name: "MissingTargetBlock",
        stage: "Multi-Target",
        summary: "Target-specific function is missing an implementation for an active target.",
        explanation: "A function using `for ts { ... }` / `for go { ... }` / `for rust { ... }` blocks must cover every requested compilation target.",
        fix_hint: "Add the missing `for <target> { ... }` block or narrow `--target`.",
    },
    ErrorDoc {
        code: "E402",
        name: "ConflictingExternalBinding",
        stage: "Multi-Target",
        summary: "External target binding has a conflicting signature.",
        explanation: "Multiple target bindings for the same external symbol declared incompatible parameter or return types.",
        fix_hint: "Align the parameter and return types across every target binding.",
    },
    ErrorDoc {
        code: "E403",
        name: "MissingMethodReceiver",
        stage: "Multi-Target",
        summary: "External `method` or `property` binding requires a receiver parameter.",
        explanation: "Method and property bindings must take at least one parameter representing the receiver instance.",
        fix_hint: "Add the receiver parameter or bind it as `fn` instead of `method`.",
    },
    ErrorDoc {
        code: "E404",
        name: "DuplicateTargetBinding",
        stage: "Multi-Target",
        summary: "Duplicate external binding for the same target.",
        explanation: "The same target language was bound twice for one external symbol.",
        fix_hint: "Keep a single binding per target for each external declaration.",
    },
    ErrorDoc {
        code: "E501",
        name: "HostTypecheckFailed",
        stage: "Host Verification",
        summary: "Host compiler (`tsc`, `go`, or `cargo check`) reported a type error.",
        explanation: "Generated target code failed host compiler verification.",
        fix_hint: "Inspect the mapped source span in the diagnostic or check external binding types.",
    },
    ErrorDoc {
        code: "E502",
        name: "HostToolchainError",
        stage: "Host Verification",
        summary: "Host toolchain (`pnpm`, `tsc`, `go`, `cargo`) could not run or failed to stage dependencies.",
        explanation: "The requested host tool is missing from PATH or dependency installation failed.",
        fix_hint: "Install the host toolchain or pass `--clarity-only` when running `clarity check`.",
    },
    ErrorDoc {
        code: "E601",
        name: "PostconditionFailed",
        stage: "Formal Verification",
        summary: "Function result breaks an `ensure` contract or return refinement.",
        explanation: "The `dvc4` SMT solver found concrete inputs where the returned value violates the declared postcondition.",
        fix_hint: "Inspect the printed counterexample, strengthen `require` preconditions, or fix the function logic.",
    },
    ErrorDoc {
        code: "E602",
        name: "PreconditionFailed",
        stage: "Formal Verification",
        summary: "A call site breaks a callee's `require` contract or parameter refinement.",
        explanation: "The caller can pass arguments that violate a precondition required by the called function.",
        fix_hint: "Guard the call with an `if` / `require` check or adjust the caller's inputs.",
    },
    ErrorDoc {
        code: "E603",
        name: "RecordInvariantFailed",
        stage: "Formal Verification",
        summary: "Record literal violates its declared `where` invariant.",
        explanation: "A constructed record value can fail the predicate declared on its type.",
        fix_hint: "Validate or clamp the field values before constructing the record.",
    },
    ErrorDoc {
        code: "E604",
        name: "ProofFailed",
        stage: "Formal Verification",
        summary: "A `prove` statement does not hold on every execution path.",
        explanation: "The SMT solver constructed a reachable counterexample where the `prove` predicate evaluates to `false`.",
        fix_hint: "Add missing assumptions/guards or fix the calculation before `prove`.",
    },
    ErrorDoc {
        code: "E605",
        name: "DivisionByZero",
        stage: "Formal Verification",
        summary: "Divisor or modulo operand can be zero.",
        explanation: "Clarity statically proves that `/` and `%` never divide by zero.",
        fix_hint: "Add `require divisor != 0`, branch on `divisor == 0`, or use `safeDivide`.",
    },
    ErrorDoc {
        code: "E606",
        name: "UnsafeInteger",
        stage: "Formal Verification",
        summary: "Integer value can leave JavaScript's `Number.MAX_SAFE_INTEGER` range.",
        explanation: "When `--check-js-safe-int` is enabled, integers must remain within `-(2^53 - 1)..=(2^53 - 1)`.",
        fix_hint: "Bound inputs with `require` preconditions so intermediate arithmetic stays in safe JS range.",
    },
    ErrorDoc {
        code: "E607",
        name: "ModelViolated",
        stage: "Model Checker",
        summary: "A reachable state or cycle in a `model` breaks an invariant or temporal property.",
        explanation: "The explicit-state model checker found a trace from the initial state that violates an `invariant`, `always`, or `eventually` property.",
        fix_hint: "Inspect the printed shortest counterexample trace and add or tighten transition guards.",
    },
    ErrorDoc {
        code: "E608",
        name: "ModelBounded",
        stage: "Model Checker",
        summary: "Model state-space exploration hit `maxStates` before finishing an exhaustive proof.",
        explanation: "No counterexample was found within the bound, but unexplored states remain.",
        fix_hint: "Reduce state domain bounds, add `symmetry` groups, or raise `maxStates`.",
    },
    ErrorDoc {
        code: "E609",
        name: "PropertyFailed",
        stage: "Property Engine",
        summary: "A `property` test found and shrunk a failing counterexample.",
        explanation: "Deterministic randomized testing violated a `property` assertion and automatically shrunk the inputs.",
        fix_hint: "Re-run exact failure with `clarity verify <path> --replay <token>` and fix the bug.",
    },
    ErrorDoc {
        code: "E610",
        name: "LoopInvariantFailed",
        stage: "Formal Verification",
        summary: "A loop fails to establish on entry or preserve on each iteration its `invariant`.",
        explanation: "Inductive loop verification requires the invariant to hold before the first iteration and after every loop body step.",
        fix_hint: "Check initial values before the loop and update variables inside the loop body to preserve the invariant.",
    },
    ErrorDoc {
        code: "E611",
        name: "TerminationFailed",
        stage: "Formal Verification",
        summary: "A `decreases` ranking expression does not strictly decrease toward zero.",
        explanation: "Termination proofs require every recursive call or loop iteration to strictly lower a non-negative measure.",
        fix_hint: "Verify the base case, ensure the measure stays `>= 0`, and check recursive arguments.",
    },
    ErrorDoc {
        code: "E612",
        name: "BudgetExceeded",
        stage: "Static Budgets",
        summary: "A static `budget` bound (`allocs`, `steps`, or `stack`) was exceeded or unbounded.",
        explanation: "Static IR analysis computed a worst-case resource count above the declared limit.",
        fix_hint: "Eliminate allocations/loops or raise the declared `budget` clause.",
    },
    ErrorDoc {
        code: "E613",
        name: "ModelSimulationFailed",
        stage: "Simulation",
        summary: "Deterministic chaos simulation of a Clarity model broke an invariant.",
        explanation: "Fault-injected model execution with crashes and scheduling permutations found a failing trace.",
        fix_hint: "Replay the shrunk counterexample using the printed `clarity sim ... --replay <token>` command.",
    },
    ErrorDoc {
        code: "E614",
        name: "ClusterSimulationFailed",
        stage: "Simulation",
        summary: "Built-in distributed cluster simulation broke linearizability or a safety invariant.",
        explanation: "Network partitions, drops, or crash faults exposed a linearizability violation.",
        fix_hint: "Replay with the printed `clarity sim --builtin ... --replay <token>` command.",
    },
    ErrorDoc {
        code: "E615",
        name: "UnitTestFailed",
        stage: "Testing",
        summary: "A `test \"...\"` unit test assertion or host target test suite failed.",
        explanation: "An assertion in `clarity:test` (`assertEqual`, `assertTrue`, `assertSnapshot`, etc.) or a generated TS/Go/Rust test reported a failure.",
        fix_hint: "Inspect the actual vs expected diff or snapshot lines and run `clarity test <path> -k <name>` to iterate quickly.",
    },
];

pub fn all_topics() -> &'static [DocTopic] {
    TOPICS
}

pub fn all_errors() -> &'static [ErrorDoc] {
    ERROR_DOCS
}

pub fn find_topic(query: &str) -> Option<&'static DocTopic> {
    let q = query.trim().to_ascii_lowercase();
    if q.is_empty() {
        return None;
    }
    if let Some(t) = TOPICS.iter().find(|t| t.id == q) {
        return Some(t);
    }
    // Helpful aliases
    let mapped = match q.as_str() {
        "start" | "intro" | "getting-started" => "quickstart",
        "test" | "tests" | "clarity:test" => "testing",
        "clarity:tui" | "terminal" => "tui",
        "clarity:gui" | "desktop" | "chromium" | "electron" | "gpu" => "gui",
        "stdlib" | "json" | "sql" | "http" | "compress" | "zstd" | "snappy" | "regex" | "cbor" | "msgpack" | "blake3" | "kv" | "media" | "telemetry" => "batteries",
        "pg" | "postgres" | "postgresql" | "redis" | "grpc" | "protobuf" | "wire" | "tls" | "https" | "http2" | "h2" | "scram" => "protocols",
        "c" | "cffi" | "extern" | "from-c" => "ffi",
        "derive" | "sqlrow" | "httpapi" | "cli-derive" => "derives",
        "race" | "together" | "async" | "clarity:async" => "concurrency",
        "selfhost" | "compiler" | "editors" | "zed" | "neovim" | "sublime" => "self-hosting",
        "verify" | "smt" | "dvc4" | "proofs" | "contracts" => "formal",
        "effects" | "pure" => "capabilities",
        "error" | "codes" | "errors-index" => "diagnostics",
        "compile" | "elf" | "macho" | "wasm" => "native",
        "commands" | "flags" => "cli",
        "agent" => "agent-guide",
        "editor" | "lsp" | "vscode" => "editor-setup",
        "ci" | "github" | "actions" => "github-action",
        _ => "",
    };
    if !mapped.is_empty() {
        return TOPICS.iter().find(|t| t.id == mapped);
    }
    TOPICS
        .iter()
        .find(|t| t.id.contains(&q) || t.title.to_ascii_lowercase().contains(&q))
}

pub fn find_error(code: &str) -> Option<&'static ErrorDoc> {
    let upper = code.trim().to_ascii_uppercase();
    ERROR_DOCS.iter().find(|e| e.code == upper)
}

pub fn search_docs(query: &str) -> Vec<SearchHit> {
    let q = query.trim().to_ascii_lowercase();
    if q.is_empty() {
        return Vec::new();
    }
    let mut hits = Vec::new();
    for topic in TOPICS {
        let title_l = topic.title.to_ascii_lowercase();
        let sum_l = topic.summary.to_ascii_lowercase();
        let body_l = topic.body.to_ascii_lowercase();
        if topic.id.contains(&q) || title_l.contains(&q) || sum_l.contains(&q) || body_l.contains(&q)
        {
            let snippet = topic
                .body
                .lines()
                .find(|l| l.to_ascii_lowercase().contains(&q))
                .map(|l| l.trim().to_string())
                .unwrap_or_else(|| topic.summary.to_string());
            hits.push(SearchHit {
                kind: "topic",
                id: topic.id.to_string(),
                title: topic.title.to_string(),
                snippet,
            });
        }
    }
    for err in ERROR_DOCS {
        if err.code.to_ascii_lowercase().contains(&q)
            || err.name.to_ascii_lowercase().contains(&q)
            || err.summary.to_ascii_lowercase().contains(&q)
            || err.explanation.to_ascii_lowercase().contains(&q)
            || err.fix_hint.to_ascii_lowercase().contains(&q)
        {
            hits.push(SearchHit {
                kind: "error",
                id: err.code.to_string(),
                title: format!("{} ({})", err.code, err.name),
                snippet: err.summary.to_string(),
            });
        }
    }
    hits
}

fn escape_html(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
}

fn markdown_to_text(md: &str, color: bool) -> String {
    let mut out = String::new();
    let mut in_code = false;
    for line in md.lines() {
        if line.trim_start().starts_with("```") {
            in_code = !in_code;
            if color {
                out.push_str("\x1b[90m------------------------------------------------------------\x1b[0m\n");
            } else {
                out.push_str("------------------------------------------------------------\n");
            }
            continue;
        }
        if in_code {
            if color {
                let _ = writeln!(out, "  \x1b[33m{line}\x1b[0m");
            } else {
                let _ = writeln!(out, "  {line}");
            }
            continue;
        }
        if let Some(h1) = line.strip_prefix("# ") {
            if color {
                let _ = writeln!(out, "\x1b[1;36m{h1}\x1b[0m");
                let _ = writeln!(out, "\x1b[90m{}\x1b[0m", "=".repeat(h1.chars().count()));
            } else {
                let _ = writeln!(out, "{h1}");
                let _ = writeln!(out, "{}", "=".repeat(h1.chars().count()));
            }
        } else if let Some(h2) = line.strip_prefix("## ") {
            if color {
                let _ = writeln!(out, "\x1b[1;34m{h2}\x1b[0m");
            } else {
                let _ = writeln!(out, "{h2}");
            }
        } else if let Some(h3) = line.strip_prefix("### ") {
            if color {
                let _ = writeln!(out, "\x1b[1m{h3}\x1b[0m");
            } else {
                let _ = writeln!(out, "{h3}");
            }
        } else {
            let _ = writeln!(out, "{line}");
        }
    }
    out
}

fn markdown_to_html_body(md: &str) -> String {
    let mut out = String::new();
    let mut in_code = false;
    let mut in_list = false;
    for line in md.lines() {
        if line.trim_start().starts_with("```") {
            if in_list {
                out.push_str("</ul>\n");
                in_list = false;
            }
            if in_code {
                out.push_str("</code></pre>\n");
                in_code = false;
            } else {
                out.push_str("<pre><code>");
                in_code = true;
            }
            continue;
        }
        if in_code {
            out.push_str(&escape_html(line));
            out.push('\n');
            continue;
        }
        if let Some(item) = line.strip_prefix("- ") {
            if !in_list {
                out.push_str("<ul>\n");
                in_list = true;
            }
            let _ = writeln!(out, "<li>{}</li>", escape_html(item));
            continue;
        }
        if in_list {
            out.push_str("</ul>\n");
            in_list = false;
        }
        if let Some(h1) = line.strip_prefix("# ") {
            let _ = writeln!(out, "<h1>{}</h1>", escape_html(h1));
        } else if let Some(h2) = line.strip_prefix("## ") {
            let _ = writeln!(out, "<h2>{}</h2>", escape_html(h2));
        } else if let Some(h3) = line.strip_prefix("### ") {
            let _ = writeln!(out, "<h3>{}</h3>", escape_html(h3));
        } else if !line.trim().is_empty() {
            let _ = writeln!(out, "<p>{}</p>", escape_html(line));
        }
    }
    if in_list {
        out.push_str("</ul>\n");
    }
    if in_code {
        out.push_str("</code></pre>\n");
    }
    out
}

fn wrap_html_document(title: &str, body_html: &str) -> String {
    format!(
        r#"<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width, initial-scale=1" />
<title>{title}</title>
<style>
body {{ font-family: system-ui, -apple-system, sans-serif; max-width: 880px; margin: 0 auto; padding: 28px 20px; line-height: 1.6; color: #0f172a; background: #f8fafc; }}
h1, h2, h3 {{ color: #0f172a; margin-top: 1.4em; }}
pre {{ background: #0f172a; color: #e2e8f0; padding: 14px 16px; border-radius: 10px; overflow-x: auto; }}
code {{ font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 0.92em; }}
.card {{ background: #ffffff; border: 1px solid #e2e8f0; border-radius: 12px; padding: 16px 20px; margin: 14px 0; }}
</style>
</head>
<body>
{body_html}
</body>
</html>
"#,
        title = escape_html(title)
    )
}

pub fn render_topic(topic: &DocTopic, format: DocsFormat, color: bool) -> String {
    match format {
        DocsFormat::Markdown => topic.body.to_string(),
        DocsFormat::Text => markdown_to_text(topic.body, color),
        DocsFormat::Html => wrap_html_document(
            &format!("Clarity Docs: {}", topic.title),
            &markdown_to_html_body(topic.body),
        ),
    }
}

pub fn render_error(err: &ErrorDoc, format: DocsFormat, color: bool) -> String {
    let md = format!(
        "# {} ({})\n\n- Stage: {}\n- Summary: {}\n\n## Explanation\n\n{}\n\n## How to Fix\n\n{}\n",
        err.code, err.name, err.stage, err.summary, err.explanation, err.fix_hint
    );
    match format {
        DocsFormat::Markdown => md,
        DocsFormat::Text => markdown_to_text(&md, color),
        DocsFormat::Html => wrap_html_document(
            &format!("Clarity Error {}", err.code),
            &markdown_to_html_body(&md),
        ),
    }
}

pub fn render_index(format: DocsFormat, color: bool) -> String {
    let mut md = String::new();
    md.push_str("# Clarity Offline Documentation and Guide\n\n");
    md.push_str("Run `clarity docs <topic>` or `clarity docs <E-code>` to inspect any section offline.\n\n");
    md.push_str("## Guide Topics\n\n");
    for topic in TOPICS {
        let _ = writeln!(
            md,
            "- `{:<14}` [{}] {} ({})",
            topic.id, topic.category, topic.title, topic.summary
        );
    }
    let _ = writeln!(
        md,
        "\n## Error Code Encyclopedia ({} codes: E101 to E615)\n",
        ERROR_DOCS.len()
    );
    md.push_str("Use `clarity docs E601` or `clarity docs --search <query>` to look up diagnostics.\n\n");
    md.push_str("## Examples\n\n");
    md.push_str("```bash\n");
    md.push_str("clarity docs quickstart\n");
    md.push_str("clarity docs testing\n");
    md.push_str("clarity docs gui\n");
    md.push_str("clarity docs E601\n");
    md.push_str("clarity docs --search chromium\n");
    md.push_str("clarity docs --all --format html --out clarity-handbook.html\n");
    md.push_str("clarity learn\n");
    md.push_str("```\n");
    match format {
        DocsFormat::Markdown => md,
        DocsFormat::Text => markdown_to_text(&md, color),
        DocsFormat::Html => wrap_html_document("Clarity Documentation", &markdown_to_html_body(&md)),
    }
}

pub fn render_list(format: DocsFormat, color: bool) -> String {
    let mut md = String::new();
    md.push_str("# Clarity Bundled Topics and Error Codes\n\n## Topics\n\n");
    for t in TOPICS {
        let _ = writeln!(md, "- `{}`: {} ({})", t.id, t.title, t.summary);
    }
    md.push_str("\n## Error Codes\n\n");
    for e in ERROR_DOCS {
        let _ = writeln!(md, "- `{}` [{}]: {}", e.code, e.stage, e.summary);
    }
    match format {
        DocsFormat::Markdown => md,
        DocsFormat::Text => markdown_to_text(&md, color),
        DocsFormat::Html => wrap_html_document("Clarity Docs Index", &markdown_to_html_body(&md)),
    }
}

pub fn render_all(format: DocsFormat, color: bool) -> String {
    let mut md = String::new();
    md.push_str("# Clarity Complete Offline Handbook\n\n");
    for t in TOPICS {
        md.push_str(t.body);
        md.push_str("\n\n");
    }
    md.push_str("# Error Code Encyclopedia\n\n");
    for e in ERROR_DOCS {
        let _ = writeln!(
            md,
            "## {} ({}) [{}]\n\n{}\n\nFix: {}\n",
            e.code, e.name, e.stage, e.explanation, e.fix_hint
        );
    }
    match format {
        DocsFormat::Markdown => md,
        DocsFormat::Text => markdown_to_text(&md, color),
        DocsFormat::Html => {
            wrap_html_document("Clarity Complete Handbook", &markdown_to_html_body(&md))
        }
    }
}

pub fn cmd_docs(args: &[String]) -> Result<(), String> {
    let mut query: Option<String> = None;
    let mut list_all = false;
    let mut show_all = false;
    let mut search: Option<String> = None;
    let mut format = DocsFormat::Text;
    let mut out_file: Option<PathBuf> = None;
    let mut no_color = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--list" | "-l" => list_all = true,
            "--all" => show_all = true,
            "--search" | "-s" => {
                i += 1;
                search = Some(
                    args.get(i)
                        .ok_or_else(|| "Missing query for --search".to_string())?
                        .clone(),
                );
            }
            "--format" | "-f" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "Missing value for --format".to_string())?;
                format = DocsFormat::parse(val)?;
            }
            "--out" | "-o" => {
                i += 1;
                out_file = Some(PathBuf::from(
                    args.get(i)
                        .ok_or_else(|| "Missing path for --out".to_string())?,
                ));
            }
            "--no-color" => no_color = true,
            "-h" | "--help" => {
                println!(
                    "Usage: clarity docs [topic|E-code] [--list] [--search <query>] [--all] [--format text|markdown|html] [--out <file>] [--no-color]"
                );
                return Ok(());
            }
            arg if arg.starts_with('-') => {
                return Err(format!("Unknown option '{arg}' for 'clarity docs'."));
            }
            arg => query = Some(arg.to_string()),
        }
        i += 1;
    }

    let color = !no_color && out_file.is_none() && io::stdout().is_terminal();

    let rendered = if let Some(ref q) = search {
        let hits = search_docs(q);
        let mut md = format!("# Search results for `{q}` ({} match(es))\n\n", hits.len());
        if hits.is_empty() {
            md.push_str("No matching topics or error codes found. Run `clarity docs --list` to browse all entries.\n");
        } else {
            for h in hits {
                let _ = writeln!(md, "- [{}] `{}`: {} ({})", h.kind, h.id, h.title, h.snippet);
            }
        }
        match format {
            DocsFormat::Markdown => md,
            DocsFormat::Text => markdown_to_text(&md, color),
            DocsFormat::Html => wrap_html_document(
                &format!("Clarity Docs Search: {q}"),
                &markdown_to_html_body(&md),
            ),
        }
    } else if show_all {
        render_all(format, color)
    } else if list_all {
        render_list(format, color)
    } else if let Some(ref q) = query {
        if let Some(err) = find_error(q) {
            render_error(err, format, color)
        } else if let Some(topic) = find_topic(q) {
            render_topic(topic, format, color)
        } else {
            return Err(format!(
                "No documentation topic or error code matches '{q}'. Run 'clarity docs --list' or 'clarity docs --search {q}'."
            ));
        }
    } else {
        render_index(format, color)
    };

    if let Some(path) = out_file {
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent)
                .map_err(|e| format!("Failed to create directory for '{}': {e}", path.display()))?;
        }
        fs::write(&path, &rendered)
            .map_err(|e| format!("Failed to write documentation to '{}': {e}", path.display()))?;
        println!("Wrote Clarity documentation to {}", path.display());
    } else {
        print!("{rendered}");
    }
    Ok(())
}
