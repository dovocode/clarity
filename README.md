# Clarity

**Clarity** (`.clarity`) is a statically type-safe, readable-at-a-glance programming language whose zero-dependency Rust compiler (`#![forbid(unsafe_code)]`) compiles directly to **native Linux x86_64 ELF64**, **WebAssembly 1.0 (`.wasm`)**, **TypeScript**, **Go**, and **Rust** with zero external runtime dependencies.

## Try a rule change

```bash
cargo run -- run examples/plain-english/showcase.clarity --target ts
cargo run -- run examples/plain-english/checkout.clarity --target go
cargo run -- check examples/plain-english/checkout.clarity --target all
```

Try changing `is above 200` to `is at least 200` in a copy of [showcase.clarity](examples/plain-english/showcase.clarity).

```bash
before=examples/plain-english/showcase.clarity
after="$(mktemp -d)/showcase.clarity"
sed 's/is above 200/is at least 200/' "$before" > "$after"
cargo run -- diff "$before" "$after"
cargo run -- run "$after" --target ts
```

The diff shows that 200 now passes the filter. The examples at 199 and 201 stay the same. In the output, `checkout:200ms` now appears first.

```clarity
record Event {
    service: Text
    latencyMs: Integer
    ok: Boolean
}

function slowErrors(events: List of Event) returns List of Text {
    return from events
        where not ok
        where latencyMs is above 200
        take 3
        select "{service}:{latencyMs}ms"
}
```

The compiler checks every field and condition. The scan stops at the third matching event. For records with a public subset of fields, use a typed projection.

```clarity
record Summary {
    service: Text
    latencyMs: Integer
}

function slowest(events: List of Event) returns List of Summary {
    return from events
        order by latencyMs descending
        take 2
        select Summary { service, latencyMs }
}
```

### Handle errors and release resources

```clarity
async function checkout(order: Order) returns Text or error Text {
    require order.cents is positive otherwise fail with "invalid amount"
    always releaseStock(order.id)
    always finish(order.id)

    let payment = await chargeCard(order.cents) or fail
    return payment
}
```

Cleanup runs in reverse order on success and failure. See the [language guide](docs/AGENT_GUIDE.md) for typed errors, retry safety, deadline behavior and bounded concurrency.

### Real HTTP Frameworks (NestJS, Express, Hono, Go Chi, Go `net/http`, Rust `tiny_http`, Axum)
```clarity
from "./orders" use { lookupOrderText }

from typescript "hono" use { Hono }
from typescript "@hono/node-server" use { serve }

public function createApp() {
    let app = new Hono()

    app.get("/health") with (ctx) {
        return ctx.text("ok", 200)
    }

    app.get("/orders/:id") with (ctx) {
        let orderId: Text = ctx.req.param("id")
        check lookupOrderText(orderId) {
            when ok(body) => return ctx.text(body, 200)
            when error(invalidId(raw)) => return ctx.text("Invalid order id: {raw}", 400)
            when error(notFound(id)) => return ctx.text("Order {id} not found", 404)
        }
    }

    return app
}
```

### Pull-for-Pull Cold Lazy Async Streams Across TS, Go & Rust
```clarity
async function formatLabel(tag: Text, num: Integer) returns Text {
    return "{tag}#{num}"
}

stream function orderSteps(orderId: Integer) emitting Text {
    let header = await formatLabel("order", orderId)
    emit "{header}:received"
    emit "{header}:shipped"
}

async function main() {
    await for step in orderSteps(42) {
        print(step)
    }
}
```

## Key Features

- **Zero-Dependency Native & WebAssembly Compiler + Proof-Carrying Binaries (`clarity compile` / `clarity inspect`)**: Lowers Clarity to a typed SSA MIR, runs classical SSA optimizations plus `dvc4` proof-guided check elimination & branch pruning, supports opt-in Alive2-style SMT translation validation (`--verify-opt` / `--cert`), hashes canonical AST/IR with pure-Rust BLAKE3, and emits standalone Linux `x86_64` / `AArch64` ELF64, macOS Apple Silicon Mach-O, Windows PE64, and WebAssembly 1.0 `.wasm` executables with embedded proof certificates (`PT_NOTE` `CLARITY` / `clarity.proof`) and zero LLVM, zero `cc`/`as`/`ld`, and zero libc. Verify any shipped binary offline with `clarity inspect <binary>`.
- **Resumable Algebraic Effects (`handle` / `resume`)**: First-class delimited continuations across all 5 targets (native `x86_64`, WebAssembly, TypeScript, Go, and Rust) supporting zero-shot abort, one-shot intercept/transform, and multi-shot `resume` (e.g., `resume(true) + resume(false)`) via selective CPS lowering with zero overhead when unused.
- **Formal Verification & Built-in Prover (`dvc4`)**: Prove refinement types (`where`), `require`/`ensure` contracts, record `invariant`s, loop `invariant`s (`while`, `for each`), list/array theory (`size of`, `append`, `from ... take`, `item ... or default`), inline `prove` assertions, declarative `model` state machines (BFS safety, deadlock freedom, iterative Tarjan SCC liveness with weak/strong fairness, Mermaid diagrams, TS/Go/Rust state-machine codegen, and `--conformance` target test harness generation), formal semantic diffs (`clarity diff --prove`), runtime capability handlers (`capability`, `pure`, `uses`, `provide`, `handle`/`resume`), and deterministic shrinking `property` tests (`Integer`, `Boolean`, `Text`, `List`, `optional`, `record`, `choice`) with `clr1_...` replay tokens. Backed by Clarity's zero-dependency `#![forbid(unsafe_code)]` CDCL(T) + Simplex + QF_ALIA prover `dvc4` (also available as a standalone SMT-LIB2 binary `dvc4`) plus optional external `z3` / `cvc5` via `--solver`.
- **Plain English**. Use `function`, `returns`, `Integer`, `Float`, `Boolean`, `List of T`, `optional T` and `T or error E`. Earlier aliases remain valid.
- **Review a change**. `clarity diff` compares native Clarity and translates TypeScript, Go and Rust. Single numeric comparisons show boundary examples. Check the original source for unsupported changes or when both versions translate to the same lines. Use `--context`, `--prod-only`, `--no-imports` and `--full` to adjust the view.
- **Automatic Target-Idiomatic Casing**: One canonical single-token name (`lookupOrderText`, `OrderError`) compiles natively to `lookupOrderText`/`OrderError` in TypeScript, `LookupOrderText`/`OrderError` in Go, and `lookup_order_text`/`OrderError` in Rust.
- **Deep Pattern Matching**: Tabular `check` arms (`when pat if guard => body`, `else => body`) across `Result`, `optional`, `choice`, `record`, `List` (`[]`, `[a, b]`, `[first, then rest]`), literals, `or`-patterns, and `if` guards — backed by a Maranget usefulness matrix for exact missing-case (`E310`) and unreachable-arm (`E311`) errors.
- **Flat, Panic-Free Error Handling**: `return`, `fail with`, `or fail`, `or fail with`, `or fail using`, `or default`, and `or return` eliminate exceptions and deeply nested callbacks.
- **Full End-to-End Static Verification (`clarity check`)**: Runs Clarity's static checks plus cached `tsc --strict`, `go build`/`go vet`, and `cargo check`, mapping host compiler errors (`E501`) back to `.clarity` source lines.
- **Built-In Testing Framework (`test "..."` + `clarity:test` + `clarity test`)**: First-class `test` declarations with tags, `skip`, rich assertions, and line-diff `assertSnapshot`, cached incrementally by BLAKE3 hash and executable across Clarity's built-in runtime, TypeScript (`node:test`), Go (`go test`), and Rust (`cargo test`), plus `--junit` XML export alongside SMT contracts, models, properties, and static budgets.
- **Built-In Terminal & Graphical UI Libraries (`clarity:tui` + `clarity:gui`)**: Zero-dependency declarative TUI (`panel`, `row`, `column`, `table`, `list`, `tabs`, `progress`, raw TTY loop, headless `stepApp`/`renderText`) and cross-platform GUI (`window`, `card`, `button`, `input`, `checkbox`, `select`, `slider`, `table`, `barChart`) using native OS bindings by default (Linux GTK3/Tk, macOS Cocoa/AppKit, Windows WinForms) with opt-in Chromium `--app` and Electron desktop shells over a token-authenticated loopback bridge, supported across Clarity, TypeScript, Go, and Rust.
- **Bundled Offline Docs & Interactive Curriculum (`clarity docs` / `clarity guide` + `clarity learn`)**: Complete offline guide, embedded repository docs, full `E101` to `E615` diagnostic encyclopedia, full-text search, text/Markdown/HTML export, and a 12-lesson interactive `clarity learn` tutorial verified live by the real Clarity compiler, test runner, and `dvc4` SMT/model checker.
- **Zero External Runtime Dependencies & `#![forbid(unsafe_code)]`**: Generated TypeScript, Go, and Rust projects bundle tiny self-contained runtimes with no external runtime libraries.

## CLI Quick Start

```bash
# Create a new project
cargo run -- init my-app

# Migrate an existing TypeScript, Go, or Rust codebase (or single file) to Clarity
cargo run -- migrate ./my-ts-app --out ./my-clarity-app --report --verify
cargo run -- migrate ./my-go-app --from go --dry-run
cargo run -- migrate ./my-rust-crate --from rust --out ./my-clarity-crate

# Review TypeScript, Go, or Rust code and Git diffs in Clarity syntax
cargo run -- diff                          # working tree diff in Clarity syntax
cargo run -- diff main...HEAD              # PR/branch diff (ordered by category with moved blocks folded)
cargo run -- diff main...HEAD --prod-only --no-imports  # focus only on production logic changes
cargo run -- diff main...HEAD --full       # raw uncollapsed Clarity diff
cargo run -- diff --staged --format html --out review.html
cargo run -- diff old.rs new.rs            # compare two files (or use with `git difftool -y -x 'clarity diff'`)
cargo run -- review src/pricing.ts --side-by-side
cargo run -- lsp                           # start Clarity Language Server (stdio JSON-RPC)

# Type-check Clarity + host compilers (tsc --strict, go build/vet, cargo check)
cargo run -- check examples/order-calculator --target all

# Formally verify contracts, refinement types, loop invariants, state-machine models, and properties with dvc4
cargo run -- verify examples/formal-verification --solver dvc4 --conformance ./conformance
cargo run -- check examples/formal-verification --target all --verify

# Prove refactor equivalence or find exact diverging inputs on a diff
cargo run -- diff old.clarity new.clarity --prove

# Run the standalone dvc4 SMT-LIB2 theorem prover binary directly
cargo run --bin dvc4 -- --in < query.smt2

# Compile directly to a proof-carrying native Linux x86_64 ELF64 binary and WebAssembly 1.0 module
cargo run -- compile examples/formal-verification -o ./fv-native --emit-wasm ./fv.wasm --verify-opt
./fv-native
cargo run -- inspect ./fv-native
cargo run -- inspect ./fv.wasm

# Build generated TypeScript, Go, and Rust outputs
cargo run -- build examples/order-calculator --target all --out ./build

# Run directly on the built-in Clarity runtime or any target (native ELF64, Wasm, TS, Go, or Rust)
cargo run -- run examples/testing-showcase
cargo run -- run examples/formal-verification --target native
cargo run -- run examples/formal-verification --target wasm
cargo run -- run examples/order-calculator --target ts
cargo run -- run examples/order-calculator --target go
cargo run -- run examples/order-calculator --target rust

# Run unit tests, SMT contracts, models, and properties across Clarity, TypeScript, Go, and Rust
cargo run -- test examples/testing-showcase
cargo run -- test examples/testing-showcase --target all --junit test-results.xml

# Browse bundled offline docs, search topics, look up any E101..E615 code, or launch interactive lessons
cargo run -- docs
cargo run -- docs gui
cargo run -- docs E601
cargo run -- docs --search chromium
cargo run -- learn
```

## GitHub Action (PR & Codebase Clarity Diff)

Drop `uses: dovocode/clarity@main` into `.github/workflows/clarity-diff.yml` in any TypeScript, Go, or Rust repository to post sticky Clarity PR diff comments, populate the Actions Job Summary, and upload the interactive HTML diff viewer as an artifact:

```yaml
name: Clarity Diff Review
on: [pull_request]
permissions:
  contents: read
  pull-requests: write
jobs:
  clarity-diff:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
        with:
          fetch-depth: 0
      - uses: dovocode/clarity@main
```

See [docs/GITHUB_ACTION.md](docs/GITHUB_ACTION.md) for full options (`mode: review`, language filtering, custom ranges, and outputs).

## Batteries-Included Zero-Dependency Standard Library (`clarity:*`) & Zero-Linker C FFI

All 17 built-in modules (`clarity:test`, `clarity:tui`, `clarity:gui`, plus 14 battery modules) are implemented in pure `#![forbid(unsafe_code)]` Rust with zero external crates and execute identically across Clarity's interpreter, direct-native `clarity compile` binaries (Linux x86_64 ELF64, Linux ARM64 ELF64, macOS ARM64 Mach-O, Windows PE32+, and WebAssembly), TypeScript, Go, and Rust:

- **Core & Data**: `clarity:json` (RFC 8259 + Pointer + Merge Patch), `clarity:sql` (embedded relational SQL with `UPDATE`, `DELETE`, `JOIN`/`LEFT JOIN`, `GROUP BY` aggregates, B-Tree / `UNIQUE` secondary indexes, `EXPLAIN`, transactions, and CRC-32 ACID WAL crash recovery across Rust, TypeScript, and Go), `clarity:data` (TOML, YAML, CSV, RFC 8949 CBOR, MessagePack, Base64, Hex, SHA-256, HMAC-SHA256, BLAKE3-256, CRC-32, line diff, fuzzy search, Markdown-to-HTML, syntax highlighting), `clarity:kv` (TTL + file persistence).
- **Network, Security & Wire Protocols**: `clarity:tls` (pure-Rust RFC 8446 TLS 1.3 with constant-time bitsliced `TLS_AES_128_GCM_SHA256`, `TLS_AES_256_GCM_SHA384`, and `TLS_CHACHA20_POLY1305_SHA256`, branchless GHASH, X25519 ECDHE, HKDF-SHA256/SHA384, bidirectional HelloRetryRequest, Mutual TLS 1.3 `connectMtls`/`httpsFetchMtls`, RFC 5280 X.509 v3 chain verification with Ed25519, ECDSA P-256/P-384, RSA PKCS#1 v1.5, RSA-PSS, `directoryName` constraints, RFC 6125 wildcard/IP SAN matching, RFC 6960 OCSP + RFC 5280 CRL `checkRevocation`, OS root CAs, ALPN, and full TypeScript/Go target parity including constant-time Go Poly1305), `clarity:http` (router, loopback, HTTP/1.1, chunked HTTPS, RFC 9113 HTTP/2 over cleartext `h2c` and verified TLS 1.3 `h2s` with ALPN `"h2"` + RFC 7541 Huffman HPACK client/server across Rust, TypeScript `node:http2`, and Go, plus JSON-RPC 2.0), `clarity:pg` (real TCP PostgreSQL v3.0 wire protocol with RFC 5802 SCRAM-SHA-256 auth + SQL-backed TCP test servers across Rust, TypeScript, and Go), `clarity:redis` (real TCP RESP2 wire protocol + TCP test server across Rust, TypeScript, and Go), `clarity:grpc` (Protobuf binary codec + 5-byte gRPC LPM + loopback/TCP/HTTP/2 RPC with `grpc-status` trailers).
- **Systems, Media & Concurrency**: `clarity:async` (deterministic virtual clock, `raceTwo`, `raceWithTimeout`, `parallelAll`), `clarity:compress` (Deflate, Zlib, Gzip, full RFC 8878 Zstandard compressed-block decoding across Rust, TypeScript, and Go, Snappy, LZ4, TAR, ZIP), `clarity:regex` (linear-time ReDoS-safe PikeVM), `clarity:media` (RGBA canvas, PNG/SVG, WAV audio, color/WCAG, math), `clarity:telemetry` (trace spans + Prometheus export).
- **Quad-Platform Zero-Linker Native C FFI & Language Productivity**: Declarative `from c "<lib>" { record ...; function ... }` supports signed 32-bit `Int32`/`CInt` (`int32_t`/`int` with sign-extended returns, struct fields, and callback parameters), C-layout structs (by value and nested), W^X AOT C-to-Clarity function-pointer callbacks (including `qsort`), variadic C functions (`...`, e.g. `snprintf`), and direct C memory intrinsics (`c_read_i64`, `c_write_i64`, `c_read_f64`, `c_write_f64`, `c_read_u8`, `c_write_u8`, `c_read_cstr`) across dynamic ELF64 (Linux x86_64 and ARM64), signed dynamic Mach-O (macOS Apple Silicon ARM64 with `__DATA,__got`, `LC_DYLD_INFO_ONLY` bind opcodes, Apple stack-variadic ABI, and `LC_CODE_SIGNATURE`), multi-DLL PE32+ (Windows x64, including live `WS2_32.dll` `serveHttpOnce`), and Wasm (`__indirect_function_table` + linear-memory structs and `va_list`) with zero external linker and zero helper C files while preserving uniform `Integer` `main()` exit codes and embedded proof certificates across all five formats, alongside `derives Eq, Show, Json, SqlRow, Cli, HttpApi`, structured `race { ... }` concurrency, `linear` single-use types, and `clarity:gui` GPU canvas + spring physics + headless PNG rasterization.

## Editor Support (VS Code, Zed, Neovim, Sublime & Built-in LSP)

- **Multi-Editor Packages (`editors/`)**: [editors/README.md](editors/README.md) bundles grammars, syntax rules, and LSP integration for **VS Code** (`editors/vscode/`), **Zed** (`editors/zed/`), **Neovim** (`editors/neovim/`), and **Sublime Text** (`editors/sublime/`).
- **Built-in Language Server**: `clarity lsp` (zero external dependencies, `#![forbid(unsafe_code)]`) providing live multi-file diagnostics, hover, cross-module go-to-definition, document outline, autocomplete, transfer-error quick fixes, and semantic tokens.
- See [docs/EDITOR_SETUP.md](docs/EDITOR_SETUP.md) for VS Code, Cursor, Zed, Neovim, Sublime, Helix, and Shiki setup.

## Self-Hosting Compiler & Examples Included

- `compiler/`: **Clarity-in-Clarity self-hosting compiler** (`clarity-selfhost`) implementing tokenization, parsing, static purity/return checking, SSA IR lowering, TypeScript/Go/Rust emission, BLAKE3 content hashing, and `dvc4`-proved contracts (`clarity test compiler --target all`).
- `examples/batteries-showcase`: End-to-end showcase of all 13 `clarity:*` battery modules, wire protocols (`pg`, `redis`, `grpc`), `derives`, `race`, and GPU GUI canvas/spring/PNG running across Clarity, TypeScript, Go, and Rust.
- `examples/testing-showcase`: First-class `test "..."` blocks, `clarity:test` assertions and snapshots, `property` tests, and `dvc4` `ensure` contracts running across Clarity, TypeScript, Go, and Rust
- `examples/tui-dashboard`: Declarative `clarity:tui` cluster operations dashboard with interactive Elm-style loop and headless `stepApp`/`renderText` tests
- `examples/gui-studio`: Declarative `clarity:gui` release studio using native OS bindings by default with opt-in Chromium `--app` and Electron options and headless `stepApp`/`renderTree`/`renderHtml` tests
- `examples/formal-verification`: Refinement types, static `ensure` contracts, record invariants, inductive loop invariants, list/array length proofs, refinement-aware Maranget exhaustiveness, declarative `model Airlock` with Tarjan SCC liveness proofs + TS/Go/Rust codegen & conformance harnesses, runtime capability handlers (`capability`/`uses`/`provide`), and shrinking `property` tests verified by `dvc4`
- `examples/order-calculator` — Multi-file pricing engine with deep pattern matching, `or fail using`, and cross-target `slugify` bindings (TS, Go, Rust)
- `examples/url-inspector` — Multi-target URL parser with `for target` branching and `or return` (TS, Go, Rust)
- `examples/go-stdlib-demo` — Direct Go stdlib interop
- `examples/http-ts-nestjs` — Pure Clarity NestJS server with `marked with` / `handling` / `needs ... using` DI
- `examples/http-ts-express` — Express HTTP server with trailing callback blocks
- `examples/http-ts-hono` — Hono HTTP server with flat deep `error(invalidId(raw))` / `error(notFound(id))` matching
- `examples/http-go-chi` & `examples/http-go-stdlib` — Go Chi and `net/http` servers
- `examples/http-rust-tiny-http` & `examples/http-rust-axum` — Rust `tiny_http` and Axum servers
- `examples/rust-diff-review`, `examples/ts-diff-review`, & `examples/go-diff-review` — Non-Clarity Rust, TypeScript, and Go before/after files with interactive HTML Clarity diffs (`Clarity` / `Original` / `Side by side` toggle)
- `examples/rust-diff-tough`, `examples/ts-diff-tough`, & `examples/go-diff-tough` — Complex real-world Rust (circuit breaker + rate limiter), TypeScript (async streaming webhook dispatcher + retry pipeline), and Go (job scheduler + lease manager) interactive HTML Clarity diffs

See [docs/AGENT_GUIDE.md](docs/AGENT_GUIDE.md) for the complete syntax and diagnostics reference.
