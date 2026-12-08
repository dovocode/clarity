# Clarity

**Clarity** (`.clarity`) is a statically type-safe programming language that reads like plain English with familiar punctuation (`{}`, `()`, `:`, `,`, `.`). Its single-binary Rust compiler (`clarity`) transpiles Clarity projects into idiomatic, runnable **TypeScript**, **Go**, and **Rust** projects.

## Key Properties

- **Plain-English `neverthrow`-style railway by default (zero runtime deps)**: Clarity has no exceptions (`throw`/`try-catch`) and no panicking lookups or parsers. Fallible functions return `Result of T or E` (`returning T or fails with E`) and compose in plain English (`then try`, `then transform`, `on error transform`, `on error recover`, `or error`, `or default`, `or fail`, `all ok of`).
  - **TypeScript** emits a self-contained `Result<T, E>` (`Ok`/`Err`/`ok`/`err`/`fromThrowable`/`Result.combine`) in `src/_clarity_runtime.ts` with zero external runtime dependencies.
  - **Go** emits generic `clarityrt.Result[T, E]` with matching combinators (`Map`, `AndThen`, `MapErr`, `OrElse`, `Combine`).
  - **Rust** emits native `std::result::Result<T, E>`.
- **Borrow-proof by design**:
  - Both the Clarity compiler and generated Rust crates enforce `#![forbid(unsafe_code)]`.
  - Records and choices are immutable value types (`record with { field: value }`); locals are immutable unless declared `let mutable`.
  - Lambdas cannot mutate captured outer variables (`E316`).
  - Collections cannot be mutated while iterated over (`E318`).
  - Opaque external handles are affine move-checked (`E317`): `borrowed` parameters lend without moving, while consuming uses prevent use-after-move before `rustc` runs.
  - Rust codegen uses liveness counts to move Clarity values directly on their last use.
- **Everything statically type-checked end-to-end (zero type redeclaration, zero `any`)**:
  - Declare package versions and devDependencies cleanly in `clarity.toml` (`[dependencies.*]`, `[dev-dependencies.typescript]`) or in native `package.json`, `go.mod`, and `Cargo.toml` files; import directly in `.clarity` (`use typescript "hono" { Hono }`, `use go "net/http" as http`, `use rust "tiny_http" as tiny_http`).
  - Plain-English decorators (`mark as`, `handle`, `apply`, `inject ... using ...`, `param: Type from ...`), action-first fluent calls (`call status(200) on response then send(body)`), single-line `=>` match arms, static named arguments (`E307`), and lazy cross-target async generators (`async define generator ... emitting T`, `yield`, `yield all`, `for each await`, `Stream of T`) keep code readable at a glance.
  - `clarity check` verifies Clarity types, borrow-proof rules, **and** cached host type checkers (`tsc --noEmit --strict`, `go build`/`go vet`, `cargo check`) by default—mapping host errors (`E501`) directly back to `.clarity` source lines (use `--clarity-only` to skip host tools).

## Plain-English Railway Reference

| Clarity (Plain English) | Dot Alias | TypeScript (`_clarity_runtime`) | Go (`clarityrt`) | Rust (`std`) |
|---|---|---|---|---|
| `ok(v)` / `error(e)` | — | `ok(v)` / `err(e)` | `clarityrt.Ok` / `Err` | `Ok(v)` / `Err(e)` |
| `r is ok` / `r is error` | — | `r.isOk()` / `r.isErr()` | `r.IsOk()` / `r.IsErr()` | `r.is_ok()` / `r.is_err()` |
| `r then try fn` | `r.and_then(fn)` | `r.andThen(fn)` | `clarityrt.AndThen(r, fn)` | `r.and_then(fn)` |
| `r then transform fn` | `r.map(fn)` | `r.map(fn)` | `clarityrt.Map(r, fn)` | `r.map(fn)` |
| `r on error transform fn` | `r.map_error(fn)` | `r.mapErr(fn)` | `clarityrt.MapErr(r, fn)` | `r.map_err(fn)` |
| `r on error recover fn` | `r.or_else(fn)` | `r.orElse(fn)` | `clarityrt.OrElse(r, fn)` | `r.or_else(fn)` |
| `r or default fallback` | `r.unwrap_or(fallback)` | `r.unwrapOr(fallback)` | `r.UnwrapOr(fallback)` | `r.unwrap_or(fallback)` |
| `r or fail` | — | early `return err(...)` | early `return clarityrt.Err(...)` | `r?` |
| `opt or error e` | `opt.ok_or(e)` | `clarityOptionOkOr(opt, e)` | `clarityrt.OptionOkOr(opt, e)` | `opt.ok_or(e)` |
| `all ok of list` | `combine(list)` | `Result.combine(list)` | `clarityrt.Combine(list)` | `.into_iter().collect()` |

## CLI Usage

```bash
# Scaffold a new project
cargo run -- init my-app

# Full static type check (Clarity + cached tsc / go build+vet / cargo check)
cargo run -- check examples/order-calculator --target all
cargo run -- check examples/http-ts-nestjs --target ts

# Fast front-end-only check (skips host compilers)
cargo run -- check examples/order-calculator --target all --clarity-only

# Transpile to TypeScript, Go, and Rust
cargo run -- build examples/order-calculator --target all --out ./build

# Build and execute a target directly
cargo run -- run examples/order-calculator --target ts
cargo run -- run examples/order-calculator --target go
cargo run -- run examples/order-calculator --target rust
```

## Examples

See [docs/AGENT_GUIDE.md](docs/AGENT_GUIDE.md) for a complete cookbook aimed at AI coding agents and developers.

### Multi-Target & Package Interop
- `examples/order-calculator`: Multi-file project (`main.clarity` + `pricing.clarity`) using plain-English `neverthrow` railways, records, tagged choices, exhaustive `match`, maps, lists, and real third-party slug packages (`slugify` on npm, `github.com/gosimple/slug` in Go, `slug` on crates.io).
- `examples/url-inspector`: Target-specific implementation blocks (`for typescript`, `for go`, `for rust`), opaque external types, constructors, methods, properties, and fallible boundary error conversion across `node:url`, `net/url`, and the `url` Rust crate.
- `examples/go-stdlib-demo`: Single-target Go program using `strings` and `net/url` directly, proving Clarity rejects unbound targets (`--target rust` / `--target ts`) with `E401`.

### HTTP Servers (TypeScript, Go, Rust)
- `examples/http-ts-hono`: Pure `.clarity` HTTP server using **Hono** (`hono` + `@hono/node-server`) with inferred types.
- `examples/http-ts-express`: Pure `.clarity` HTTP server using **Express 5** with dependencies & `@types/express` loaded automatically from a native `package.json`.
- `examples/http-ts-nestjs`: Pure `.clarity` **NestJS 11** server (`mark as`, `handle`, `inject ... using ...`, `from ...`, `async`/`await`, dependencies in `clarity.toml`, zero handwritten `.ts`).
- `examples/http-go-stdlib`: Pure `.clarity` HTTP server using Go stdlib **`net/http`** (`ServeMux`) with `go doc` type inference.
- `examples/http-go-chi`: Pure `.clarity` HTTP server using Go **`github.com/go-chi/chi/v5`** with `go doc` type inference.
- `examples/http-rust-tiny-http`: Pure `.clarity` HTTP server using Rust **`tiny_http`** with inferred crate calls.
- `examples/http-rust-axum`: Async Rust **Axum 0.8 + Tokio** server powered by a Clarity-transpiled `#![forbid(unsafe_code)]` domain crate.

## Testing

```bash
# Compiler unit, diagnostic, and borrow-proof tests
cargo test --test compiler_tests

# End-to-end compilation & execution parity across Node/TS, Go, and Rust
cargo test --test e2e_targets -- --nocapture

# End-to-end live HTTP server verification (Hono, Express, NestJS, net/http, chi, tiny_http, Axum)
cargo test --test e2e_http_servers -- --nocapture

# Full test suite + strict clippy
cargo test && cargo clippy --all-targets -- -D warnings
```
