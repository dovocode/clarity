# Clarity Agent & Developer Guide

This guide teaches AI coding agents and developers how to write idiomatic, borrow-proof **Clarity** (`.clarity`) code and integrate native **TypeScript**, **Go**, and **Rust** packages — with **automatic type inference (no manual type redeclaration per dependency)** — including 7 working HTTP servers.

---

## 1. Core Language Cheat Sheet

### Types
- Primitives: `Text`, `Whole` (`i64` / `int64` / JS `number` with integer division), `Decimal`, `Flag`, `Nothing`, `ClassRef`
- Built-in generics: `List of T`, `Map from K to V` (`K`: `Text`, `Whole`, or `Flag`), `Optional T`, `Result of T or E`, `Future of T` (`async`/`await`), `Stream of T` (`async define generator` / `yield` / `for each await`)
- Function types: `function(A, B) returning C`
- Records (immutable value structs):
  ```clarity
  public define type OrderRecord {
      id: Whole
      item: Text
      total_cents: Whole
  }
  ```
- Tagged choices (exhaustive in `match`):
  ```clarity
  public define choice OrderError {
      invalid_id(raw: Text)
      not_found(id: Whole)
  }
  ```
- Plain-English decorated classes, dependency injection & readable `call ... on ...` calls:
  ```clarity
  mark as Controller("")
  public define class OrdersController {
      inject ordersService: OrdersService using Inject(OrdersService)

      handle Get("health")
      public define method health() returning Text {
          return "ok"
      }

      apply UseGuards(AuthGuard)
      handle Get("orders/:id")
      public define method getOrder(
          orderId: Text from Param("id"),
          response: Response from Res(),
      ) {
          let summary = call getOrderSummary(id: orderId) on ordersService
          match summary {
              when ok(body) => call status(200) on response then send(body)
              when error(err) {
                  let statusCode = statusForError(err)
                  let errorMessage = messageForError(err)
                  call status(statusCode) on response then send(errorMessage)
              }
          }
      }
  }
  ```

  - **Action-first method calls & fluent chaining**: `call <method>(label: value) on <receiver> [then <nextMethod>(args)]*` (and optional `on this.<field>`) reads in chronological order and composes with `await`, `or fail`, and plain-English railways (`then try`, `then transform`, `or default`). Single-line match arms use `when <pattern> => <stmt>`.
  - **Static named arguments (`label: value`)**: Work on Clarity functions, class methods, choice constructors, and typed external bindings in any parameter order (`apply_discount(discount: d, amount: subtotal)`). Unknown, duplicate, or missing names fail at compile time with `E307`.

- Async generators & lazy streams (`Stream of T`, zero runtime deps across TS, Go, and Rust):
  ```clarity
  public async define generator streamOrderUpdates(orderId: Whole) emitting Text {
      yield "order#{orderId}: received"
      yield "order#{orderId}: shipped"
  }

  public async define generator streamBatch(ids: List of Whole) emitting Text {
      for each id in ids {
          yield all streamOrderUpdates(orderId: id)
      }
  }

  public async define function main() {
      for each await event in streamBatch(ids: [42, 7]) {
          print(event)
      }
  }
  ```
  - Fallible generators use `emitting T or fails with E` (desugars to `Stream of (Result of T or E)`); `or fail` inside a fallible generator yields `error(e)` and stops cleanly.
  - Class generator methods use `async define generator method <name>(...) emitting T`.
  - Streams are statically affine (`E317` prevents double-consumption) and strictly lazy across all three targets (TS `AsyncGenerator`, Go `clarityrt.Stream[T]`, Rust rendezvous `Stream<T>`).

  | Plain-English Clause | Meaning | Generated TypeScript |
  |---|---|---|
  | `mark as <Dec>(...)` | Declares what a class/member *is* (`Injectable`, `Controller`, `Module`, `Entity`) | `@Injectable()`, `@Controller(...)` |
  | `handle <Dec>(...)` | Declares what route/event a method *handles* (`Get`, `Post`, `OnEvent`) | `@Get(...)`, `@Post(...)` |
  | `apply <Dec>(...)` | Applies cross-cutting behavior (`UseGuards`, `HttpCode`, `Column`) | `@UseGuards(...)`, `@HttpCode(...)` |
  | `inject x: T using <Dec>(...)` | Constructor dependency injection | `constructor(@Inject(...) private readonly x: T)` |
  | `param: T from <Dec>(...)` | Extracts a parameter value from a decorator (`Param`, `Body`, `Query`, `Res`) | `@Param(...) param: T` |

- Async functions: `public async define function createApp() { return await NestFactory.create(AppModule, { logger: false }) }`

### Plain-English `neverthrow`-Style Railways (Default Error Handling)
Clarity has **no exceptions (`throw`/`try-catch`)** and **no panicking lookups or parsers**. Fallible functions return `Result of T or E` (`returning T or fails with E`) and compose in plain English:

```clarity
public define function lookup_order_text(raw_id: Text) returning Text or fails with OrderError {
    return parse_whole(raw_id)
        on error transform (_msg) => OrderError.invalid_id(raw_id)
        then try find_order
        then transform (order) => "order#{order.id}: {order.item} ({order.total_cents} cents)"
}
```

| Plain-English Operator | Dot Alias | Meaning |
|---|---|---|
| `expr then try fn` | `.and_then(fn)` | Chain another `Result`-returning step |
| `expr then transform fn` | `.map(fn)` | Transform `ok` / `some` value |
| `expr on error transform fn` | `.map_error(fn)` | Transform `error` value |
| `expr on error recover fn` | `.or_else(fn)` | Recover from `error` with another `Result` |
| `expr or error err_val` | `.ok_or(err_val)` | Convert `Optional T` to `Result of T or E` |
| `expr or default fallback` | `.unwrap_or(fallback)` | Safe unwrap with fallback (never throws) |
| `expr or fail` | — | Early-return `error(e)` from a `Result`-returning function |
| `all ok of results` | `combine(results)` | Turn `List of Result of T or E` into `Result of (List of T) or E` |
| `expr is ok` / `expr is error` | — | Boolean `Result` predicates |
| `expr is some` / `expr is none` | — | Boolean `Optional` predicates |

### Borrow-Proof Rules (Checked Before Codegen)
Clarity enforces borrow-safety statically across all three targets and emits `#![forbid(unsafe_code)]` for Rust:
1. **Immutability by default (`E305`)**: Use `let mutable x = ...` before `set x to ...`, `append`, `put`, or `remove`. Update records immutably via `item with { quantity: 2 }`.
2. **Pure lambda captures (`E316`)**: Lambdas can read outer variables, never mutate them.
3. **No mutating iterated collections (`E318`)**: Never mutate a collection while iterating over it.
4. **Affine external handles (`E317`)**: External handles marked `borrowed` lend without moving; consuming calls prevent use-after-move at Clarity compile time.

---

## 2. Dependencies & Importing Native Host Packages (Zero Type Redeclaration!)

Declare package versions, peer dependencies, and devDependencies in **`clarity.toml`** *or* in native ecosystem files (**`package.json`**, **`go.mod`**, **`Cargo.toml`**) next to `clarity.toml`. Keep `.clarity` source files focused purely on imports used in that module.

### Declaring Dependencies in `clarity.toml` (or Native Package Files)
```toml
[dependencies.typescript]
"@nestjs/common" = "^11.0.0"
express = "^5.1.0"
reflect-metadata = "^0.2.2"

[dev-dependencies.typescript]
"@types/express" = "^5.0.1"

[dependencies.go]
"github.com/go-chi/chi/v5" = "v5.2.1"

[dependencies.rust]
tiny_http = "0.12"
```
If a project folder also contains a native `package.json` (as in `examples/http-ts-express`), `go.mod`, or `Cargo.toml`, Clarity reads its dependencies/devDependencies automatically (`clarity.toml` overrides native files when both specify the same package).

### TypeScript (`npm` & Node Built-ins)
```clarity
// Named symbols (types inferred from real .d.ts by tsc --strict)
use typescript "hono" { Hono }
use typescript "@hono/node-server" { serve }

// Default import (versions & @types/express live in package.json or clarity.toml)
use typescript "express" default as express

// Side-effect import & decorators (e.g., NestJS)
use typescript "reflect-metadata"
use typescript "express" { type Response }
use typescript "@nestjs/common" { Controller, Get, Param, Res, Injectable, Inject, Module }
```
- Call constructors directly with `new Hono()`, pass plain object literals `{ fetch: app.fetch, port: port }`, and write untyped callback lambdas `(ctx) => ...` / `(req, res) => ...` — `tsc --strict` infers and verifies every type against the package's real `.d.ts`.

### Go (Standard Library & Go Modules)
```clarity
use go "net/http" as http
use go "io" as io
use go "github.com/go-chi/chi/v5" as chi
```
- Clarity automatically introspects Go packages via `go doc` (`src/host_go.rs`) using versions from `clarity.toml` or `go.mod`:
  - Infers return types (`*http.ServeMux`, `*chi.Mux`, `string`, etc.).
  - Infers callback parameter types (`(w, req) => ...` -> `http.ResponseWriter, *http.Request` for both `http.ServeMux.HandleFunc` and `chi.Mux.Get`).
  - Inserts `int(...)` casts automatically when Go APIs expect `int` (like `w.WriteHeader(200)`).
  - Wraps `(T, error)` and single `error` returns (`io.WriteString`, `http.ListenAndServe`) into `clarityrt.Result`.

### Rust (`std` & Cargo Crates)
```clarity
use rust "std" as std
use rust "tiny_http" as tiny_http
```
- Crate/module/type paths (`tiny_http.Server.http`, `std.env.var`) automatically emit Rust `::` paths; instance calls (`server.recv()`, `req.url()`, `req.respond(resp)`) emit `.` method calls.
- `or fail` adapts Rust `Result<T, E>` via `.map_err(|e| e.to_string())?`.
- Use inline target casts (`reply.status as "u16"`) when a Rust crate expects a narrower integer width.

### Explicit Multi-Target Bindings (Optional)
When you want ONE portable Clarity function backed by three different ecosystem packages (e.g., `make_slug` backed by `slugify`, `github.com/gosimple/slug`, and `slug`), use explicit typed blocks (`use <target> "<pkg>" { function make_slug(...) ... }`) with versions in `clarity.toml` so Clarity validates signature parity (`E402`) across all three targets — see `examples/order-calculator` and `examples/url-inspector`.

---

## 3. HTTP Server Examples (7 Verified Servers)

All 7 HTTP examples serve the exact same Order Quote API (`GET /health` -> `200 "ok"`, `GET /orders/:id` -> `200`, `400`, or `404`) powered by Clarity's plain-English `neverthrow` railway in `orders.clarity`:

### 100% Pure `.clarity` HTTP Servers (Zero Handwritten Target Code)
| Example | Target | Framework / Package | Build Command |
|---|---|---|---|
| `examples/http-ts-hono` | TypeScript | `hono@^4.7.0` + `@hono/node-server@^1.13.0` | `cargo run -- build examples/http-ts-hono --target ts` |
| `examples/http-ts-express` | TypeScript | `express@^5.1.0` + `@types/express@^5.0.1` | `cargo run -- build examples/http-ts-express --target ts` |
| `examples/http-ts-nestjs` | TypeScript | **NestJS 11** (`@nestjs/core`, `@nestjs/common`, `@nestjs/platform-express`, `reflect-metadata`, `rxjs`) | `cargo run -- build examples/http-ts-nestjs --target ts` |
| `examples/http-go-stdlib` | Go | Go stdlib `net/http` + `io` | `cargo run -- build examples/http-go-stdlib --target go` |
| `examples/http-go-chi` | Go | `github.com/go-chi/chi/v5@v5.2.1` | `cargo run -- build examples/http-go-chi --target go` |
| `examples/http-rust-tiny-http` | Rust | `tiny_http@0.12` | `cargo run -- build examples/http-rust-tiny-http --target rust` |

### Clarity Domain Crate Embedded in an Async Rust Host App
| Example | Target | Framework | Integration Pattern |
|---|---|---|---|
| `examples/http-rust-axum` | Rust | **Axum 0.8 + Tokio 1** | `clarity build examples/http-rust-axum/clarity --target rust --out examples/http-rust-axum/generated` builds a `#![forbid(unsafe_code)]` Rust crate imported by Axum async route handlers. |

---

## 4. Verification Workflow for Agents

```bash
# 1. Full end-to-end static type check: Clarity front-end + borrow-proof + cached host type checks
#    (tsc --noEmit --strict, go build/vet, cargo check), with errors mapped back to .clarity lines!
cargo run -- check <project-dir> --target <ts|go|rust|all>

# Optional fast front-end-only check (skips tsc/go/cargo):
cargo run -- check <project-dir> --target <ts|go|rust|all> --clarity-only

# 2. Transpile to target project (add --verify to also run host type checks)
cargo run -- build <project-dir> --target <target> --out /tmp/clarity-out

# 3. Run the full compiler + 3-target parity + host check + live HTTP server test suites
cargo test -- --nocapture && cargo clippy --all-targets -- -D warnings
```
