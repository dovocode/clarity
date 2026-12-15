# Clarity

**Clarity** (`.clarity`) is a statically type-safe, readable-at-a-glance programming language whose zero-dependency Rust compiler (`#![forbid(unsafe_code)]`) compiles cleanly to **TypeScript**, **Go**, and **Rust** with zero external runtime dependencies.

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

- **Plain English**. Use `function`, `returns`, `Integer`, `Float`, `Boolean`, `List of T`, `optional T` and `T or error E`. Earlier aliases remain valid.
- **Review a change**. `clarity diff` compares native Clarity and translates TypeScript, Go and Rust. Single numeric comparisons show boundary examples. Check the original source for unsupported changes or when both versions translate to the same lines. Use `--context`, `--prod-only`, `--no-imports` and `--full` to adjust the view.
- **Automatic Target-Idiomatic Casing**: One canonical single-token name (`lookupOrderText`, `OrderError`) compiles natively to `lookupOrderText`/`OrderError` in TypeScript, `LookupOrderText`/`OrderError` in Go, and `lookup_order_text`/`OrderError` in Rust.
- **Deep Pattern Matching**: Tabular `check` arms (`when pat if guard => body`, `else => body`) across `Result`, `optional`, `choice`, `record`, `List` (`[]`, `[a, b]`, `[first, then rest]`), literals, `or`-patterns, and `if` guards — backed by a Maranget usefulness matrix for exact missing-case (`E310`) and unreachable-arm (`E311`) errors.
- **Flat, Panic-Free Error Handling**: `return`, `fail with`, `or fail`, `or fail with`, `or fail using`, `or default`, and `or return` eliminate exceptions and deeply nested callbacks.
- **Full End-to-End Static Verification (`clarity check`)**: Runs Clarity's static checks plus cached `tsc --strict`, `go build`/`go vet`, and `cargo check`, mapping host compiler errors (`E501`) back to `.clarity` source lines.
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

# Build generated TypeScript, Go, and Rust outputs
cargo run -- build examples/order-calculator --target all --out ./build

# Run directly on a target
cargo run -- run examples/order-calculator --target ts
cargo run -- run examples/order-calculator --target go
cargo run -- run examples/order-calculator --target rust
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

## Editor Support (TextMate Grammar & LSP)

- **TextMate grammar**: `editors/vscode/syntaxes/clarity.tmLanguage.json` (`scopeName: "source.clarity"`) with full VS Code extension scaffold in `editors/vscode/`.
- **Built-in Language Server**: `clarity lsp` (zero external dependencies, `#![forbid(unsafe_code)]`) providing live multi-file diagnostics, hover, cross-module go-to-definition, document outline, autocomplete, transfer-error quick fixes, and semantic tokens.
- See [docs/EDITOR_SETUP.md](docs/EDITOR_SETUP.md) for VS Code, Cursor, Neovim, Helix, and Shiki setup.

## Examples Included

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
