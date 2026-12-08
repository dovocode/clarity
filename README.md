# Clarity

**Clarity** (`.clarity`) is a statically type-safe, readable-at-a-glance programming language whose zero-dependency Rust compiler (`#![forbid(unsafe_code)]`) compiles cleanly to **TypeScript**, **Go**, and **Rust** with zero external runtime dependencies.

Write scannable code that balances crisp symbols (`==`, `!=`, `<`, `<=`, `>`, `>=`, `->`, `=>`, `T?`, `T[]`, `T ! E`, `+=`) with plain-English domain clarity (`and`, `or`, `not`, `is empty`, `contains`, `or fail`, `or default`, `record`, `choice`, `base with { ... }`) — using single-token `camelCase` values and `PascalCase` types — and compile it to idiomatic TypeScript (`camelCase`), Go (`PascalCase`), and Rust (`snake_case`).

## What Clarity Looks Like

### Business Logic, Flat Error Flows & Deep Pattern Matching
```clarity
pub record LineItem {
    title: Text
    cents: Int
    quantity: Int
}

pub choice Discount {
    none
    percentage(percent: Int)
    fixed(cents: Int)
}

pub choice BillingError {
    invalidDiscount(reason: Text)
    emptyOrder
}

pub fn applyDiscount(discount: Discount) to (amount: Int) -> Int ! BillingError {
    match discount {
        when none or percentage(0) or fixed(0) => succeed amount
        when percentage(percent) if percent < 0 or percent > 100 => {
            fail BillingError.invalidDiscount("Percentage must be between 0 and 100")
        }
        when percentage(percent) => {
            saved = (amount * percent) / 100
            succeed amount - saved
        }
        when fixed(cents) if cents < 0 => {
            fail BillingError.invalidDiscount("Fixed discount cannot be negative")
        }
        when fixed(cents) if cents > amount => succeed 0
        when fixed(cents) => succeed amount - cents
    }
}
```

### Real HTTP Frameworks (NestJS, Express, Hono, Go Chi, Go `net/http`, Rust `tiny_http`, Axum)
```clarity
from "./orders" use { lookupOrderText }
from typescript "hono" use { Hono }

pub fn createApp() {
    app = new Hono()

    tell app to get("/health") with (ctx) {
        return ask ctx to text("ok", 200)
    }

    tell app to get("/orders/:id") with (ctx) {
        orderId: Text = ask ctx.req to param("id")
        match lookupOrderText(orderId) {
            when ok(body) => return ask ctx to text(body, 200)
            when error(invalidId(raw)) => return ask ctx to text("Invalid order id: {raw}", 400)
            when error(notFound(id)) => return ask ctx to text("Order {id} not found", 404)
        }
    }

    return app
}
```

### Pull-for-Pull Cold Lazy Async Streams Across TS, Go & Rust
```clarity
stream fn orderSteps(orderId: Int) -> Text {
    header = await formatLabel("order", orderId)
    emit "{header}:received"
    emit "{header}:shipped"
}

async fn main() {
    await for step in orderSteps(42) {
        print(step)
    }
}
```

## Key Features

- **Readable-at-a-Glance Balanced Syntax**: Compact declarations (`pub`, `fn`, `async fn`, `stream fn`, `var`), single-line guards (`if cond => fail ...`), expression-bodied functions (`fn double(n: Int) -> Int => n * 2`), inline choices (`pub choice Status = draft | open | paid`), membership & range checks (`status in ["open", "paid"]`, `code in 200..300`, `key not in blocked`), scannable symbols (`==`, `!=`, `<`, `<=`, `>`, `>=`, `->`, `=>`, `+=`, `0..n`, `0..=n`), compact types (`Int`, `Float`, `Bool`, `Text`, `Void`, `T?`, `T[]`, `Map<K, V>`, `Set<T>`, `Stream<T>`, `T ! E`, `fn(A) -> B`), and plain-English clarity where words read best (`and`, `or`, `not`, `is empty`, `contains`, `or fail`, `or default`, `record`, `choice`, `base with { ... }`).
- **Low-Noise Semantic PR Diffs (`clarity diff`)**: Patience-anchored diffing, move-aware block folding (collapses reordered blocks and isolates 1-line edits), automatic deleted-file semantic summaries, zero-context import hunks, review-first file ordering (`Domain & Types` -> `Implementation` -> `Tests` -> `Deleted`), an At-a-Glance changed-symbol digest, and `--prod-only`, `--no-imports`, and `--full` focus flags.
- **Automatic Target-Idiomatic Casing**: One canonical single-token name (`lookupOrderText`, `OrderError`) compiles natively to `lookupOrderText`/`OrderError` in TypeScript, `LookupOrderText`/`OrderError` in Go, and `lookup_order_text`/`OrderError` in Rust.
- **Deep Pattern Matching**: Tabular `match` arms (`when pat if guard => body`, `else => body`) across `Result`, `optional`, `choice`, `record`, `List` (`[]`, `[a, b]`, `[first, then rest]`), literals, `or`-patterns, and `if` guards — backed by a Maranget usefulness matrix for exact missing-case (`E310`) and unreachable-arm (`E311`) errors.
- **Flat, Panic-Free Error Handling**: `succeed`, `fail`, `or fail`, `or fail with`, `or fail via`, `or default`, and `or return` eliminate exceptions and deeply nested callbacks.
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
cargo run -- diff main...HEAD              # PR/branch diff (review-ordered, move-folded, deleted-summarized)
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

- `examples/order-calculator` — Multi-file pricing engine with deep pattern matching, `or fail via`, and cross-target `slugify` bindings (TS, Go, Rust)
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
