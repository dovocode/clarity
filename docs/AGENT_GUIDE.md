# Clarity Language Guide (for Developers & AI Agents)

**Clarity** (`.clarity`) is a statically type-safe, readable-at-a-glance programming language that compiles cleanly to **TypeScript**, **Go**, and **Rust** with zero external runtime dependencies and `#![forbid(unsafe_code)]`.

Design principles:
- **Scannable at a glance (Balanced Clarity v3).** Use compact, universally recognized symbols for math, comparisons, types, guards, and arrows (`==`, `!=`, `<`, `<=`, `>`, `>=`, `->`, `=>`, `|`, `T?`, `T[]`, `T ! E`, `+=`, `0..n`) and keep plain English where words read cleaner than symbols (`and`, `or`, `not`, `in`, `not in`, `is empty`, `contains`, `or fail`, `or default`, `record`, `choice`, `base with { ... }`).
- **Single-token `camelCase` values & `PascalCase` types with native target casing.** Identifiers cannot contain spaces. Write `LineItem`, `OrderError`, `totalCents`, and `lookupOrderText`; Clarity automatically emits `LineItem`/`lookupOrderText` (TypeScript), `LineItem`/`LookupOrderText` (Go), and `LineItem`/`lookup_order_text` (Rust).
- **Optional mixfix connector slots (`E307`).** Declare `fn applyDiscount(discount: Discount) to (amount: Int)` and call it as `applyDiscount(discount) to (subtotal)`.
- **Deep pattern matching with exhaustiveness (`E310`) & dead-arm checks (`E311`).** Match nested `Result`, `optional`, `choice`, `record`, `List`, literals, `or`-patterns, and `if` guards with compact `when pat => body` / `else => body` arms across all three targets.
- **Everything statically checked end-to-end.** `clarity check` runs Clarity's own type, phrase, exhaustiveness, immutability, and single-use safety checks **plus** cached host type checkers (`tsc --strict`, `go build`/`go vet`, `cargo check`), mapping host errors (`E501`) back to `.clarity` source lines.

---

## 1. Quick Syntax Reference

### Types
- Primitives: `Int` (`i64`), `Float` (`f64`), `Bool`, `Text` (UTF-8 string), `Void` (void)
- Containers & errors: `T[]` (list), `Map<K, V>` (`K` must be `Text`, `Int`, or `Bool`), `Set<T>`, `T?` (optional), `T ! E` (fallible result), `Stream<T>`
- Generics & template strings: `record Page<T> { items: T[] }`, `fn wrap<T>(x: T) -> Page<T>`, `type ApiRoute<V> = text like "/api/{V}/{Int}"`
- Function types: `fn(A, B) -> C`
- Text interpolation: `"Order {id} not found"` (use `{{` / `}}` or `\{` / `\}` for literal braces, e.g. `"/orders/{{id}}"`; `$` is an ordinary character)

*(Legacy v1 verbose aliases such as `Whole`, `Decimal`, `Boolean`, `Nothing`, `List of T`, `Map of K to V`, `optional T`, `T or fails with E`, `public`, `to`, `returning`, `check`/`when`/`where`, `mutable`, `set ... to` remain accepted by the parser for backwards compatibility, while Balanced Clarity v2 is the canonical style.)*

### Declarations (`pub` exports across modules)
```clarity
pub record LineItem {
    title: Text
    cents: Int
    quantity: Int
}

pub type OrderId = Int

pub choice Status = draft | open | paid | void

pub choice Discount {
    none
    percentage(percent: Int)
    fixed(cents: Int)
}

pub fn applyTax(amount: Int) -> Int => amount + (amount * 10) / 100
```

### Naming Rules & Calls
- Identifiers are single tokens (`camelCase` values/functions/fields/variants, `PascalCase` types/records/choices/classes) — spaces inside identifiers are a syntax error (`E110`).
- Putting inputs inside `(...)` invokes a function: `calculateSubtotal(items)`, `applyDiscount(discount) to (subtotal)`, `createApp()`.
- Bare identifiers without `(...)` always refer to values or function references: `rawId`, `describeError`.
- Calling a mixfix function with the wrong connector word (e.g. `applyDiscount(d) using (subtotal)` instead of `to`) fails statically with `E307`.

### Bindings, Mutation & Collections
- `total = 10` or `orderId: Text = req.params.id` — immutable binding (`E305` on mutation)
- `var total = 0` — mutable binding, updated with:
  - `total = 20`
  - `total += item.cents * item.quantity`, `total -= 10`, `total *= 2`, `total /= 2`
  - `append item to items`
  - `counts["coffee"] = 2`, `remove "coffee" from counts`
- `ignore expr` — explicit discard
- Record shorthand & immutable copy update:
  ```clarity
  baseItem = LineItem { title, cents: 1800, quantity: 1 }
  updated = baseItem with { quantity: 2 }
  ```
- Safe collection operations (never panic):
  - `items is empty` / `items is not empty` (works on `List`, `Map`, `Text`)
  - `items.length` -> `Int`
  - `first of (items)` / `item at (0) in (items)` -> `T?`
  - `value for ("coffee") in (counts)` -> `V?`
  - `counts contains "coffee"` -> `Bool`
  - `keys of (counts)` -> sorted `K[]`
- Comparisons, membership & arithmetic:
  - Comparisons: `==`, `!=`, `<`, `<=`, `>`, `>=` (plus `is empty`, `is not empty`, `contains`, `x in xs`, `x not in xs`, `code in 200..300`, `n in 1..=10`)
  - State checks: `r is ok`, `r is error`, `opt is some`, `opt is none`
  - Logic: `and`, `or`, `not` (never `&&`, `||`, `!`)
  - Arithmetic: `+`, `-`, `*`, `/`, `%`
- Lambdas:
  - `(x) => x * 2`, `(x: Int) => x * 2`, `() => 42`, `(x) => { ... }`
- Loops & conditionals:
  - Single-line guards: `if items is empty => fail "empty"`, `else => succeed total`
  - Blocks: `if cond { ... } else if cond2 { ... } else { ... }`
  - Conditional expressions: `tier = if total >= 3000 { "priority" } else { "standard" }` (or `if urgent => 100 else 500`)
  - `for item in items { ... }`, `for key, val in map { ... }`
  - `for i in 0..10 { ... }` (exclusive), `for i in 0..=5 { ... }` (inclusive)
  - `while cond { ... }`, `break`, `continue`

---

## 2. Flat Error Flows (`T ! E` & `T?`)

Clarity has no exceptions or panics. Prefer flat top-to-bottom error clauses:

| Phrase | Meaning |
|---|---|
| `succeed v` / `fail e` | Return `ok(v)` / `error(e)` from a fallible function |
| `expr or fail` | Unwrap `Result`, returning its error (or emitting error & stopping in a `stream fn`) |
| `expr or fail with err` | Unwrap `optional` or `Result`, failing with `err` on missing/error |
| `expr or fail via fn` | Unwrap `Result`, converting its error via `fn` and returning it on error |
| `expr or return fallback` | Unwrap `optional` or `Result`, returning `fallback` immediately on missing/error |
| `expr or default fallback` | Fallback value for `optional` or `Result` |
| `expr or error (err)` | Convert `T?` to `T ! E` without returning |
| `expr then transform with (x) { ... }` / `via fn` | Transform `ok` / `some` value |
| `expr then try with (x) { ... }` / `via fn` | Chain next fallible action |
| `expr then change error with (e) { ... }` / `via fn` | Transform error value |
| `expr then recover with (e) { ... }` / `via fn` | Turn error back into `Result` |
| `all ok from (list)` | Combine `(T ! E)[]` -> `T[] ! E` |

Built-in helpers: `print(v)`, `text of (v)`, `parse whole from (s)`, `parse decimal from (s)`, `divide (a) by (b)`, `col.length`, `first of (list)`, `item at (i) in (list)`, `value for (k) in (map)`, `keys of (map)`, `all ok from (list)`, `col contains x`.

```clarity
pub fn lookupOrderText(rawId: Text) -> Text ! OrderError {
    id = parse whole from (rawId) or fail with OrderError.invalidId(rawId)
    order = findOrder(id) or fail
    succeed "order#{order.id}: {order.item} ({order.totalCents} cents)"
}
```

---

## 3. Deep Pattern Matching (`match`, `when`, `=>`, `or`, `if`)

`match` supports arbitrarily nested patterns across `Result`, `optional`, `choice`, `record`, `List`, and literals (`Int`, `Float`, `Text`, `Bool`), plus `or`-patterns and `if` guards:

```clarity
// Flat nested Result + Choice matching
match lookupOrderText(orderId) {
    when ok(body) => return ask ctx to text(body, 200)
    when error(invalidId(raw)) => return ask ctx to text("Invalid order id: {raw}", 400)
    when error(notFound(id)) => return ask ctx to text("Order {id} not found", 404)
}

// Or-patterns + `if` guards (Maranget exhaustiveness requires unguarded coverage)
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

// Deep Record + List destructuring (`[]` + `[first, then rest]` is exhaustive)
match items {
    when [] => print("No items")
    when [LineItem { title, quantity: 1 }] => print("Single: {title}")
    when [first, then rest] => print("Head: {first.title}, +{rest.length} more")
}
```

- Omit payload bindings when unused (`when invalidId => return 400`, `when ok => print("done")`).
- Use `else => ...` for a catch-all arm.
- Value-binding match: `firstTitle = match first of (items) { when some(LineItem { title }) => title, when none => "Unknown" }`.
- Missing nested cases report **`E310`** with the concrete missing witness; dead arms report **`E311`**.

---

## 4. Classes, Receiver Calls, Callbacks & Dependency Injection

- Use `marked with Decorator(...)` on classes, `needs field: Type using Decorator(...)` for injected dependencies, `handling Decorator(...)` on methods, and `param: Type from Decorator(...)` on parameters.
- Call methods with `ask <receiver> to <method> [then <method>...]` or `tell <receiver> to <method> [then <method>...]`.
- Attach trailing callback blocks with `with (p1, p2) { ... }` or zero-arg `do { ... }`:

```clarity
tell app to get("/orders/:id") with (req, response) {
    orderId: Text = req.params.id
    match lookupOrderText(orderId) {
        when ok(body) => tell response to status(200) then send(body)
        when error(err) => {
            tell response to status(statusForError(err)) then send(messageForError(err))
        }
    }
}

tell app to listen(port) do {
    print("Express server listening on http://127.0.0.1:{port}")
}
```

---

## 5. Lazy Async Streams (`stream fn`, `emit`, `await for`)

`stream fn` creates a **cold, pull-for-pull lazy** async stream (`Stream<T>`) across TypeScript (`async function*`), Go (`clarityrt.Stream[T]`), and Rust (`clarity_runtime::Stream<T>`, zero deps, `#![forbid(unsafe_code)]`). Producer code never executes before the first pull or after an early `break`.

```clarity
async fn formatLabel(tag: Text, num: Int) -> Text {
    return "{tag}#{num}"
}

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

Static checks: `E319` (`await` / `await for` outside `async fn` / `stream fn`), `E320` (`emit` outside `stream fn` or inside a lambda), `E321` (`return <value>` or `or return` inside `stream fn`), `E317` (`Stream<T>` is single-use and cannot be iterated twice).

---

## 6. Imports, Dependencies & Multi-Target Interop

Put package versions in `clarity.toml` (`[dependencies.ts]`, `[dev-dependencies.ts]`, `[dependencies.go]`, `[dependencies.rust]`) or native `package.json`, `go.mod`, and `Cargo.toml` (`clarity.toml` takes precedence).

```clarity
from "./pricing" use { LineItem, calculateSubtotal }
from typescript "hono" use { Hono }
from typescript "express" use default as express
from go "github.com/go-chi/chi/v5" as chi
from rust "tiny_http" as tinyHttp
```

For cross-target libraries, declare matching typed bindings and branch inline with `for target`:
```clarity
from rust "std" {
    method stripPrefix(borrowed prefix: Text) from (borrowed self: Text) -> Text? as "strip_prefix"
}

fn extractHost(raw: Text) -> Text ! Text {
    url = parseUrl(raw) or fail
    for target {
        on typescript, go {
            host = hostname(url)
            if host is empty { fail "URL has no host" }
            succeed host
        }
        on rust {
            host = hostText(url) or fail with "URL has no host"
            succeed host
        }
    }
}
```

---

## 7. Safety Diagnostics Cheat Sheet

| Code | Meaning |
|---|---|
| `E101` / `E110` | Lexer / parser transfer diagnostics (guides `===`, `&&`, `||`, `!`, `??`, `?`, `let` to Clarity syntax) |
| `E302` | Invalid Map key type (only `Text`, `Int`, `Bool`) |
| `E305` | Mutating an immutable binding (declare with `var` and update via `=`, `+=`, `-=`, `*=`, `/=`, `append`, `remove`, `map[k] = v`) |
| `E307` | Mismatched mixfix call phrase or invalid/duplicate/missing named argument |
| `E309` | Invalid pattern or inconsistent bindings across `or`-pattern branches |
| `E310` | Non-exhaustive `match` (prints the exact missing nested witness) |
| `E311` | Unreachable `match` arm (already covered by earlier unguarded arms) |
| `E312` | Missing `return` on a code path |
| `E313` | `or fail` used outside a function returning `T ! E` or stream emitting `T ! E` |
| `E316` | Mutating a captured outer `var` inside a lambda |
| `E317` | Reusing a moved single-use external handle or `Stream<T>` |
| `E318` | Mutating a `List` or `Map` while iterating over it |
| `E319` | `await` / `await for` outside `async fn` / `stream fn` |
| `E320` / `E321` | `emit` outside `stream fn`, or returning a value inside `stream fn` |
| `E401` / `E402` | Missing target binding / conflicting cross-target binding signature |
| `E501` | Host type-checker error (`tsc`, `go build`/`go vet`, `cargo check`) mapped back to `.clarity` line |

---

## 8. Migrating Existing Codebases (`clarity migrate`)

Migrate an existing TypeScript (`.ts`), Go (`.go`), or Rust (`.rs`) project or single file to Clarity:

```bash
clarity migrate <path> [--from ts|go|rust|auto] [--out <dir>] [--entry <file>] [--dry-run] [--verify] [--report]
```

- **Auto-detection (`--from auto`)**: detects TypeScript (`package.json`/`tsconfig.json`), Go (`go.mod`), or Rust (`Cargo.toml`) from manifests or file counts.
- **Manifest preservation**: extracts project name, version, module/crate/package names, and dependencies from `package.json`, `go.mod`, and `Cargo.toml` into `clarity.toml`.
- **Idiomatic translation**: converts `camelCase`/`PascalCase`/`snake_case` names to single-token Clarity identifiers (avoiding keyword collisions), interfaces/structs to `record`, discriminated unions/enums to `choice`, `(T, error)` / `Result<T, E>` to `T ! E`, `if err != nil` / `?` to `or fail`, `switch`/`match` to compact `match` arms, and loops/mutations to Balanced Clarity v2.
- **Safe review workflow**: unsupported constructs are preserved as `// TODO(clarity-migrate): ...` comments and listed in `MIGRATION_REPORT.md` (`--report`). Pass `--verify` to run Clarity's static checker on the migrated output immediately.

---

## 9. Reviewing TypeScript / Go / Rust Code in Clarity Syntax (`clarity review`)

Use Clarity as a read-only code review lens over any TypeScript, Go, or Rust file, directory, stdin snippet, or Git diff — without creating a Clarity project:

```bash
# Review a file or directory directly in Clarity syntax
clarity review src/pricing.ts
clarity review src/pricing.ts --side-by-side
clarity review ./my-service --format html --out review.html

# Review an ad-hoc snippet from stdin
pbpaste | clarity review - --from ts

# Review Git diffs (working tree, staged, PR/commit range, or two files) in Clarity syntax
clarity diff
clarity diff --staged
clarity diff main...HEAD --format markdown
clarity diff main...HEAD --format html --out pr-review.html
clarity diff old.rs new.rs
git difftool -y -x 'clarity diff'
```

- **Semantic Clarity diffs**: `--diff` translates both `before` and `after` versions of every changed `.ts`, `.go`, and `.rs` file into Clarity and produces a unified diff of the Clarity view, filtering out comment/formatting-only noise.
- **Output formats**: `text` (auto-colored in terminals, `--no-color` to disable), `markdown` (GitHub PR comment ready), and self-contained `html` (`--out <file>`).
