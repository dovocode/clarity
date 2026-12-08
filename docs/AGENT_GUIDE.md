# Clarity Language Guide (for Developers & AI Agents)

**Clarity** (`.clarity`) is a statically type-safe, plain-English programming language that compiles cleanly to **TypeScript**, **Go**, and **Rust** with zero external runtime dependencies and `#![forbid(unsafe_code)]`.

Design principles:
- **Ultra-prose plain English with `{ ... }` blocks.** Every file reads like a clean English specification — zero cryptic sigils (`==`, `!=`, `<=`, `>=`, `&&`, `||`, `!`, `->`, `=>`, `?`, `??`, `+=`, `@`, `<T>`).
- **Spaced multi-word names with native target casing.** Write `Line Item`, `Order Error`, `total cents`, and `lookup order text`; Clarity automatically emits `LineItem`/`lookupOrderText` (TypeScript), `LineItem`/`LookupOrderText` (Go), and `LineItem`/`lookup_order_text` (Rust).
- **Mixfix English phrase signatures (`E307`).** Declare `to apply discount (discount: Discount) to (amount: Whole)` and call it identically as `apply discount (discount) to (subtotal)`. Parenthesized slots `(arg)` make spaced names and English phrases 100% deterministic.
- **Deep pattern matching with exhaustiveness (`E310`) & dead-arm checks (`E311`).** Match nested `Result`, `optional`, `choice`, `record`, `List`, literals, `or`-patterns, and `where` guards across all three targets.
- **Everything statically checked end-to-end.** `clarity check` runs Clarity's own type, phrase, exhaustiveness, immutability, and single-use safety checks **plus** cached host type checkers (`tsc --strict`, `go build`/`go vet`, `cargo check`), mapping host errors (`E501`) back to `.clarity` source lines.

---

## 1. Quick Syntax Reference

### Types (Zero Angle Brackets)
- Primitives: `Whole` (`i64`), `Decimal` (`f64`), `Boolean`, `Text` (UTF-8 string), `Nothing` (void)
- Containers: `List of T`, `Map of K to V` (`K` must be `Text`, `Whole`, or `Boolean`), `optional T`, `T or fails with E`, `Stream of T`
- Action types: `action(A, B) returning C`
- Text interpolation: `"Order {id} not found"` (use `{{` / `}}` or `\{` / `\}` for literal braces, e.g. `"/orders/{{id}}"`; `$` is an ordinary character)

### Declarations (`public` exports across modules)
```clarity
public record Line Item {
    title: Text
    cents: Whole
    quantity: Whole
}

public type Order Id = Whole

public choice Discount {
    none
    percentage(percent: Whole)
    fixed(cents: Whole)
}

public to apply tax to (amount: Whole) returning Whole {
    tax = (amount * 10) / 100
    return amount + tax
}
```

### Mixfix Phrase Calls & Naming Rules
- Putting inputs inside `(...)` invokes an action: `calculate subtotal of (items)`, `apply discount (discount) to (subtotal)`, `create app()`.
- Bare spaced names without `(...)` always refer to values or action references: `raw id`, `describe error`.
- Canonical names drop a single trailing connector preposition (`of`, `for`, `from`, `to`, `by`, `at`, `with`, `in`, `on`, `into`) before the first `(`:
  - `to lookup order text for (raw id: Text)` -> imported as `lookup order text`, compiled to `lookupOrderText` (TS) / `LookupOrderText` (Go) / `lookup_order_text` (Rust).
- Calling an action with the wrong connector words (e.g. `apply discount (d) using (subtotal)` instead of `to`) fails statically with `E307`.
- Tier-1 hard keywords (`public`, `record`, `choice`, `class`, `async`, `mutable`, `set`, `if`, `else`, `check`, `when`, `while`, `break`, `continue`, `return`, `succeed`, `fail`, `emit`, `wait`, `ignore`, `is`, `and`, `or`, `contains`, `then`, `do`, `ask`, `tell`, `true`, `false`, `none`) cannot be used inside action or variable names.

### Bindings, Explicit Mutation & Collections
- `total = 10` or `order id: Text = req.params.id` — immutable binding (`E305` on mutation)
- `mutable total = 0` — mutable binding, updated only with explicit plain-English verbs:
  - `set total to 20`
  - `add item.cents * item.quantity to total` / `subtract 10 from total`
  - `increase handled by 1` / `decrease count by 1`
  - `append item to items`
  - `set counts at "coffee" to 2` / `remove "coffee" from counts`
- `ignore expr` — explicit discard
- Record shorthand & immutable copy update:
  ```clarity
  base item = Line Item { title, cents: 1800, quantity: 1 }
  updated = base item with { quantity: 2 }
  ```
- Safe collection phrases (never panic):
  - `items is empty` / `items is not empty` (works on `List`, `Map`, `Text`)
  - `length of (items)` -> `Whole`
  - `first of (items)` / `item at (0) in (items)` -> `optional T`
  - `value for ("coffee") in (counts)` -> `optional V`
  - `counts contains "coffee"` -> `Boolean`
  - `keys of (counts)` -> sorted `List of K`
- Comparisons, logic & arithmetic:
  - Comparisons: `is`, `is not`, `is above`, `is below`, `is at least`, `is at most`, `is empty`, `is not empty`, `contains`
  - State checks: `r is ok`, `r is error`, `opt is some`, `opt is none`
  - Logic: `and`, `or`, `not`
  - Arithmetic: `+`, `-`, `*`, `/`, `%`
- Loops & conditionals:
  - `if cond { ... } else if cond2 { ... } else { ... }`
  - `tier = if total is at least 3000 { "priority" } else { "standard" }`
  - `for each item in items { ... }`, `for each key, val in map { ... }`
  - `for each i from 0 to 10 { ... }` (exclusive), `for each i from 0 through 5 { ... }` (inclusive)
  - `while cond { ... }`, `break`, `continue`

---

## 2. Flat Error Flows (`T or fails with E` & `optional T`)

Clarity has no exceptions or panics. Prefer flat top-to-bottom error clauses:

| Phrase | Meaning |
|---|---|
| `succeed with v` / `fail with e` | Return `ok(v)` / `error(e)` from a fallible action |
| `expr or fail` | Unwrap `Result`, returning its error (or emitting error & stopping in a `stream to`) |
| `expr or fail with err` | Unwrap `optional` or `Result`, failing with `err` on missing/error |
| `expr or fail via fn` | Unwrap `Result`, converting its error via `fn` and returning it on error |
| `expr or return fallback` | Unwrap `optional` or `Result`, returning `fallback` immediately on missing/error |
| `expr or default fallback` | Fallback value for `optional` or `Result` |
| `expr or error (err)` | Convert `optional T` to `T or fails with E` without returning |
| `expr then transform with (x) { ... }` / `via fn` | Transform `ok` / `some` value |
| `expr then try with (x) { ... }` / `via fn` | Chain next fallible action |
| `expr then change error with (e) { ... }` / `via fn` | Transform error value |
| `expr then recover with (e) { ... }` / `via fn` | Turn error back into `Result` |
| `all ok from (list)` | Combine `List of (T or fails with E)` -> `List of T or fails with E` |

Built-in plain-English phrases: `print(v)`, `text of (v)`, `parse whole from (s)`, `parse decimal from (s)`, `divide (a) by (b)`, `length of (col)`, `first of (list)`, `item at (i) in (list)`, `value for (k) in (map)`, `keys of (map)`, `all ok from (list)`, `col contains x`.

```clarity
public to lookup order text for (raw id: Text) returning Text or fails with Order Error {
    id = parse whole from (raw id) or fail with Order Error.invalid id(raw id)
    order = find order (id) or fail
    succeed with "order#{order.id}: {order.item} ({order.total cents} cents)"
}
```

---

## 3. Deep Pattern Matching (`check`, `when`, `or`, `where`)

`check` supports arbitrarily nested patterns across `Result`, `optional`, `choice`, `record`, `List`, and literals (`Whole`, `Decimal`, `Text`, `Boolean`), plus `or`-patterns and `where` guards:

```clarity
// Flat nested Result + Choice matching
check lookup order text for (order id) {
    when ok(body) { return ask ctx to text(body, 200) }
    when error(invalid id(raw)) { return ask ctx to text("Invalid order id: {raw}", 400) }
    when error(not found(id)) { return ask ctx to text("Order {id} not found", 404) }
}

// Or-patterns + `where` guards (Maranget exhaustiveness requires unguarded coverage)
check discount {
    when none or percentage(0) or fixed(0) { succeed with amount }
    when percentage(percent) where percent is below 0 or percent is above 100 {
        fail with Billing Error.invalid discount("Percentage must be between 0 and 100")
    }
    when percentage(percent) {
        saved = (amount * percent) / 100
        succeed with amount - saved
    }
    when fixed(cents) where cents is below 0 {
        fail with Billing Error.invalid discount("Fixed discount cannot be negative")
    }
    when fixed(cents) where cents is above amount { succeed with 0 }
    when fixed(cents) { succeed with amount - cents }
}

// Deep Record + List destructuring (`[]` + `[first, then rest]` is exhaustive)
check items {
    when [] { print("No items") }
    when [Line Item { title, quantity: 1 }] { print("Single: {title}") }
    when [first, then rest] { print("Head: {first.title}, +{length of (rest)} more") }
}
```

- Omit payload bindings when unused (`when invalid id { return 400 }`, `when error { ... }`).
- Use `when anything else { ... }` for a catch-all arm.
- Value-binding check: `first title = check first of (items) { when some(Line Item { title }) { title } when none { "Unknown" } }`.
- Missing nested cases report **`E310`** with the concrete missing witness; dead arms report **`E311`**.

---

## 4. Classes, Receiver Calls, Callbacks & Dependency Injection

- Use `marked with Decorator(...)` on classes, `needs field: Type using Decorator(...)` for injected dependencies, `handling Decorator(...)` on methods, and `param: Type from Decorator(...)` on parameters.
- Call methods with `ask <receiver> to <method> [then <method>...]` or `tell <receiver> to <method> [then <method>...]`.
- Attach trailing callback blocks with `with (p1, p2) { ... }` or zero-arg `do { ... }`:

```clarity
tell app to get("/orders/:id") with (req, response) {
    order id: Text = req.params.id
    check lookup order text for (order id) {
        when ok(body) { tell response to status(200) then send(body) }
        when error(err) {
            tell response to status(status for error (err)) then send(message for error (err))
        }
    }
}

tell app to listen(port) do {
    print("Express server listening on http://127.0.0.1:{port}")
}
```

---

## 5. Lazy Async Streams (`stream to`, `emit`, `wait for each`)

`stream to` creates a **cold, pull-for-pull lazy** async stream (`Stream of T`) across TypeScript (`async function*`), Go (`clarityrt.Stream[T]`), and Rust (`clarity_runtime::Stream<T>`, zero deps, `#![forbid(unsafe_code)]`). Producer code never executes before the first pull or after an early `break`.

```clarity
async to format label (tag: Text) numbered (num: Whole) returning Text {
    return "{tag}#{num}"
}

stream to order steps for (order id: Whole) emitting Text {
    header = wait for format label ("order") numbered (order id)
    emit "{header}:received"
    emit "{header}:shipped"
}

async to main {
    wait for each step in order steps for (42) {
        print(step)
    }
}
```

Static checks: `E319` (`wait for` / `wait for each` outside `async to` / `stream to`), `E320` (`emit` outside `stream to` or inside a lambda), `E321` (`return <value>` or `or return` inside `stream to`), `E317` (`Stream of T` is single-use and cannot be iterated twice).

---

## 6. Imports, Dependencies & Multi-Target Interop

Put package versions in `clarity.toml` (`[dependencies.ts]`, `[dev-dependencies.ts]`, `[dependencies.go]`, `[dependencies.rust]`) or native `package.json`, `go.mod`, and `Cargo.toml` (`clarity.toml` takes precedence).

```clarity
from "./pricing" use { Line Item, calculate subtotal }
from typescript "hono" use { Hono }
from typescript "express" use default as express
from go "github.com/go-chi/chi/v5" as chi
from rust "tiny_http" as tiny http
```

For cross-target libraries, declare matching typed bindings and branch inline with `for target`:
```clarity
from rust "std" {
    method strip prefix (borrowed prefix: Text) from (borrowed self: Text) returning optional Text as "strip_prefix"
}

to extract host from (raw: Text) returning Text or fails with Text {
    url = parse url from (raw) or fail
    for target {
        on typescript, go {
            host = hostname of (url)
            if host is empty { fail with "URL has no host" }
            succeed with host
        }
        on rust {
            host = host text of (url) or fail with "URL has no host"
            succeed with host
        }
    }
}
```

---

## 7. Safety Diagnostics Cheat Sheet

| Code | Meaning |
|---|---|
| `E101` / `E110` | Lexer / parser transfer diagnostics (guides JS/TS/Rust symbols to plain English) |
| `E302` | Invalid Map key type (only `Text`, `Whole`, `Boolean`) |
| `E305` | Mutating an immutable binding (declare with `mutable` and update via `set`/`add`/`increase`/`append`/`remove`) |
| `E307` | Mismatched mixfix call phrase or invalid/duplicate/missing named argument |
| `E309` | Invalid pattern or inconsistent bindings across `or`-pattern branches |
| `E310` | Non-exhaustive `check` (prints the exact missing nested witness) |
| `E311` | Unreachable `when` arm (already covered by earlier unguarded arms) |
| `E312` | Missing `return` on a code path |
| `E313` | `or fail` used outside an action returning `T or fails with E` or stream emitting `T or fails with E` |
| `E316` | Mutating a captured outer `mutable` variable inside a lambda |
| `E317` | Reusing a moved single-use external handle or `Stream of T` |
| `E318` | Mutating a `List` or `Map` while iterating over it |
| `E319` | `wait for` / `wait for each` outside `async to` / `stream to` |
| `E320` / `E321` | `emit` outside `stream to`, or returning a value inside `stream to` |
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
- **Idiomatic translation**: converts `camelCase`/`PascalCase`/`snake_case` names to plain-English Clarity identifiers (avoiding keyword collisions), interfaces/structs to `record`, discriminated unions/enums to `choice`, `(T, error)` / `Result<T, E>` to `T or fails with E`, `if err != nil` / `?` to `or fail`, `switch`/`match` to `check`/`when`, and loops/mutations to plain-English Clarity syntax.
- **Safe review workflow**: unsupported constructs are preserved as `// TODO(clarity-migrate): ...` comments and listed in `MIGRATION_REPORT.md` (`--report`). Pass `--verify` to run Clarity's static checker on the migrated output immediately.

---

## 9. Reviewing TypeScript / Go / Rust Code in Clarity Syntax (`clarity review`)

Use Clarity as a read-only code review lens over any TypeScript, Go, or Rust file, directory, stdin snippet, or Git diff — without creating a Clarity project:

```bash
# Review a file or directory directly in plain-English Clarity syntax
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
