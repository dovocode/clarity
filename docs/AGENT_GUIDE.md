# Clarity language guide

## 1. Read a function from top to bottom

Use `public` to export a declaration, `function` to name an operation, and `returns` for its output. Use `camelCase` for values and `PascalCase` for types. Keep one decision per line.

```clarity
public record Item {
    title: Text
    price: Integer
    quantity: Integer
}

public function subtotal(items: List of Item) returns Integer or error Text {
    require items is not empty otherwise fail with "No items"
    return from items
        sum price * quantity
}
```

- Use `let` for a value and `variable` for a binding that will change. Write `set total to 0`, `increase total by 1` and `append item to items`. A copy such as `item with { quantity: 2 }` leaves the original intact.
- Use `Integer` for whole units and `Float` for binary floating point. TypeScript uses JavaScript numbers, so keep integer inputs and results within the safe integer range. Go and Rust use signed 64-bit integers.
- Use `Boolean`, `Text`, `Nothing`, `List of Item`, `Map of Text to Integer`, `optional Item`, `Item or error Text`, and `function(Item) returns Boolean`. Parenthesize nested types, for example `List of (Item or error Text)`.
- Put expressions inside braces in text, for example `"{item.title} costs {item.price}"`. Double the braces to print them literally.
- Call a function with `subtotal(items)`. Call a method with `ctx.text("ok", 200)`. A callback can follow the call as `with (item) { ... }`.
- Use `for each item in items`, `for each key, count in counts`, `for each i from 1 through 5` (includes 5), `from 0 up to 5` (excludes 5), `repeat 3 times`, `while`, `break` and `continue`.
- Older programs can keep `pub fn`, `->`, `Int`, `Whole`, `Decimal`, `Bool`, `T[]`, `T?`, `T ! E`, `mutable`, `var`, `succeed`, `else` and connector calls. Match any connectors declared by the function.

### Choose rows from a list

```clarity
let names = from items
    where quantity is positive
    order by price descending
    take 3
    select title
    distinct
```

Read the clauses in order. A bare field refers to the current record. Each `where` must produce a Boolean. Sorting accepts an Integer, Float or Text field and preserves input order on ties. The default order is ascending. The input stays unchanged.

`take` accepts an Integer. A nonpositive limit returns an empty list without running the filters. Without sorting, scanning stops as soon as the limit is reached. Here, removing duplicates comes after taking three rows, so two equal titles can leave fewer than three names. `distinct` keeps the first occurrence of each Text, Boolean or Integer.

Use `select Summary { title, price }` to construct a record with just the public fields. End a query with `first` for an optional value, or use `sum price * quantity` for a numeric total. An empty sum is zero. Use a loop for a per-row operation that waits or exits early with an error.

### State numeric rules explicitly

`is positive` and `is negative` both exclude zero. `is between 0 and 100` includes both ends. `clamp reading between -100 and 100` limits a value to the interval. Use a lower bound no greater than the upper bound.

`round raw * 100.0 to nearest` rounds the entire product and returns a Float. For money in whole cents, use `cents plus 21 percent rounded to nearest` or `cents minus discount percent rounded to nearest`. Both operands are Integers. Clarity rounds the final amount once. Ties go toward positive infinity, so 5 plus 10 percent gives 6 and −5 plus 10 percent gives −5. Check the allowed rate explicitly with `require`.

## 2. Handle missing values and errors

```clarity
let title = items[0]?.title or default "Unknown"
let amount = subtotal(items) or fail
```

- List and map reads return optional values. A missing key or index produces `none`. Use `?.` to read a field of an optional record. If the field is already optional, the result stays one level deep.
- Use `if customer exists { ... }` to narrow an immutable binding or `let customer = findCustomer(id) or return "Unknown"` to exit early. A missing value cannot be read as a record.
- Declare both outputs with `returns Receipt or error CheckoutError`. Use `return receipt` for success and `fail with declined` for a declared error case. The expected choice supplies the case name. Qualify it with the choice type when a local has the same name.
- `or fail` propagates a matching error. `or fail using describeError` maps it. `or fail with problem` supplies an error. `if result fails with reason { ... }` exposes the error to the failure branch. An exiting branch leaves the immutable result narrowed to its successful value.
- Use `parseInteger(text)`, `parseFloat(text)`, `divide(a, b)`, `allOk(results)`, `keysOf(counts)`, `size of items` and `join names with ", "`.

### Cleanup and concurrent work

Run [checkout.clarity](../examples/plain-english/checkout.clarity) to see success, decline, invalid input and a deadline.

```clarity
let reservation = reserveStock(order) or fail
always releaseStock(reservation)
let payment = await chargeCard(order.cents) or fail
```

Place `always` in the outer function body. It captures the arguments when execution reaches that line. Cleanup calls run once in reverse order when the function exits, including an early return or propagated error. Use a direct Clarity function returning Nothing. Async cleanup requires an async caller. Handle any cleanup errors inside the cleanup function.

```clarity
let status = checkStatus("sample")
    retry up to 3 times
    wait 2 seconds between attempts
    timeout after 10 seconds
```

Only declare a `retryable async function` when repeating the same arguments is safe. The compiler checks this declaration and the fallible signature. The author is responsible for making the operation idempotent. Arguments are evaluated once. Three retries allow four attempts. Successful calls stop immediately. Durations use whole seconds or milliseconds.

The deadline covers all attempts and waits. A zero deadline prevents the first call. The caller waits for an in-flight call to finish cleanup and discards a late result. A blocked host call can delay return past the deadline. Set a transport deadline too when calling external services. The error type must be Text (the value is `"timeout"`) or a choice with a unit case named `timeout`.

```clarity
let customer, orders = together {
    findCustomer(id)
    findOrders(id)
}

let receipts = for each order in orders
    run up to 3 at once
    collect checkout(order)
```

Use direct async calls that produce values. `together` waits for every call and binds each result in source order. The collection form runs batches up to the positive integer limit and returns results in input order. Each failed call keeps its own typed error. TypeScript uses promises, Go uses goroutines and Rust uses scoped threads. Concurrent side effects can occur in any order.

## 3. Deep Pattern Matching (`check`, `when`, `=>`, `or`, `if`)

`check` supports arbitrarily nested patterns across `Result`, `optional`, `choice`, `record`, `List`, and literals (`Integer`, `Float`, `Text`, `Boolean`), plus `or`-patterns and `if` guards:

```clarity
// Flat nested Result + Choice matching
check lookupOrderText(orderId) {
    when ok(body) => return ctx.text(body, 200)
    when error(invalidId(raw)) => return ctx.text("Invalid order id: {raw}", 400)
    when error(notFound(id)) => return ctx.text("Order {id} not found", 404)
}

// Or-patterns + `if` guards (Maranget exhaustiveness requires unguarded coverage)
check discount {
    when none or percentage(0) or fixed(0) => return amount
    when percentage(percent) if percent < 0 or percent > 100 => {
        fail with BillingError.invalidDiscount("Percentage must be between 0 and 100")
    }
    when percentage(percent) => {
        let saved = (amount * percent) / 100
        return amount - saved
    }
    when fixed(cents) if cents < 0 => {
        fail with BillingError.invalidDiscount("Fixed discount cannot be negative")
    }
    when fixed(cents) if cents > amount => return 0
    when fixed(cents) => return amount - cents
}

// Deep Record + List destructuring (`[]` + `[first, then rest]` is exhaustive)
check items {
    when [] => print("No items")
    when [LineItem { title, quantity: 1 }] => print("Single: {title}")
    when [first, then rest] => print("Head: {first.title}, +{rest.length} more")
}
```

- Omit payload bindings when unused (`when invalidId => return 400`, `when ok => print("done")`).
- Use `otherwise => ...` for a catch-all arm.
- In `when errorResponse(status, error)`, a Text field binds the name `error`. For a field of type `T or error E`, the pattern `error` matches only failures.
- For a single optional field, use `let firstTitle = items[0]?.title or default "Unknown"`.
- **`E310`** shows a case you missed. **`E311`** identifies a branch that can never run.

---

## 4. Classes, Receiver Calls, Callbacks & Dependency Injection

- Use `marked with Decorator(...)` on classes, `needs field: Type using Decorator(...)` for injected dependencies, `handling Decorator(...)` on methods, and `param: Type from Decorator(...)` on parameters.
- Use dot calls for methods and chained calls.
- Attach trailing callback blocks with `with (p1, p2) { ... }` or zero-arg `do { ... }`:

```clarity
app.get("/orders/:id") with (req, response) {
    let orderId: Text = req.params.id
    check lookupOrderText(orderId) {
        when ok(body) => response.status(200).send(body)
        when error(err) => {
            response.status(statusForError(err)).send(messageForError(err))
        }
    }
}

app.listen(port) do {
    print("Express server listening on http://127.0.0.1:{port}")
}
```

---

## 5. Lazy Async Streams (`stream function`, `emit`, `await for`)

`stream function` creates a **cold, pull-for-pull lazy** async stream (`Stream<T>`) across TypeScript (`async function*`), Go (`clarityrt.Stream[T]`), and Rust (`clarity_runtime::Stream<T>`, zero deps, `#![forbid(unsafe_code)]`). Producer code never executes before the first pull or after an early `break`.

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

Static checks: `E319` (`await` / `await for` outside `async function` / `stream function`), `E320` (`emit` outside `stream function` or inside a lambda), `E321` (`return <value>` or `or return` inside `stream function`), `E317` (`Stream<T>` is single-use and cannot be iterated twice).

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
    method stripPrefix(borrowed prefix: Text) from (borrowed self: Text) returns optional Text as "strip_prefix"
}

function extractHost(raw: Text) returns Text or error Text {
    let url = parseUrl(raw) or fail
    for target {
        on typescript, go {
            let host = hostname(url)
            if host is empty { fail with "URL has no host" }
            return host
        }
        on rust {
            let host = hostText(url) or fail with "URL has no host"
            return host
        }
    }
}
```

---

## 7. Safety Diagnostics Cheat Sheet

| Code | Meaning |
|---|---|
| `E101` / `E110` | Lexer / parser transfer diagnostics (guides `===`, `&&`, `||`, `!`, `??`, `?`, `let` to Clarity syntax) |
| `E302` | Invalid Map key type (only `Text`, `Integer`, `Boolean`) |
| `E305` | Mutating an immutable binding (declare with `variable` and update via `=`, `+=`, `-=`, `*=`, `/=`, `append`, `remove`, `map[k] = v`) |
| `E307` | Mismatched mixfix call phrase or invalid/duplicate/missing named argument |
| `E309` | Invalid pattern or inconsistent bindings across `or`-pattern branches |
| `E310` | Non-exhaustive `check` (prints the exact missing nested witness) |
| `E311` | Unreachable `check` arm (already covered by earlier unguarded arms) |
| `E312` | Missing `return` on a code path |
| `E313` | `or fail` used outside a function returning `T or error E` or stream emitting `T or error E` |
| `E316` | Mutating a captured outer `variable` inside a lambda |
| `E317` | Reusing a moved single-use external handle or `Stream<T>` |
| `E318` | Mutating a `List` or `Map` while iterating over it |
| `E319` | `await` / `await for` outside `async function` / `stream function` |
| `E320` / `E321` | `emit` outside `stream function`, or returning a value inside `stream function` |
| `E325` / `E326` | Missing capability (`uses` / `provide` / `handle`), or effectful/async/external call inside a `pure` function |
| `E327` | `resume(...)` called outside a `handle` effect handler |
| `E401` / `E402` | Missing target binding / conflicting cross-target binding signature |
| `E501` | Host type-checker error (`tsc`, `go build`/`go vet`, `cargo check`) mapped back to `.clarity` line |
| `E601` / `E602` | Disproved `ensure` postcondition / return refinement (`E601`) or call `require` / parameter refinement (`E602`) with minimal counterexample |
| `E603` / `E604` | Disproved record `invariant` (`E603`) or inline `prove` assertion (`E604`) |
| `E605` / `E606` | Possible division/modulo by zero (`E605`) or JavaScript safe-integer overflow (`E606` with `--check-js-safe-int`) |
| `E607` / `E608` | Model property violation with shortest finite or lasso counterexample (`E607`), or model state bound reached (`E608`) |
| `E609` | Property test failure with shrunk counterexample and deterministic `clr1_...` replay token |

---

## 8. Migrating Existing Codebases (`clarity migrate`)

Migrate an existing TypeScript (`.ts`), Go (`.go`), or Rust (`.rs`) project or single file to Clarity:

```bash
clarity migrate <path> [--from ts|go|rust|auto] [--out <dir>] [--entry <file>] [--dry-run] [--verify] [--report]
```

- **Auto-detection (`--from auto`)**: detects TypeScript (`package.json`/`tsconfig.json`), Go (`go.mod`), or Rust (`Cargo.toml`) from manifests or file counts.
- **Manifest preservation**: extracts project name, version, module/crate/package names, and dependencies from `package.json`, `go.mod`, and `Cargo.toml` into `clarity.toml`.
- **Idiomatic translation**: converts `camelCase`/`PascalCase`/`snake_case` names to single-token Clarity identifiers (avoiding keyword collisions), interfaces/structs to `record`, discriminated unions/enums to `choice`, `(T, error)` / `Result<T, E>` to `T or error E`, `if err != nil` / `?` to `or fail`, `switch`/`check` to compact `check` arms, and assignments to `let`, `variable` or `set`.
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

- `clarity diff` reads native Clarity and translates TypeScript, Go and Rust. It shows one context line by default. Change it with `--context 3`. Use `--full` for uncollapsed changes and original source.
- For a single recognized integer comparison, the compact view shows outcomes around the boundary. They describe the comparison alone. Native changes to percentage rates, row limits and concurrency limits also get concrete summaries.
- If the translations are identical, an edit involves TypeScript null or undefined, or translation warnings make the change uncertain, inspect the original lines. Translation is heuristic. The original source remains authoritative.
- **Output formats**: `text` (auto-colored in terminals, `--no-color` to disable), `markdown` (GitHub PR comment ready), and self-contained `html` (`--out <file>`).
- **Formal semantic diff (`--prove`)**: Pass `--prove` (optionally with `--solver dvc4|auto|z3|cvc5`) to prove per-function refactor equivalence (`PROVED EQUIVALENT`) or produce exact minimal counterexample inputs with `before` and `after` outputs (`BEHAVIOR CHANGED`).

---

## 10. Formal Verification & `dvc4` (`clarity verify`)

Clarity ships with its own zero-dependency, `#![forbid(unsafe_code)]` CDCL(T) + exact rational Simplex + array/sequence (`QF_ALIA`) theorem prover named **`dvc4`** (Dovo Verification Core 4), available both in-process inside `clarity verify` / `clarity lsp` / `clarity diff --prove` and as a standalone SMT-LIB2 CLI binary (`dvc4`). Optional external SMT-LIB2 solvers (`z3`, `cvc5`) are also supported via `--solver auto|dvc4|z3|cvc5`.

```bash
# Verify contracts, refinements, loop invariants, models, and property tests with dvc4
clarity verify examples/formal-verification --solver dvc4
clarity verify examples/formal-verification --emit-smtlib --check-js-safe-int --mermaid ./diagrams --conformance ./conformance --format json

# Replay a shrunk property failure deterministically
clarity verify src/main.clarity --replay clr1_...

# Run the standalone dvc4 SMT-LIB2 solver binary
dvc4 query.smt2
dvc4 --in < query.smt2
```

### Refinements, Contracts, Invariants, and Capabilities

```clarity
public type Percentage = Integer where value is between 0 and 100
public type PositiveCents = Integer where value is positive
public type Month = Integer where value is between 1 and 12

public record PriceQuote {
    subtotal: PositiveCents
    discount: Percentage
    total: Integer
    invariant total is at least 0
    invariant total is at most subtotal
}

public pure function applyDiscount(cents: PositiveCents, discount: Percentage) returns Integer
    ensure result is at least 0
    ensure result is at most cents
{
    return cents minus discount percent rounded to nearest
}

public capability Audit {
    function formatTag(label: Text) returns Text
}

public pure function countSteps(n: Integer) returns Integer
    require n is at least 0
    ensure result == n
{
    mutable total = 0
    for each i from 0 to n invariant total == i and i is at least 0 {
        set total to total + 1
    }
    prove total == n
    return total
}

public function formatReceipt(cents: PositiveCents, discount: Percentage) returns Text
    uses { Audit }
{
    let tag = Audit.formatTag("quote")
    return "{tag} total={applyDiscount(cents, discount)}"
}
```

- **Refinement-aware Maranget exhaustiveness**: matching on a bounded refined integer type such as `Month` (`1..=12`) is statically exhaustive when all 12 values are covered, with no catch-all arm needed. Missing any value reports the exact missing integer in `E310`.
- **Loop invariants and array/list theory**: attach `invariant <expr>` clauses to `while` and `for each` loops (`E610` verifies both entry base case and inductive step). `dvc4` natively models `List` lengths (`size of`), `append`, `from ... take`, and `item ... of ... or default` using `QF_ALIA` read-over-write and length axioms.
- **Runtime capability handlers**: declare typed effect interfaces with `[public] capability Name { function method(...) returns T }`. `pure function` bans `async`, `uses`, `print`, capability method calls, external host calls, and `provide` (`E326`). Effectful functions declare `uses { Name }`, call `Name.method(...)`, and callers either propagate `uses { Name }` or supply a concrete lexical handler via `provide { Name: { function method(...) { ... } } } { ... }` (`E325`), compiled to idiomatic typed interfaces/structs across TypeScript, Go, and Rust.

### Declarative State-Machine Models (`model`)

```clarity
public model Airlock {
    state {
        outerOpen: Boolean = false
        innerOpen: Boolean = false
        pressurized: Boolean = true
    }

    always "doors never both open": not (outerOpen and innerOpen)
    always eventually "can return to pressurized": pressurized
    when outerOpen leads to not outerOpen
    no deadlock
    fairness strong

    transition openOuter when not innerOpen and not pressurized { set outerOpen to true }
    transition closeOuter when outerOpen { set outerOpen to false }
    transition depressurize when not outerOpen and not innerOpen and pressurized { set pressurized to false }
    transition repressurize when not outerOpen and not innerOpen and not pressurized { set pressurized to true }
}
```

- `clarity verify` exhaustively explores the state graph with BFS (shortest finite counterexamples for `always` and `no deadlock`) and iterative Tarjan SCC liveness checking (`eventually`, `always eventually`, `when ... leads to ...` under `fairness none|weak|strong`, producing exact lasso counterexamples).
- `clarity build` compiles verified `model` declarations directly into production TypeScript, Go, and Rust state-machine types and step functions (`<Name>State`, `<Name>Action`, `create<Name>`/`create_<snake>`, `step<Name>`/`step_<snake>`).
- `clarity verify <path> --conformance <dir>` generates runnable TypeScript (`tsc --strict` + `node`), Go (`go test`), and Rust (`cargo test`) conformance suites that test every reachable state, enabled transition, and disabled guard against the generated production code.

### Deterministic Shrinking Property Tests (`property`)

```clarity
property "clampPercent stays in range" trials 200 seed 42 for (raw: Integer in -500..=500) {
    let pct = clampPercent(raw)
    prove pct is between 0 and 100
}
```

Supports `Integer`, `Boolean`, `Text`, `List of T`, `optional T`, `record`, and `choice` generators with structural delta/binary shrinking. Any failing trial is shrunk to a minimal counterexample and emits a deterministic `clr1_...` replay token for `clarity verify <path> --replay <token>`.

---

## 11. Native Compiler, Proof-Carrying Binaries & Resumable Algebraic Effects

### Direct Native Linux x86_64 ELF64 & WebAssembly 1.0 (`clarity compile` / `clarity inspect`)

Clarity compiles directly from typed SSA MIR to standalone Linux `x86_64` ELF64 executables and WebAssembly 1.0 (`.wasm`) modules with zero external dependencies (no LLVM, no `cc`, no `as`, no `ld`, no `libc`).

```bash
# Verify, optimize with dvc4 proof-guided passes + translation validation, and emit proof-carrying ELF64 + Wasm
clarity compile examples/formal-verification -o ./fv-native --emit-wasm ./fv.wasm --verify-opt

# Execute directly or run via clarity run
./fv-native
clarity run examples/formal-verification --target native
clarity run examples/formal-verification --target wasm

# Verify embedded BLAKE3 Merkle proof certificate offline (fails on any tamper)
clarity inspect ./fv-native
clarity inspect ./fv.wasm
```

- **Proof-Carrying Optimization (`ir::opt`)**: Uses `dvc4` to eliminate statically proved `AssertNonZero` / `AssertInBounds` runtime checks and prune impossible branches, while preserving runtime traps on unproved paths.
- **Alive2-Style Translation Validation (`--verify-opt` / `--cert`)**: Proves pre-optimization and post-optimization IR equivalence for pure integer/boolean functions with `dvc4`, failing compilation if any mismatch occurs.
- **BLAKE3 Content-Addressed Proof Certificates (`formal::cas`)**: Embeds a tamper-evident BLAKE3 Merkle certificate (canonical AST hash, canonical IR hash, per-function hashes, contract/model/check/TV counts) into an ELF `PT_NOTE` (`CLARITY`) segment and a Wasm `clarity.proof` custom section.

### Resumable Algebraic Effects (`handle` / `resume`)

In addition to lexical `provide` handlers, `handle` gives effect handlers a first-class delimited continuation `resume(...)` across TypeScript, Go, Rust (`#![forbid(unsafe_code)]`), native Linux `x86_64` ELF64, and WebAssembly 1.0:

```clarity
public capability Flip {
    function coin() returns Boolean
}

function chooseSum() returns Integer uses Flip {
    let a = if Flip.coin() { 10 } else { 20 }
    let b = if Flip.coin() { 1 } else { 2 }
    return a + b
}

function main() {
    let total = handle {
        Flip: {
            function coin() returns Integer {
                let t = resume(true)
                let f = resume(false)
                return t + f
            }
        }
    } {
        return chooseSum()
    }
    print("total={total}") // total=66
}
```

- **Zero-shot abort**: Return from the handler without calling `resume(...)` to short-circuit the computation.
- **One-shot intercept/transform**: Call `resume(value)` once to supply or transform the effect result.
- **Multi-shot resume**: Call `resume(...)` multiple times to branch and combine multiple execution paths (nondeterminism, search, backtracking).
- **Zero overhead when unused**: Selective CPS lowering only transforms functions whose runtime capabilities are handled by a `handle` block.

---

## 12. Built-In Testing Framework, TUI/GUI Libraries, Bundled Docs & `clarity learn`

### First-Class Unit Tests (`test "..."` + `clarity:test`)

```clarity
from "clarity:test" use { assertEqual, assertSnapshot, assertOk }

test "adds numbers" tag "unit" {
    assertEqual(2 + 2, 4)
}

skip test "pending hook" tag "slow" {
    assertEqual(1, 2)
}
```

- Run unit tests together with SMT contracts, models, properties, and static budgets via `clarity test <path>` (incrementally cached by BLAKE3).
- Run across host target test frameworks with `--target ts` (`node:test`), `--target go` (`go test`), `--target rust` (`cargo test`), or `--target all`.
- Filter by name or tag with `-k <query>` / `-k "#tag"` and export CI XML with `--junit <file>`.

### Terminal UI (`clarity:tui`) and Graphical UI (`clarity:gui`)

- **`clarity:tui`**: Zero-dependency ANSI/Unicode widgets (`panel`, `column`, `row`, `heading`, `badge`, `progress`, `list`, `tabs`, `table`, `inputBox`, `keyHints`), raw TTY event loop (`runApp`), and deterministic headless testing (`stepApp`, `renderText`, `renderAnsi`) across Clarity, TypeScript, Go, and Rust.
- **`clarity:gui`**: Zero-dependency declarative desktop and local-web UI (`window`, `card`, `column`, `row`, `heading`, `text`, `badge`, `button`, `input`, `checkbox`, `select`, `slider`, `progress`, `table`, `tabs`, `modal`, `barChart`).
  - Default backend (`defaultOptions`): native OS GUI bindings (Linux GTK3 with Tk fallback, macOS Cocoa/AppKit via JXA, Windows WinForms via PowerShell).
  - Opt-in web-engine shells: `chromiumOptions(...)` launches host Chromium/Chrome/Edge/Brave in frameless `--app=` mode; `electronOptions(...)` launches a hardened Electron `BrowserWindow` over a token-authenticated `127.0.0.1` loopback bridge.
  - Headless & deterministic tests: `headlessOptions(...)`, `CLARITY_GUI_HEADLESS=1`, `detectBackends()`, `stepApp`, `renderTree`, and `renderHtml`.

### Bundled Offline Docs and Interactive Curriculum

- `clarity docs [topic|E-code] [--list] [--search <query>] [--all] [--format text|markdown|html] [--out <file>]` (`clarity guide` alias): Offline documentation covering all guide topics, embedded repo guides, and every diagnostic from `E101` to `E615`.
- `clarity learn [list|start|check|hint|solution|reset] [lesson|--all] [--apply] [--dir <path>]`: Interactive 15-lesson curriculum (TUI on TTY, scriptable CLI in scripts) verified live by the real Clarity compiler, unit test runner, property engine, and `dvc4` SMT/model checker.

---

## 13. Batteries-Included Stdlib, Zero-Linker C FFI, Derives, `race`, Self-Hosting Compiler & Multi-Editor Support

- **14 zero-dependency battery modules** (17 total `clarity:*` modules): `clarity:json`, `clarity:sql` (B-Tree and `UNIQUE` secondary indexes, `EXPLAIN`, `UPDATE`, `DELETE`, `JOIN`/`LEFT JOIN`, `GROUP BY` aggregates, transactions, CRC-32 ACID WAL + `checkpoint` across Rust, TypeScript, and Go), `clarity:http` (HTTP/1.1, chunked HTTPS, RFC 9113 HTTP/2 `h2c` and verified TLS 1.3 `h2s` with ALPN `"h2"` + RFC 7541 Huffman HPACK across Rust, TypeScript `node:http2`, and Go, plus JSON-RPC 2.0), `clarity:tls` (RFC 8446 TLS 1.3 with constant-time bitsliced `TLS_AES_128_GCM_SHA256`, `TLS_AES_256_GCM_SHA384`, and `TLS_CHACHA20_POLY1305_SHA256`, branchless GHASH, X25519, HKDF-SHA256/SHA384, bidirectional HelloRetryRequest, Mutual TLS 1.3 `connectMtls`/`httpsFetchMtls`, RFC 5280 X.509 v3 chain verification with Ed25519, ECDSA P-256/P-384, RSA-PSS/PKCS1, `directoryName` constraints, RFC 6960 OCSP + RFC 5280 CRL `checkRevocation`, OS root CAs, ALPN, and full TypeScript/Go target parity including constant-time Go Poly1305), `clarity:async`, `clarity:compress` (Deflate/Zlib/Gzip/full RFC 8878 Zstd compressed-block decoding across Rust, TypeScript, and Go/Snappy/LZ4/TAR/ZIP), `clarity:regex` (linear-time PikeVM), `clarity:data` (TOML/YAML/CSV/CBOR/MessagePack/BLAKE3/SHA-256/diff/fuzzy/Markdown/syntax), `clarity:kv`, `clarity:media` (PNG/SVG/WAV/color/math), `clarity:telemetry`, `clarity:pg` (real TCP PG v3.0 + RFC 5802 SCRAM-SHA-256 + SQL bridge across Rust, TypeScript, and Go), `clarity:redis` (real TCP RESP2 across Rust, TypeScript, and Go), and `clarity:grpc` (Protobuf + LPM + HTTP/2 gRPC with `grpc-status` trailers).
- **Direct-native & Wasm `clarity:*` execution and uniform exit codes**: `clarity compile` lowers all `clarity:*` and `node:*` built-ins across all five binary targets (Linux x86_64 ELF64, Linux ARM64 ELF64, macOS ARM64 Mach-O, Windows PE32+ including native `WS2_32.dll` `serveHttpOnce`, and WebAssembly `clarity_host.call`) backed by the binary-framed `clarity __native-rt` coprocessor while preserving embedded proof certificates. Returning an `Integer` from `main()` sets the process exit status uniformly across `clarity run` (interpreter, `--target native`, `--target wasm`) and all five standalone binary targets.
- **Quad-platform zero-linker C FFI (`from c "<lib>"`)**: Declarative `from c "<lib>" { record ...; function ... }` supports signed 32-bit `Int32`/`CInt` (`int32_t`/`int` with sign-extended returns, 4-byte struct packing, and callback parameters), C-layout structs (including nested structs and HFA doubles), W^X AOT C-to-Clarity function-pointer callbacks (named functions and non-capturing lambdas, including `qsort`), variadic C functions (`...`, e.g. `snprintf`), and direct C memory intrinsics (`c_read_i64`, `c_write_i64`, `c_read_f64`, `c_write_f64`, `c_read_u8`, `c_write_u8`, `c_read_cstr`) across zero-linker dynamic ELF64 on Linux x86_64 and ARM64, signed dynamic Mach-O on macOS ARM64 (`__DATA,__got`, `LC_LOAD_DYLIB`, `LC_DYLD_INFO_ONLY`, Apple stack-variadic ABI, `LC_CODE_SIGNATURE`), multi-DLL PE32+ on Windows x64, and Wasm (`memory`, `clarity_alloc`, `__indirect_function_table`, `va_list`), with automatic `Text` <-> C string conversion across System V AMD64, AAPCS64, Microsoft x64, and Wasm32 ABIs.
- **Compile-time derives**: `record R derives Eq, Show, Json, SqlRow, Cli` generates `<r>Equals`, `<r>Show`, `<r>ToJson`, `<r>SqlColumns`, `<r>SqlCreateTable`, `<r>ToSqlInsert`, `<r>CliFlags`, and `<r>CliUsage`. `capability C derives HttpApi` generates `<c>HttpRoutes` and `<c>HttpSpecJson`.
- **Structured `race { ... }`**: Evaluates competing branches and binds the winning result across Clarity (deterministic virtual-clock winner when `setDeterministic(true)` is enabled), TypeScript, Go, Rust, and native IR.
- **`clarity:gui` GPU canvas and motion**: `gpuOptions`, `canvas`, `springStep`, `easing`, and headless `renderPng` work across all targets with automatic headless fallback on display-less Linux hosts.
- **Self-hosting compiler (`compiler/`)**: Clarity-in-Clarity compiler (`tokenize` -> `parseFunctions` -> `checkFunctions` -> `emitIr` / `emitTypeScript` / `emitGo` / `emitRust` + BLAKE3 hash) with `dvc4` proofs and 4-target test parity.
- **Editors (`editors/`)**: Packages and configs for VS Code, Zed, Neovim, and Sublime Text wired to `clarity lsp`.
