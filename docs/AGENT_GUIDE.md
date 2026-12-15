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
