use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use crate::ast::Target;
use crate::diagnostics::render_diagnostics;
use crate::formal::smt::SolverMode;
use crate::formal::{FormalVerifyOptions, verify_program};
use crate::lsp::json::{JsonValue, parse_json};
use crate::runtime::{UnitTestVerdict, run_program_unit_tests};
use crate::tui_host::{self, TuiKeyEvent, TuiNode};

#[derive(Debug, Clone, Copy)]
pub struct Lesson {
    pub number: usize,
    pub id: &'static str,
    pub title: &'static str,
    pub category: &'static str,
    pub summary: &'static str,
    pub instructions: &'static str,
    pub hint: &'static str,
    pub starter: &'static str,
    pub solution: &'static str,
    pub verify_formal: bool,
}

#[derive(Debug, Clone)]
pub struct LessonCheckResult {
    pub lesson_id: String,
    pub passed: bool,
    pub tests_passed: usize,
    pub tests_failed: usize,
    pub contracts_proved: usize,
    pub models_proved: usize,
    pub properties_passed: usize,
    pub message: String,
}

const PROGRESS_FILE: &str = ".clarity-learn-progress.json";

const LESSONS: &[Lesson] = &[
    Lesson {
        number: 1,
        id: "01-hello-functions",
        title: "Functions, Types, and Interpolation",
        category: "Foundations",
        summary: "Write typed functions and interpolated strings verified by unit tests.",
        instructions: "Complete `greet(name)` to return \"Hello, {name}!\" and `doubleValue(n)` to return `n * 2`.",
        hint: "Use string interpolation \"Hello, {name}!\" and return `n * 2`.",
        starter: r#"from "clarity:test" use { assertEqual }

function greet(name: Text) returns Text {
    // TODO: return "Hello, {name}!"
    return "TODO"
}

pure function doubleValue(n: Integer) returns Integer {
    // TODO: return n * 2
    return n
}

test "greet formats name" {
    assertEqual(greet("Clarity"), "Hello, Clarity!")
}

test "doubleValue multiplies by 2" {
    assertEqual(doubleValue(21), 42)
    assertEqual(doubleValue(-5), -10)
}
"#,
        solution: r#"from "clarity:test" use { assertEqual }

function greet(name: Text) returns Text {
    return "Hello, {name}!"
}

pure function doubleValue(n: Integer) returns Integer {
    return n * 2
}

test "greet formats name" {
    assertEqual(greet("Clarity"), "Hello, Clarity!")
}

test "doubleValue multiplies by 2" {
    assertEqual(doubleValue(21), 42)
    assertEqual(doubleValue(-5), -10)
}
"#,
        verify_formal: false,
    },
    Lesson {
        number: 2,
        id: "02-records-choices",
        title: "Records, Immutable Updates, and Choices",
        category: "Foundations",
        summary: "Model domain data with records, copy-with updates, and tagged choices.",
        instructions: "Update `applyBonus` to return a copy of `player` with `score` increased by `bonus`, and make `rankLabel` describe each `Rank` variant.",
        hint: "Use `player with { score: player.score + bonus }` and `check rank { when novice => ... when pro(stars) => ... }`.",
        starter: r#"from "clarity:test" use { assertEqual }

record Player {
    name: Text
    score: Integer
}

choice Rank {
    novice
    pro(stars: Integer)
}

function applyBonus(player: Player, bonus: Integer) returns Player {
    // TODO: return a new Player with score + bonus
    return player
}

function rankLabel(rank: Rank) returns Text {
    check rank {
        when novice => return "Novice"
        when pro(stars) => return "TODO"
    }
}

test "applyBonus leaves original player intact" {
    let base = Player { name: "Ada", score: 100 }
    let boosted = applyBonus(base, 25)
    assertEqual(base.score, 100)
    assertEqual(boosted.score, 125)
}

test "rankLabel formats variants" {
    assertEqual(rankLabel(Rank.novice), "Novice")
    assertEqual(rankLabel(Rank.pro(3)), "Pro (3 stars)")
}
"#,
        solution: r#"from "clarity:test" use { assertEqual }

record Player {
    name: Text
    score: Integer
}

choice Rank {
    novice
    pro(stars: Integer)
}

function applyBonus(player: Player, bonus: Integer) returns Player {
    return player with { score: player.score + bonus }
}

function rankLabel(rank: Rank) returns Text {
    check rank {
        when novice => return "Novice"
        when pro(stars) => return "Pro ({stars} stars)"
    }
}

test "applyBonus leaves original player intact" {
    let base = Player { name: "Ada", score: 100 }
    let boosted = applyBonus(base, 25)
    assertEqual(base.score, 100)
    assertEqual(boosted.score, 125)
}

test "rankLabel formats variants" {
    assertEqual(rankLabel(Rank.novice), "Novice")
    assertEqual(rankLabel(Rank.pro(3)), "Pro (3 stars)")
}
"#,
        verify_formal: false,
    },
    Lesson {
        number: 3,
        id: "03-exhaustive-matching",
        title: "Exhaustive Pattern Matching and Guards",
        category: "Foundations",
        summary: "Use nested patterns, `or`-patterns, and `if` guards in `check` statements.",
        instructions: "Fix `discountAmount` so percentage discounts compute `(amount * pct) / 100`, capped fixed discounts never exceed `amount`, and zero discounts return 0.",
        hint: "Add arms for `when percentage(pct)` and `when fixed(cents) if cents > amount => return amount`.",
        starter: r#"from "clarity:test" use { assertEqual }

choice Discount {
    none
    percentage(pct: Integer)
    fixed(cents: Integer)
}

function discountAmount(amount: Integer, discount: Discount) returns Integer {
    check discount {
        when none or percentage(0) or fixed(0) => return 0
        when percentage(pct) => return 0
        when fixed(cents) => return cents
    }
}

test "percentage discount computes share" {
    assertEqual(discountAmount(200, Discount.percentage(15)), 30)
}

test "fixed discount caps at amount" {
    assertEqual(discountAmount(50, Discount.fixed(80)), 50)
    assertEqual(discountAmount(50, Discount.fixed(20)), 20)
}

test "zero discounts return zero" {
    assertEqual(discountAmount(100, Discount.none), 0)
    assertEqual(discountAmount(100, Discount.percentage(0)), 0)
}
"#,
        solution: r#"from "clarity:test" use { assertEqual }

choice Discount {
    none
    percentage(pct: Integer)
    fixed(cents: Integer)
}

function discountAmount(amount: Integer, discount: Discount) returns Integer {
    check discount {
        when none or percentage(0) or fixed(0) => return 0
        when percentage(pct) => return (amount * pct) / 100
        when fixed(cents) if cents > amount => return amount
        when fixed(cents) => return cents
    }
}

test "percentage discount computes share" {
    assertEqual(discountAmount(200, Discount.percentage(15)), 30)
}

test "fixed discount caps at amount" {
    assertEqual(discountAmount(50, Discount.fixed(80)), 50)
    assertEqual(discountAmount(50, Discount.fixed(20)), 20)
}

test "zero discounts return zero" {
    assertEqual(discountAmount(100, Discount.none), 0)
    assertEqual(discountAmount(100, Discount.percentage(0)), 0)
}
"#,
        verify_formal: false,
    },
    Lesson {
        number: 4,
        id: "04-error-handling",
        title: "Explicit Error Handling and Optionals",
        category: "Foundations",
        summary: "Validate input with `require ... otherwise fail`, propagate with `or fail`, and recover with `or default`.",
        instructions: "Implement `parsePort(raw)` to reject empty text, parse an Integer with `parseInteger(raw) or fail`, and fail when outside `1..=65535`.",
        hint: "Use `require raw is not empty otherwise fail with \"Empty port\"`, then `let port = parseInteger(raw) or fail`, then check `port < 1 or port > 65535`.",
        starter: r#"from "clarity:test" use { assertEqual, assertOk, assertError }

function parsePort(raw: Text) returns Integer or error Text {
    // TODO: validate non-empty, parse integer, and enforce 1..=65535
    return 0
}

function portOrDefault(raw: Text, fallback: Integer) returns Integer {
    return parsePort(raw) or default fallback
}

test "accepts valid ports" {
    let port = assertOk(parsePort("8080"))
    assertEqual(port, 8080)
}

test "rejects invalid ports" {
    let emptyErr = assertError(parsePort(""))
    assertEqual(emptyErr, "Empty port")
    let rangeErr = assertError(parsePort("70000"))
    assertEqual(rangeErr, "Port out of range")
    assertEqual(portOrDefault("not-a-number", 3000), 3000)
}
"#,
        solution: r#"from "clarity:test" use { assertEqual, assertOk, assertError }

function parsePort(raw: Text) returns Integer or error Text {
    require raw is not empty otherwise fail with "Empty port"
    let port = parseInteger(raw) or fail
    if port < 1 or port > 65535 {
        fail with "Port out of range"
    }
    return port
}

function portOrDefault(raw: Text, fallback: Integer) returns Integer {
    return parsePort(raw) or default fallback
}

test "accepts valid ports" {
    let port = assertOk(parsePort("8080"))
    assertEqual(port, 8080)
}

test "rejects invalid ports" {
    let emptyErr = assertError(parsePort(""))
    assertEqual(emptyErr, "Empty port")
    let rangeErr = assertError(parsePort("70000"))
    assertEqual(rangeErr, "Port out of range")
    assertEqual(portOrDefault("not-a-number", 3000), 3000)
}
"#,
        verify_formal: false,
    },
    Lesson {
        number: 5,
        id: "05-collection-queries",
        title: "Declarative Collection Queries",
        category: "Data",
        summary: "Filter, sort, slice, and sum lists using Clarity's `from ... where ... select` queries.",
        instructions: "Complete `topActiveNames` to pick active items ordered by score descending (top 2), and `totalActiveScore` to sum active scores.",
        hint: "Use `from items where active order by score descending take 2 select name` and `from items where active sum score`.",
        starter: r#"from "clarity:test" use { assertEqual }

record Entry {
    name: Text
    score: Integer
    active: Boolean
}

function topActiveNames(items: List of Entry) returns List of Text {
    // TODO: filter active, order by score descending, take 2, select name
    return []
}

function totalActiveScore(items: List of Entry) returns Integer {
    // TODO: sum score of active entries
    return 0
}

test "queries filter, sort, and sum" {
    let items = [
        Entry { name: "beta", score: 70, active: true },
        Entry { name: "offline", score: 99, active: false },
        Entry { name: "alpha", score: 95, active: true },
        Entry { name: "gamma", score: 80, active: true }
    ]
    assertEqual(topActiveNames(items), ["alpha", "gamma"])
    assertEqual(totalActiveScore(items), 245)
}
"#,
        solution: r#"from "clarity:test" use { assertEqual }

record Entry {
    name: Text
    score: Integer
    active: Boolean
}

function topActiveNames(items: List of Entry) returns List of Text {
    return from items
        where active
        order by score descending
        take 2
        select name
}

function totalActiveScore(items: List of Entry) returns Integer {
    return from items
        where active
        sum score
}

test "queries filter, sort, and sum" {
    let items = [
        Entry { name: "beta", score: 70, active: true },
        Entry { name: "offline", score: 99, active: false },
        Entry { name: "alpha", score: 95, active: true },
        Entry { name: "gamma", score: 80, active: true }
    ]
    assertEqual(topActiveNames(items), ["alpha", "gamma"])
    assertEqual(totalActiveScore(items), 245)
}
"#,
        verify_formal: false,
    },
    Lesson {
        number: 6,
        id: "06-unit-testing",
        title: "First-Class Unit Tests and Snapshots",
        category: "Testing",
        summary: "Use tagged `test` blocks, rich assertions, and line-diff `assertSnapshot`.",
        instructions: "Fix `formatReceipt` so it outputs two lines: \"Item: {title}\" and \"Total: ${cents}\", matching the snapshot test.",
        hint: "Return `\"Item: {title}\\nTotal: ${cents}\"`.",
        starter: r#"from "clarity:test" use { assertContains, assertSnapshot, assertBetween }

function formatReceipt(title: Text, cents: Integer) returns Text {
    // TODO: match the expected two-line snapshot
    return "Item: {title}"
}

test "receipt snapshot matches" tag "unit" {
    let actual = formatReceipt("Keyboard", 12900)
    assertContains(actual, "Keyboard")
    assertSnapshot("receipt", actual, "Item: Keyboard\nTotal: $12900")
}

test "price range check" tag "unit" {
    assertBetween(12900, 100, 50000)
}
"#,
        solution: r#"from "clarity:test" use { assertContains, assertSnapshot, assertBetween }

function formatReceipt(title: Text, cents: Integer) returns Text {
    return "Item: {title}\nTotal: ${cents}"
}

test "receipt snapshot matches" tag "unit" {
    let actual = formatReceipt("Keyboard", 12900)
    assertContains(actual, "Keyboard")
    assertSnapshot("receipt", actual, "Item: Keyboard\nTotal: $12900")
}

test "price range check" tag "unit" {
    assertBetween(12900, 100, 50000)
}
"#,
        verify_formal: false,
    },
    Lesson {
        number: 7,
        id: "07-property-testing",
        title: "Property-Based Testing with Shrinking",
        category: "Testing",
        summary: "Verify universal invariants across hundreds of deterministic trials with shrinking.",
        instructions: "Fix `clampPercent(raw)` so it clamps any integer into `0..=100`, making the property test pass for all generated inputs.",
        hint: "If `raw < 0` return 0; if `raw > 100` return 100; otherwise return `raw`.",
        starter: r#"from "clarity:test" use { assertEqual }

pure function clampPercent(raw: Integer) returns Integer {
    // BUG: forgets to clamp negative numbers and values above 100
    return raw
}

property "clampPercent always stays between 0 and 100" trials 120 seed 7 for (raw: Integer in -500..=500) {
    let clamped = clampPercent(raw)
    prove clamped is between 0 and 100
}

test "clampPercent edge cases" {
    assertEqual(clampPercent(-10), 0)
    assertEqual(clampPercent(42), 42)
    assertEqual(clampPercent(250), 100)
}
"#,
        solution: r#"from "clarity:test" use { assertEqual }

pure function clampPercent(raw: Integer) returns Integer {
    if raw < 0 { return 0 }
    if raw > 100 { return 100 }
    return raw
}

property "clampPercent always stays between 0 and 100" trials 120 seed 7 for (raw: Integer in -500..=500) {
    let clamped = clampPercent(raw)
    prove clamped is between 0 and 100
}

test "clampPercent edge cases" {
    assertEqual(clampPercent(-10), 0)
    assertEqual(clampPercent(42), 42)
    assertEqual(clampPercent(250), 100)
}
"#,
        verify_formal: true,
    },
    Lesson {
        number: 8,
        id: "08-contracts-refinements",
        title: "SMT Contracts and Refinement Proofs (dvc4)",
        category: "Formal Verification",
        summary: "Prove postconditions and safe division statically with Clarity's built-in `dvc4` solver.",
        instructions: "Fix `safeDeposit` and `absDiff` so `dvc4` proves all `ensure` postconditions statically.",
        hint: "In `safeDeposit`, return `balance + amount`. In `absDiff`, return `a - b` when `a >= b`, else `b - a`.",
        starter: r#"from "clarity:test" use { assertEqual }

type NonNegative = Integer where value is at least 0

pure function safeDeposit(balance: NonNegative, amount: NonNegative) returns Integer
    ensure result is at least balance
    ensure result is at least 0
{
    // BUG: subtracts instead of adding, violating `ensure result is at least balance`
    return balance - amount
}

pure function absDiff(a: Integer, b: Integer) returns Integer
    ensure result is at least 0
{
    // BUG: can return negative when a < b
    return a - b
}

test "verified arithmetic" {
    assertEqual(safeDeposit(100, 40), 140)
    assertEqual(absDiff(3, 10), 7)
}
"#,
        solution: r#"from "clarity:test" use { assertEqual }

type NonNegative = Integer where value is at least 0

pure function safeDeposit(balance: NonNegative, amount: NonNegative) returns Integer
    ensure result is at least balance
    ensure result is at least 0
{
    return balance + amount
}

pure function absDiff(a: Integer, b: Integer) returns Integer
    ensure result is at least 0
{
    if a >= b {
        return a - b
    }
    return b - a
}

test "verified arithmetic" {
    assertEqual(safeDeposit(100, 40), 140)
    assertEqual(absDiff(3, 10), 7)
}
"#,
        verify_formal: true,
    },
    Lesson {
        number: 9,
        id: "09-state-models",
        title: "Exhaustive State-Machine Model Checking",
        category: "Formal Verification",
        summary: "Prove safety invariants and deadlock freedom over every reachable state.",
        instructions: "Add the missing guard on `openOuter` so both airlock doors can never be open at the same time.",
        hint: "Guard `openOuter` with `when not innerOpen and not outerOpen`.",
        starter: r#"model SafeAirlock {
    state {
        outerOpen: Boolean = false
        innerOpen: Boolean = false
    }

    always "doors never both open": not (outerOpen and innerOpen)
    no deadlock

    // BUG: missing guard allows outerOpen while innerOpen is true!
    transition openOuter when not outerOpen { set outerOpen to true }
    transition closeOuter when outerOpen { set outerOpen to false }
    transition openInner when not outerOpen and not innerOpen { set innerOpen to true }
    transition closeInner when innerOpen { set innerOpen to false }
}
"#,
        solution: r#"model SafeAirlock {
    state {
        outerOpen: Boolean = false
        innerOpen: Boolean = false
    }

    always "doors never both open": not (outerOpen and innerOpen)
    no deadlock

    transition openOuter when not innerOpen and not outerOpen { set outerOpen to true }
    transition closeOuter when outerOpen { set outerOpen to false }
    transition openInner when not outerOpen and not innerOpen { set innerOpen to true }
    transition closeInner when innerOpen { set innerOpen to false }
}
"#,
        verify_formal: true,
    },
    Lesson {
        number: 10,
        id: "10-capabilities",
        title: "Capabilities and Deterministic Injection",
        category: "Architecture",
        summary: "Isolate I/O behind typed capabilities and provide deterministic mocks in tests.",
        instructions: "Complete `isTokenExpired` using `Clock.nowMs() > expiresAtMs` and provide a deterministic `Clock` returning `5000` in the test.",
        hint: "Inside `isTokenExpired`, return `Clock.nowMs() > expiresAtMs`. In the test, return `5000` from `Clock.nowMs`.",
        starter: r#"from "clarity:test" use { assertTrue, assertFalse }

capability Clock {
    function nowMs() returns Integer
}

function isTokenExpired(expiresAtMs: Integer) returns Boolean uses { Clock } {
    // TODO: compare Clock.nowMs() against expiresAtMs
    return false
}

test "deterministic clock checks expiration" {
    provide {
        Clock: {
            function nowMs() returns Integer { return 5000 }
        }
    } {
        assertTrue(isTokenExpired(4000), "token expiring at 4000ms must be expired at 5000ms")
        assertFalse(isTokenExpired(9000), "token expiring at 9000ms must still be valid at 5000ms")
    }
}
"#,
        solution: r#"from "clarity:test" use { assertTrue, assertFalse }

capability Clock {
    function nowMs() returns Integer
}

function isTokenExpired(expiresAtMs: Integer) returns Boolean uses { Clock } {
    return Clock.nowMs() > expiresAtMs
}

test "deterministic clock checks expiration" {
    provide {
        Clock: {
            function nowMs() returns Integer { return 5000 }
        }
    } {
        assertTrue(isTokenExpired(4000), "token expiring at 4000ms must be expired at 5000ms")
        assertFalse(isTokenExpired(9000), "token expiring at 9000ms must still be valid at 5000ms")
    }
}
"#,
        verify_formal: false,
    },
    Lesson {
        number: 11,
        id: "11-tui-apps",
        title: "Building and Testing TUI Apps (clarity:tui)",
        category: "User Interfaces",
        summary: "Compose terminal widgets and verify keystroke flows headlessly with `stepApp`.",
        instructions: "Handle the \"+\" key in `updateCounter` to increment `count` by 1 so the headless TUI test sees \"Count: 2\".",
        hint: "When `ev.key == \"+\"`, return `some(CounterState { count: s.count + 1 })`.",
        starter: r#"from "clarity:tui" use {
    TuiNode, TuiKeyEvent, panel, column, heading, text, progress, keyHints,
    stepApp, renderText, keyEvent
}
from "clarity:test" use { assertContains }

record CounterState {
    count: Integer
}

function viewCounter(s: CounterState) returns TuiNode {
    return panel("TUI Counter", column([
        heading("Live Counter"),
        text("Count: {s.count}"),
        progress("Target", s.count, 5),
        keyHints(["+ increment", "q quit"])
    ]))
}

function updateCounter(s: CounterState, ev: TuiKeyEvent) returns optional CounterState {
    if ev.key == "q" { return none }
    // TODO: handle "+" to increment s.count
    return some(s)
}

test "tui stepApp replays keystrokes deterministically" {
    let finalNode = stepApp(
        CounterState { count: 0 },
        [keyEvent("+", false, false), keyEvent("+", false, false)],
        viewCounter,
        updateCounter
    )
    let frame = renderText(finalNode, 60, 16)
    assertContains(frame, "TUI Counter")
    assertContains(frame, "Count: 2")
}
"#,
        solution: r#"from "clarity:tui" use {
    TuiNode, TuiKeyEvent, panel, column, heading, text, progress, keyHints,
    stepApp, renderText, keyEvent
}
from "clarity:test" use { assertContains }

record CounterState {
    count: Integer
}

function viewCounter(s: CounterState) returns TuiNode {
    return panel("TUI Counter", column([
        heading("Live Counter"),
        text("Count: {s.count}"),
        progress("Target", s.count, 5),
        keyHints(["+ increment", "q quit"])
    ]))
}

function updateCounter(s: CounterState, ev: TuiKeyEvent) returns optional CounterState {
    if ev.key == "q" { return none }
    if ev.key == "+" { return some(CounterState { count: s.count + 1 }) }
    return some(s)
}

test "tui stepApp replays keystrokes deterministically" {
    let finalNode = stepApp(
        CounterState { count: 0 },
        [keyEvent("+", false, false), keyEvent("+", false, false)],
        viewCounter,
        updateCounter
    )
    let frame = renderText(finalNode, 60, 16)
    assertContains(frame, "TUI Counter")
    assertContains(frame, "Count: 2")
}
"#,
        verify_formal: false,
    },
    Lesson {
        number: 12,
        id: "12-gui-apps",
        title: "Declarative Native and Chromium GUI Apps (clarity:gui)",
        category: "User Interfaces",
        summary: "Build cross-platform GUI apps targeting native OS widgets by default or opt-in Chromium/Electron.",
        instructions: "Handle the \"deploy\" button click in `updateApp` by setting `deployed` to `true` and incrementing `releases` by 1.",
        hint: "When `ev.actionId == \"deploy\"`, return `some(AppState { deployed: true, releases: s.releases + 1 })`.",
        starter: r#"from "clarity:gui" use {
    GuiNode, GuiEvent, defaultOptions, chromiumOptions, electronOptions,
    window, card, row, heading, text, badge, button,
    event, stepApp, renderTree, renderHtml
}
from "clarity:test" use { assertContains, assertEqual }

record AppState {
    deployed: Boolean
    releases: Integer
}

function viewApp(s: AppState) returns GuiNode {
    let statusText = if s.deployed { "Live" } else { "Draft" }
    let tone = if s.deployed { "success" } else { "warning" }
    return window("Release Console", [
        card("Status", [
            heading("Clarity Release Console"),
            row([
                badge(statusText, tone),
                text("Releases: {s.releases}")
            ]),
            button("deploy", "Deploy Release", "primary")
        ])
    ])
}

function updateApp(s: AppState, ev: GuiEvent) returns optional AppState {
    // TODO: handle ev.actionId == "deploy"
    return some(s)
}

test "gui backend options support native default and opt-in shells" {
    assertEqual(defaultOptions("Demo").backend, "native")
    assertEqual(chromiumOptions("Demo", 1024, 720).backend, "chromium")
    assertEqual(electronOptions("Demo", 1024, 720).backend, "electron")
}

test "gui stepApp updates widget tree and HTML" {
    let finalNode = stepApp(
        AppState { deployed: false, releases: 0 },
        [event("click", "deploy", "")],
        viewApp,
        updateApp
    )
    let tree = renderTree(finalNode)
    let html = renderHtml(finalNode, "Release Console", "dark")
    assertContains(tree, "Badge[success] \"Live\"")
    assertContains(tree, "Releases: 1")
    assertContains(html, "Deploy Release")
}
"#,
        solution: r#"from "clarity:gui" use {
    GuiNode, GuiEvent, defaultOptions, chromiumOptions, electronOptions,
    window, card, row, heading, text, badge, button,
    event, stepApp, renderTree, renderHtml
}
from "clarity:test" use { assertContains, assertEqual }

record AppState {
    deployed: Boolean
    releases: Integer
}

function viewApp(s: AppState) returns GuiNode {
    let statusText = if s.deployed { "Live" } else { "Draft" }
    let tone = if s.deployed { "success" } else { "warning" }
    return window("Release Console", [
        card("Status", [
            heading("Clarity Release Console"),
            row([
                badge(statusText, tone),
                text("Releases: {s.releases}")
            ]),
            button("deploy", "Deploy Release", "primary")
        ])
    ])
}

function updateApp(s: AppState, ev: GuiEvent) returns optional AppState {
    if ev.actionId == "deploy" {
        return some(AppState { deployed: true, releases: s.releases + 1 })
    }
    return some(s)
}

test "gui backend options support native default and opt-in shells" {
    assertEqual(defaultOptions("Demo").backend, "native")
    assertEqual(chromiumOptions("Demo", 1024, 720).backend, "chromium")
    assertEqual(electronOptions("Demo", 1024, 720).backend, "electron")
}

test "gui stepApp updates widget tree and HTML" {
    let finalNode = stepApp(
        AppState { deployed: false, releases: 0 },
        [event("click", "deploy", "")],
        viewApp,
        updateApp
    )
    let tree = renderTree(finalNode)
    let html = renderHtml(finalNode, "Release Console", "dark")
    assertContains(tree, "Badge[success] \"Live\"")
    assertContains(tree, "Releases: 1")
    assertContains(html, "Deploy Release")
}
"#,
        verify_formal: false,
    },
    Lesson {
        number: 13,
        id: "13-derives",
        title: "Compile-Time Derives (Eq, Show, Json, SqlRow, Cli, HttpApi)",
        category: "Language",
        summary: "Synthesize equality, JSON, SQL DDL/INSERT, CLI flags, and HTTP API route manifests with zero boilerplate.",
        instructions: "Add `derives Eq, Show, Json, SqlRow, Cli` to `record Invoice` and `derives HttpApi` to `capability Billing` so all derived helper tests pass.",
        hint: "Write `record Invoice derives Eq, Show, Json, SqlRow, Cli { ... }` and `capability Billing derives HttpApi { ... }`. Derived helper names use lowerCamelCase prefixes: `invoiceEquals`, `invoiceToJson`, `invoiceToSqlInsert`, `invoiceCliFlags`, and `billingHttpSpecJson`.",
        starter: r#"from "clarity:test" use { assertEqual, assertTrue, assertContains }

// TODO: Add `derives Eq, Show, Json, SqlRow, Cli` to Invoice.
record Invoice {
    id: Integer
    customer: Text
    paid: Boolean
}

// TODO: Add `derives HttpApi` to Billing.
capability Billing {
    function charge(invoiceId: Integer) returns Boolean
}

test "derived record and capability helpers work" {
    let a = Invoice { id: 7, customer: "Ada", paid: true }
    let b = Invoice { id: 7, customer: "Ada", paid: true }
    assertTrue(invoiceEquals(a, b), "derived Eq")
    assertContains(invoiceShow(a), "Ada")
    assertContains(invoiceToJson(a), "\"customer\":\"Ada\"")
    assertContains(invoiceToSqlInsert("invoices", a), "INSERT INTO invoices")
    assertEqual(length of invoiceCliFlags(), 3)
    assertContains(billingHttpSpecJson(), "/billing/charge")
}
"#,
        solution: r#"from "clarity:test" use { assertEqual, assertTrue, assertContains }

record Invoice derives Eq, Show, Json, SqlRow, Cli {
    id: Integer
    customer: Text
    paid: Boolean
}

capability Billing derives HttpApi {
    function charge(invoiceId: Integer) returns Boolean
}

test "derived record and capability helpers work" {
    let a = Invoice { id: 7, customer: "Ada", paid: true }
    let b = Invoice { id: 7, customer: "Ada", paid: true }
    assertTrue(invoiceEquals(a, b), "derived Eq")
    assertContains(invoiceShow(a), "Ada")
    assertContains(invoiceToJson(a), "\"customer\":\"Ada\"")
    assertContains(invoiceToSqlInsert("invoices", a), "INSERT INTO invoices")
    assertEqual(length of invoiceCliFlags(), 3)
    assertContains(billingHttpSpecJson(), "/billing/charge")
}
"#,
        verify_formal: false,
    },
    Lesson {
        number: 14,
        id: "14-concurrency-race",
        title: "Structured Concurrency (race + clarity:async)",
        category: "Concurrency",
        summary: "Use `race { ... }` and the deterministic virtual clock in `clarity:async` to test latency-sensitive logic without wall-clock sleeps.",
        instructions: "Enable deterministic virtual time with `setDeterministic(true)` and return the faster branch from `race { ... }`.",
        hint: "Use `let winner = race { slow: slowMirror(), fast: fastMirror() }` inside `pickFastest()`. With `setDeterministic(true)` active, the branch with the lower `sleep` wins.",
        starter: r#"from "clarity:async" use { setDeterministic, sleep, nowMs }
from "clarity:test" use { assertEqual }

function slowMirror() returns Text {
    let _ = sleep(80)
    return "slow-replica"
}

function fastMirror() returns Text {
    let _ = sleep(10)
    return "fast-replica"
}

function pickFastest() returns Text {
    // TODO: Race slowMirror() vs fastMirror() so the lowest virtual latency wins.
    return slowMirror()
}

test "deterministic race picks lowest virtual latency branch" {
    let _ = setDeterministic(true)
    let start = nowMs()
    let chosen = pickFastest()
    assertEqual(chosen, "fast-replica")
    assertEqual(nowMs() - start, 10)
}
"#,
        solution: r#"from "clarity:async" use { setDeterministic, sleep, nowMs }
from "clarity:test" use { assertEqual }

function slowMirror() returns Text {
    let _ = sleep(80)
    return "slow-replica"
}

function fastMirror() returns Text {
    let _ = sleep(10)
    return "fast-replica"
}

function pickFastest() returns Text {
    let winner = race {
        slow: slowMirror()
        fast: fastMirror()
    }
    return winner
}

test "deterministic race picks lowest virtual latency branch" {
    let _ = setDeterministic(true)
    let start = nowMs()
    let chosen = pickFastest()
    assertEqual(chosen, "fast-replica")
    assertEqual(nowMs() - start, 10)
}
"#,
        verify_formal: false,
    },
    Lesson {
        number: 15,
        id: "15-batteries-stdlib",
        title: "Batteries-Included Stdlib (SQL, Zstd, CBOR, BLAKE3)",
        category: "Libraries",
        summary: "Combine `clarity:sql`, `clarity:compress` (Zstd/Snappy), and `clarity:data` (CBOR/BLAKE3) with zero external dependencies.",
        instructions: "Complete `roundTripZstd`, `roundTripCbor`, and `querySampleUsers` using `clarity:compress`, `clarity:data`, and `clarity:sql`.",
        hint: "Use `zstdText`/`unzstdText` in `roundTripZstd`, `cborEncode`/`cborDecode` in `roundTripCbor`, and insert `(2, 'Grace')` into `users` in `querySampleUsers`.",
        starter: r#"from "clarity:sql" use { openMemory, exec, queryJson, close }
from "clarity:compress" use { zstdText, unzstdText }
from "clarity:data" use { cborEncode, cborDecode, blake3 }
from "clarity:test" use { assertEqual, assertOk, assertContains }

function roundTripZstd(input: Text) returns Text or error Text {
    // TODO: Compress with zstdText and decompress with unzstdText.
    return ""
}

function roundTripCbor(jsonText: Text) returns Text or error Text {
    // TODO: Encode with cborEncode and decode with cborDecode.
    return ""
}

function querySampleUsers() returns Text or error Text {
    let db = openMemory()
    let _ = exec(db, "CREATE TABLE users (id INTEGER, name TEXT)") or fail
    let _ = exec(db, "INSERT INTO users (id, name) VALUES (1, 'Ada')") or fail
    // TODO: Insert user (2, 'Grace') as well.
    let rows = queryJson(db, "SELECT name FROM users ORDER BY id") or fail
    let _ = close(db)
    return rows
}

test "zero-dep stdlib engines roundtrip Zstd, CBOR, SQL, and BLAKE3" {
    let text = "clarity-zero-dep-batteries-clarity-zero-dep-batteries"
    assertEqual(assertOk(roundTripZstd(text)), text)
    let cborOut = assertOk(roundTripCbor("{{\"ok\":true,\"n\":42}}"))
    assertContains(cborOut, "\"ok\":true")
    let rows = assertOk(querySampleUsers())
    assertContains(rows, "Ada")
    assertContains(rows, "Grace")
    assertEqual(blake3(""), "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262")
}
"#,
        solution: r#"from "clarity:sql" use { openMemory, exec, queryJson, close }
from "clarity:compress" use { zstdText, unzstdText }
from "clarity:data" use { cborEncode, cborDecode, blake3 }
from "clarity:test" use { assertEqual, assertOk, assertContains }

function roundTripZstd(input: Text) returns Text or error Text {
    let packed = zstdText(input)
    return unzstdText(packed)
}

function roundTripCbor(jsonText: Text) returns Text or error Text {
    let encoded = cborEncode(jsonText) or fail
    return cborDecode(encoded)
}

function querySampleUsers() returns Text or error Text {
    let db = openMemory()
    let _ = exec(db, "CREATE TABLE users (id INTEGER, name TEXT)") or fail
    let _ = exec(db, "INSERT INTO users (id, name) VALUES (1, 'Ada')") or fail
    let _ = exec(db, "INSERT INTO users (id, name) VALUES (2, 'Grace')") or fail
    let rows = queryJson(db, "SELECT name FROM users ORDER BY id") or fail
    let _ = close(db)
    return rows
}

test "zero-dep stdlib engines roundtrip Zstd, CBOR, SQL, and BLAKE3" {
    let text = "clarity-zero-dep-batteries-clarity-zero-dep-batteries"
    assertEqual(assertOk(roundTripZstd(text)), text)
    let cborOut = assertOk(roundTripCbor("{{\"ok\":true,\"n\":42}}"))
    assertContains(cborOut, "\"ok\":true")
    let rows = assertOk(querySampleUsers())
    assertContains(rows, "Ada")
    assertContains(rows, "Grace")
    assertEqual(blake3(""), "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262")
}
"#,
        verify_formal: false,
    },
];

pub fn all_lessons() -> &'static [Lesson] {
    LESSONS
}

pub fn find_lesson(query: &str) -> Option<&'static Lesson> {
    let q = query.trim().to_ascii_lowercase();
    if q.is_empty() {
        return None;
    }
    if let Ok(num) = q.parse::<usize>() {
        return LESSONS.iter().find(|l| l.number == num);
    }
    if let Some(l) = LESSONS.iter().find(|l| l.id == q) {
        return Some(l);
    }
    LESSONS
        .iter()
        .find(|l| l.id.contains(&q) || l.title.to_ascii_lowercase().contains(&q))
}

pub fn lesson_file_path(dir: &Path, lesson: &Lesson) -> PathBuf {
    dir.join(format!("{}.clarity", lesson.id))
}

pub fn load_progress(dir: &Path) -> BTreeSet<String> {
    let path = dir.join(PROGRESS_FILE);
    let Ok(raw) = fs::read_to_string(&path) else {
        return BTreeSet::new();
    };
    let mut done = BTreeSet::new();
    if let Ok(JsonValue::Object(entries)) = parse_json(&raw) {
        for (k, v) in entries {
            if k == "completed"
                && let JsonValue::Array(items) = v
            {
                for it in items {
                    if let JsonValue::String(s) = it {
                        done.insert(s);
                    }
                }
            }
        }
    }
    done
}

pub fn save_progress(dir: &Path, completed: &BTreeSet<String>) -> Result<(), String> {
    fs::create_dir_all(dir)
        .map_err(|e| format!("Failed to create learn workspace '{}': {e}", dir.display()))?;
    let items: Vec<JsonValue> = completed.iter().map(|s| JsonValue::str(s)).collect();
    let json = JsonValue::obj(vec![
        ("version", JsonValue::Int(1)),
        ("completed", JsonValue::Array(items)),
    ])
    .to_json_string();
    fs::write(dir.join(PROGRESS_FILE), format!("{json}\n"))
        .map_err(|e| format!("Failed to save learn progress: {e}"))
}

pub fn verify_lesson_file(lesson: &Lesson, file_path: &Path) -> LessonCheckResult {
    let (sources, program) = match crate::compile_path(file_path, &[Target::Rust]) {
        Ok(res) => res,
        Err((sources, diags)) => {
            return LessonCheckResult {
                lesson_id: lesson.id.to_string(),
                passed: false,
                tests_passed: 0,
                tests_failed: 0,
                contracts_proved: 0,
                models_proved: 0,
                properties_passed: 0,
                message: format!(
                    "Compile check failed:\n{}",
                    render_diagnostics(&diags, &sources)
                ),
            };
        }
    };

    let unit_outcomes = run_program_unit_tests(&program);
    let mut tests_passed = 0usize;
    let mut tests_failed = 0usize;
    let mut fail_msgs = Vec::new();
    for o in &unit_outcomes {
        match &o.verdict {
            UnitTestVerdict::Passed { .. } => tests_passed += 1,
            UnitTestVerdict::Skipped => {}
            UnitTestVerdict::Failed { detail, .. } => {
                tests_failed += 1;
                fail_msgs.push(format!("test '{}': {}", o.test_name, detail));
            }
        }
    }

    let mut contracts_proved = 0usize;
    let mut models_proved = 0usize;
    let mut properties_passed = 0usize;
    let has_formal_items = lesson.verify_formal
        || program.modules.iter().any(|m| {
            !m.models.is_empty()
                || !m.properties.is_empty()
                || m.functions
                    .iter()
                    .any(|f| !f.requires.is_empty() || !f.ensures.is_empty())
        });

    if has_formal_items {
        let opts = FormalVerifyOptions {
            solver: SolverMode::Builtin,
            ..FormalVerifyOptions::default()
        };
        let report = verify_program(&program, &opts);
        contracts_proved = report.contracts.proved_count();
        models_proved = report
            .models
            .iter()
            .filter(|m| {
                matches!(
                    m.report.verdict,
                    crate::formal::model_engine::ModelVerdict::Proved { .. }
                )
            })
            .count();
        properties_passed = report
            .properties
            .iter()
            .filter(|p| {
                matches!(
                    p.verdict,
                    crate::formal::property::PropertyVerdict::Passed { .. }
                )
            })
            .count();
        if report.has_failures() {
            let diags = report.to_diagnostics();
            fail_msgs.push(render_diagnostics(&diags, &sources));
        }
    }

    let passed = tests_failed == 0 && fail_msgs.is_empty();
    let message = if passed {
        format!(
            "PASS: {} ({} test(s), {} contract(s), {} model(s), {} property(ies))",
            lesson.id, tests_passed, contracts_proved, models_proved, properties_passed
        )
    } else {
        format!("FAIL: {}\n{}", lesson.id, fail_msgs.join("\n"))
    };

    LessonCheckResult {
        lesson_id: lesson.id.to_string(),
        passed,
        tests_passed,
        tests_failed,
        contracts_proved,
        models_proved,
        properties_passed,
        message,
    }
}

pub fn verify_lesson_source(lesson: &Lesson, source: &str) -> LessonCheckResult {
    let dir = std::env::temp_dir().join(format!(
        "clarity-learn-verify-{}-{}",
        std::process::id(),
        lesson.id
    ));
    let _ = fs::create_dir_all(&dir);
    let path = dir.join(format!("{}.clarity", lesson.id));
    if let Err(e) = fs::write(&path, source) {
        return LessonCheckResult {
            lesson_id: lesson.id.to_string(),
            passed: false,
            tests_passed: 0,
            tests_failed: 0,
            contracts_proved: 0,
            models_proved: 0,
            properties_passed: 0,
            message: format!("Failed to write temporary lesson file: {e}"),
        };
    }
    let res = verify_lesson_file(lesson, &path);
    let _ = fs::remove_dir_all(&dir);
    res
}

fn ensure_starter_written(dir: &Path, lesson: &Lesson, overwrite: bool) -> Result<PathBuf, String> {
    fs::create_dir_all(dir)
        .map_err(|e| format!("Failed to create directory '{}': {e}", dir.display()))?;
    let path = lesson_file_path(dir, lesson);
    if overwrite || !path.exists() {
        fs::write(&path, lesson.starter)
            .map_err(|e| format!("Failed to write starter '{}': {e}", path.display()))?;
    }
    Ok(path)
}

fn render_lesson_list(dir: &Path, completed: &BTreeSet<String>) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "Clarity Interactive Learn Curriculum ({}/{} completed | workspace: {})\n",
        completed.len(),
        LESSONS.len(),
        dir.display()
    );
    for l in LESSONS {
        let mark = if completed.contains(l.id) {
            "[x]"
        } else if lesson_file_path(dir, l).exists() {
            "[~]"
        } else {
            "[ ]"
        };
        let _ = writeln!(
            out,
            "  {} {:02}  {:<24} [{}] {}",
            mark, l.number, l.id, l.category, l.title
        );
    }
    out.push_str("\nCommands:\n");
    out.push_str("  clarity learn start <lesson>      Write starter exercise and show instructions\n");
    out.push_str("  clarity learn check <lesson>      Verify your solution with compiler, tests, and dvc4\n");
    out.push_str("  clarity learn hint <lesson>       Show a focused hint\n");
    out.push_str("  clarity learn solution <lesson>   View (or --apply) the verified reference solution\n");
    out.push_str("  clarity learn reset <lesson|--all> Reset starter file or progress\n");
    out
}

#[derive(Clone)]
struct LearnTuiState {
    selected: usize,
    completed: BTreeSet<String>,
    show_hint: bool,
    show_solution: bool,
    status_msg: String,
    workspace: PathBuf,
}

fn run_interactive_tui(dir: PathBuf) -> Result<(), String> {
    let completed = load_progress(&dir);
    let initial = LearnTuiState {
        selected: LESSONS
            .iter()
            .position(|l| !completed.contains(l.id))
            .unwrap_or(0),
        completed,
        show_hint: false,
        show_solution: false,
        status_msg: "Select a lesson and press Enter to scaffold, or 'c' to check.".to_string(),
        workspace: dir,
    };

    tui_host::run_app(
        initial,
        |s| {
            let lesson = &LESSONS[s.selected];
            let items: Vec<String> = LESSONS
                .iter()
                .map(|l| {
                    let badge = if s.completed.contains(l.id) {
                        "[x]"
                    } else if lesson_file_path(&s.workspace, l).exists() {
                        "[~]"
                    } else {
                        "[ ]"
                    };
                    format!("{badge} {:02}. {}", l.number, l.title)
                })
                .collect();

            let mut detail_children = vec![
                TuiNode::heading(format!("{:02}. {}", lesson.number, lesson.title)),
                TuiNode::badge(lesson.category, "info"),
                TuiNode::text(lesson.summary),
                TuiNode::divider(),
                TuiNode::text(format!("Goal: {}", lesson.instructions)),
                TuiNode::text(format!(
                    "File: {}",
                    lesson_file_path(&s.workspace, lesson).display()
                )),
            ];
            if s.show_hint {
                detail_children.push(TuiNode::divider());
                detail_children.push(TuiNode::styled_text(
                    format!("Hint: {}", lesson.hint),
                    "yellow",
                    false,
                ));
            }
            if s.show_solution {
                detail_children.push(TuiNode::divider());
                detail_children.push(TuiNode::styled_text("Reference Solution:", "green", true));
                detail_children.push(TuiNode::text(lesson.solution));
            }

            Ok(TuiNode::panel(
                "Clarity Learn Studio",
                TuiNode::column(vec![
                    TuiNode::progress(
                        "Progress",
                        s.completed.len() as i64,
                        LESSONS.len() as i64,
                    ),
                    TuiNode::divider(),
                    TuiNode::row(vec![
                        TuiNode::panel("Lessons", TuiNode::list(items, s.selected as i64)),
                        TuiNode::panel("Details", TuiNode::column(detail_children)),
                    ]),
                    TuiNode::divider(),
                    TuiNode::styled_text(&s.status_msg, "cyan", false),
                    TuiNode::key_hints(vec![
                        "j/k navigate".into(),
                        "Enter scaffold".into(),
                        "c check".into(),
                        "h hint".into(),
                        "s solution".into(),
                        "q quit".into(),
                    ]),
                ]),
            ))
        },
        |mut s, ev: TuiKeyEvent| {
            match ev.key.as_str() {
                "q" | "Esc" => return Ok(None),
                "Down" | "j" => {
                    s.selected = (s.selected + 1) % LESSONS.len();
                    s.show_hint = false;
                    s.show_solution = false;
                }
                "Up" | "k" => {
                    s.selected = if s.selected == 0 {
                        LESSONS.len() - 1
                    } else {
                        s.selected - 1
                    };
                    s.show_hint = false;
                    s.show_solution = false;
                }
                "h" => s.show_hint = !s.show_hint,
                "s" => s.show_solution = !s.show_solution,
                "Enter" => {
                    let lesson = &LESSONS[s.selected];
                    match ensure_starter_written(&s.workspace, lesson, false) {
                        Ok(p) => {
                            s.status_msg = format!(
                                "Ready: edit {} then press 'c' (or run `clarity learn check {}`).",
                                p.display(),
                                lesson.id
                            );
                        }
                        Err(e) => s.status_msg = e,
                    }
                }
                "c" => {
                    let lesson = &LESSONS[s.selected];
                    let path = match ensure_starter_written(&s.workspace, lesson, false) {
                        Ok(p) => p,
                        Err(e) => {
                            s.status_msg = e;
                            return Ok(Some(s));
                        }
                    };
                    let res = verify_lesson_file(lesson, &path);
                    if res.passed {
                        s.completed.insert(lesson.id.to_string());
                        let _ = save_progress(&s.workspace, &s.completed);
                    }
                    s.status_msg = res.message.lines().next().unwrap_or("").to_string();
                }
                _ => {}
            }
            Ok(Some(s))
        },
    )
}

pub fn cmd_learn(args: &[String]) -> Result<(), String> {
    let mut dir = PathBuf::from("clarity-learn");
    let mut subcmd: Option<String> = None;
    let mut target: Option<String> = None;
    let mut all_flag = false;
    let mut apply_flag = false;
    let mut force_flag = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--dir" | "-d" => {
                i += 1;
                dir = PathBuf::from(
                    args.get(i)
                        .ok_or_else(|| "Missing path for --dir".to_string())?,
                );
            }
            "--all" => all_flag = true,
            "--apply" => apply_flag = true,
            "--force" => force_flag = true,
            "-h" | "--help" => {
                println!(
                    "Usage: clarity learn [list|start|check|hint|solution|reset] [lesson|--all] [--apply] [--force] [--dir <path>]"
                );
                return Ok(());
            }
            arg if arg.starts_with('-') => {
                return Err(format!("Unknown option '{arg}' for 'clarity learn'."));
            }
            arg => {
                if subcmd.is_none() {
                    subcmd = Some(arg.to_string());
                } else if target.is_none() {
                    target = Some(arg.to_string());
                } else {
                    return Err(format!("Unexpected argument '{arg}' for 'clarity learn'."));
                }
            }
        }
        i += 1;
    }

    let Some(cmd) = subcmd else {
        if tui_host::is_interactive() {
            return run_interactive_tui(dir);
        }
        let completed = load_progress(&dir);
        print!("{}", render_lesson_list(&dir, &completed));
        return Ok(());
    };

    match cmd.as_str() {
        "list" | "ls" | "status" => {
            let completed = load_progress(&dir);
            print!("{}", render_lesson_list(&dir, &completed));
            Ok(())
        }
        "start" | "open" => {
            let completed = load_progress(&dir);
            let lesson = if let Some(ref q) = target {
                find_lesson(q).ok_or_else(|| {
                    format!("Unknown lesson '{q}'. Run 'clarity learn list' to see all 15 lessons.")
                })?
            } else {
                LESSONS
                    .iter()
                    .find(|l| !completed.contains(l.id))
                    .unwrap_or(&LESSONS[0])
            };
            let path = ensure_starter_written(&dir, lesson, force_flag)?;
            println!(
                "Lesson {:02}: {} [{}]",
                lesson.number, lesson.title, lesson.category
            );
            println!("  Summary:      {}", lesson.summary);
            println!("  Instructions: {}", lesson.instructions);
            println!("  Exercise:     {}", path.display());
            println!(
                "  Next step:    edit {} then run `clarity learn check {} --dir {}`",
                path.display(),
                lesson.id,
                dir.display()
            );
            Ok(())
        }
        "check" | "verify" => {
            let mut completed = load_progress(&dir);
            if all_flag {
                let mut passed_count = 0usize;
                let mut failed_count = 0usize;
                for lesson in LESSONS {
                    let path = lesson_file_path(&dir, lesson);
                    if !path.exists() {
                        println!("  [SKIP] {} (not started)", lesson.id);
                        continue;
                    }
                    let res = verify_lesson_file(lesson, &path);
                    if res.passed {
                        passed_count += 1;
                        completed.insert(lesson.id.to_string());
                        println!("  [PASS] {}", res.message);
                    } else {
                        failed_count += 1;
                        println!("  [FAIL] {}", res.message);
                    }
                }
                save_progress(&dir, &completed)?;
                println!(
                    "Checked started lessons: {} passed, {} failed ({}/{} total completed).",
                    passed_count,
                    failed_count,
                    completed.len(),
                    LESSONS.len()
                );
                if failed_count > 0 {
                    return Err(format!("{failed_count} lesson(s) failed verification."));
                }
                return Ok(());
            }
            let q = target.ok_or_else(|| {
                "Specify a lesson ID/number or pass --all (example: `clarity learn check 01-hello-functions`)."
                    .to_string()
            })?;
            let lesson = find_lesson(&q).ok_or_else(|| {
                format!("Unknown lesson '{q}'. Run 'clarity learn list' to see all 12 lessons.")
            })?;
            let path = lesson_file_path(&dir, lesson);
            if !path.exists() {
                return Err(format!(
                    "Exercise file '{}' does not exist yet. Run `clarity learn start {} --dir {}` first.",
                    path.display(),
                    lesson.id,
                    dir.display()
                ));
            }
            let res = verify_lesson_file(lesson, &path);
            println!("{}", res.message);
            if res.passed {
                completed.insert(lesson.id.to_string());
                save_progress(&dir, &completed)?;
                if let Some(next) = LESSONS.iter().find(|l| l.number == lesson.number + 1) {
                    println!(
                        "Completed ({}/{}). Next lesson: `clarity learn start {} --dir {}`",
                        completed.len(),
                        LESSONS.len(),
                        next.id,
                        dir.display()
                    );
                } else {
                    println!(
                        "All {}/{} Clarity lessons completed.",
                        completed.len(),
                        LESSONS.len()
                    );
                }
                Ok(())
            } else {
                Err(format!(
                    "Lesson '{}' did not pass yet. Run `clarity learn hint {}` for a hint.",
                    lesson.id, lesson.id
                ))
            }
        }
        "hint" => {
            let q = target.ok_or_else(|| "Specify a lesson ID or number for 'hint'.".to_string())?;
            let lesson = find_lesson(&q).ok_or_else(|| format!("Unknown lesson '{q}'."))?;
            println!("Hint for {} ({}):", lesson.id, lesson.title);
            println!("  {}", lesson.hint);
            Ok(())
        }
        "solution" => {
            let q =
                target.ok_or_else(|| "Specify a lesson ID or number for 'solution'.".to_string())?;
            let lesson = find_lesson(&q).ok_or_else(|| format!("Unknown lesson '{q}'."))?;
            if apply_flag {
                fs::create_dir_all(&dir)
                    .map_err(|e| format!("Failed to create directory '{}': {e}", dir.display()))?;
                let path = lesson_file_path(&dir, lesson);
                fs::write(&path, lesson.solution)
                    .map_err(|e| format!("Failed to write solution '{}': {e}", path.display()))?;
                println!("Applied reference solution to {}", path.display());
            } else {
                println!("// Reference solution for {} ({})\n{}", lesson.id, lesson.title, lesson.solution);
            }
            Ok(())
        }
        "reset" => {
            let mut completed = load_progress(&dir);
            if all_flag {
                completed.clear();
                for lesson in LESSONS {
                    let path = lesson_file_path(&dir, lesson);
                    if path.exists() {
                        let _ = fs::remove_file(&path);
                    }
                }
                let _ = save_progress(&dir, &completed);
                println!("Reset all Clarity Learn progress in {}", dir.display());
                return Ok(());
            }
            let q = target.ok_or_else(|| {
                "Specify a lesson ID/number or pass --all to 'clarity learn reset'.".to_string()
            })?;
            let lesson = find_lesson(&q).ok_or_else(|| format!("Unknown lesson '{q}'."))?;
            completed.remove(lesson.id);
            save_progress(&dir, &completed)?;
            let path = ensure_starter_written(&dir, lesson, true)?;
            println!("Reset lesson '{}' to starter at {}", lesson.id, path.display());
            Ok(())
        }
        other => {
            // Allow shorthand `clarity learn 01` or `clarity learn 01-hello-functions` -> start
            if let Some(lesson) = find_lesson(other) {
                let path = ensure_starter_written(&dir, lesson, force_flag)?;
                println!(
                    "Lesson {:02}: {} [{}]",
                    lesson.number, lesson.title, lesson.category
                );
                println!("  Instructions: {}", lesson.instructions);
                println!("  Exercise:     {}", path.display());
                return Ok(());
            }
            Err(format!(
                "Unknown 'clarity learn' subcommand '{other}'. Expected list, start, check, hint, solution, or reset."
            ))
        }
    }
}
