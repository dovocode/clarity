use std::io::{BufReader, Cursor, Write};
use std::path::PathBuf;
use std::process::{Command, Stdio};

use clarity::ast::Target;
use clarity::dvc4::run_smtlib2;
use clarity::formal::FormalVerifyOptions;
use clarity::formal::diff::{SemanticDiffVerdict, prove_clarity_source_diff};
use clarity::formal::model_engine::{CounterexampleTrace, ModelVerdict};
use clarity::formal::property::PropertyVerdict;
use clarity::formal::smt::SolverMode;
use clarity::{compile_source, verify_source};

fn verify_opts() -> FormalVerifyOptions {
    FormalVerifyOptions {
        solver: SolverMode::Builtin,
        emit_smtlib: false,
        check_js_safe_int: false,
        seed: 42,
        trials: 100,
        replay: None,
    }
}

#[test]
fn dvc4_smtlib2_handles_push_pop_lia_euclidean_div_mod_and_get_value() {
    // Regression for SMT-LIB2 Euclidean div/mod on negative dividends.
    let div_out = run_smtlib2(
        "(set-logic ALL)\n(assert (= (div (- 7) 2) (- 4)))\n(check-sat)\n",
    )
    .expect("dvc4 div script should succeed");
    assert_eq!(div_out.trim(), "sat");

    let mod_out = run_smtlib2(
        "(set-logic ALL)\n(declare-const x Int)\n(assert (= x (- 7)))\n(assert (< (mod x 2) 0))\n(check-sat)\n",
    )
    .expect("dvc4 mod script should succeed");
    assert_eq!(mod_out.trim(), "unsat");

    // Push/pop, define-fun, branch-and-bound UNSAT (2*x = 1), unused Bool in get-value, compound get-value.
    let script = r#"
(set-logic QF_LIA)
(declare-const x Int)
(declare-const unused_flag Bool)
(define-fun twice ((n Int)) Int (* 2 n))
(push 1)
(assert (= (twice x) 1))
(check-sat)
(pop 1)
(assert (= x 5))
(check-sat)
(get-value (x unused_flag (+ x 1)))
"#;
    let out = run_smtlib2(script).expect("dvc4 session script should succeed");
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines[0], "unsat");
    assert_eq!(lines[1], "sat");
    assert_eq!(lines[2], "((x 5) (unused_flag false) ((+ x 1) 6))");

    // Verify standalone dvc4 CLI binary works via --in.
    let dvc4_bin = env!("CARGO_BIN_EXE_dvc4");
    let mut child = Command::new(dvc4_bin)
        .arg("--in")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn dvc4 binary");
    child
        .stdin
        .as_mut()
        .unwrap()
        .write_all(b"(declare-const a Int)\n(assert (> a 10))\n(check-sat)\n(get-model)\n")
        .unwrap();
    let output = child.wait_with_output().expect("wait dvc4 binary");
    assert!(
        output.status.success(),
        "dvc4 failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.starts_with("sat\n"), "unexpected stdout: {}", stdout);
    assert!(stdout.contains("(define-fun a () Int"), "missing model: {}", stdout);
}

#[test]
fn phase1_proves_refinements_contracts_invariants_and_catches_counterexamples() {
    let valid_src = r#"
type Percentage = Integer where value is between 0 and 100
type PositiveCents = Integer where value is positive
type Month = Integer where value is between 1 and 12

record Quote {
    subtotal: PositiveCents
    discount: Percentage
    total: Integer
    invariant total is at least 0
    invariant total is at most subtotal
}

pure function applyDiscount(cents: PositiveCents, discount: Percentage) returns Integer
    ensure result is at least 0
    ensure result is at most cents
{
    return cents minus discount percent rounded to nearest
}

pure function safeDivide(a: Integer, b: Integer) returns Integer
    require b != 0
{
    return a / b
}

pure function quarterOf(month: Month) returns Integer
    ensure result is between 1 and 4
{
    check month {
        when 1 | 2 | 3 => return 1
        when 4 | 5 | 6 => return 2
        when 7 | 8 | 9 => return 3
        when 10 | 11 | 12 => return 4
    }
}

pure function makeQuote(cents: PositiveCents, discount: Percentage) returns Quote {
    let finalCents = applyDiscount(cents, discount)
    prove finalCents is between 0 and cents
    return Quote { subtotal: cents, discount: discount, total: finalCents }
}
"#;
    let (_, _, report) = verify_source("valid.clarity", valid_src, &[Target::TypeScript], &verify_opts())
        .expect("valid formal program should compile");
    assert!(
        !report.has_failures(),
        "expected zero failures, got: {:?}",
        report.to_diagnostics()
    );
    assert!(
        report.contracts.proved_count() >= 10,
        "expected >= 10 proved obligations, got {}",
        report.contracts.proved_count()
    );

    // E601: disproved ensure postcondition with minimal counterexample.
    let bad_ensure = r#"
pure function buggyAbs(x: Integer) returns Integer
    ensure result is positive
{
    if x < 0 {
        return -x
    }
    return x
}
"#;
    let (_, _, rep) = verify_source("bad_ensure.clarity", bad_ensure, &[Target::TypeScript], &verify_opts())
        .expect("should type-check");
    assert_eq!(rep.contracts.disproved_count(), 1);
    let diags = rep.to_diagnostics();
    assert_eq!(diags[0].code, "E601");
    assert!(
        diags[0].message.contains("x = 0"),
        "expected minimal counterexample x = 0, got: {}",
        diags[0].message
    );

    // E602: disproved parameter refinement at call site.
    let bad_call = r#"
type Percentage = Integer where value is between 0 and 100
pure function usePct(p: Percentage) returns Integer { return p }
pure function caller(x: Integer) returns Integer { return usePct(x) }
"#;
    let (_, _, rep) = verify_source("bad_call.clarity", bad_call, &[Target::TypeScript], &verify_opts())
        .expect("should type-check");
    assert_eq!(rep.to_diagnostics()[0].code, "E602");

    // E603: disproved record invariant.
    let bad_inv = r#"
record Range {
    lo: Integer
    hi: Integer
    invariant lo <= hi
}
pure function badRange(a: Integer, b: Integer) returns Range {
    return Range { lo: a, hi: b }
}
"#;
    let (_, _, rep) = verify_source("bad_inv.clarity", bad_inv, &[Target::TypeScript], &verify_opts())
        .expect("should type-check");
    assert_eq!(rep.to_diagnostics()[0].code, "E603");

    // E604: disproved inline prove statement.
    let bad_prove = r#"
pure function checkPositive(x: Integer) returns Integer {
    prove x >= 0
    return x
}
"#;
    let (_, _, rep) = verify_source("bad_prove.clarity", bad_prove, &[Target::TypeScript], &verify_opts())
        .expect("should type-check");
    assert_eq!(rep.to_diagnostics()[0].code, "E604");

    // E605: division by zero caught statically.
    let bad_div = r#"
pure function rawDiv(a: Integer, b: Integer) returns Integer {
    return a / b
}
"#;
    let (_, _, rep) = verify_source("bad_div.clarity", bad_div, &[Target::TypeScript], &verify_opts())
        .expect("should type-check");
    assert_eq!(rep.to_diagnostics()[0].code, "E605");

    // E606: JS safe integer overflow caught when check_js_safe_int = true.
    let big_int = r#"
pure function addTwo(a: Integer, b: Integer) returns Integer {
    return a + b
}
"#;
    let mut js_opts = verify_opts();
    js_opts.check_js_safe_int = true;
    let (_, _, rep) = verify_source("big_int.clarity", big_int, &[Target::TypeScript], &js_opts)
        .expect("should type-check");
    assert!(
        rep.to_diagnostics().iter().any(|d| d.code == "E606"),
        "expected E606 safe integer diagnostic, got: {:?}",
        rep.to_diagnostics()
    );

    // E310: Maranget refinement exhaustiveness catches missing integer 12 in Month.
    let missing_month = r#"
type Month = Integer where value is between 1 and 12
pure function incompleteQuarter(month: Month) returns Integer {
    check month {
        when 1 | 2 | 3 => return 1
        when 4 | 5 | 6 => return 2
        when 7 | 8 | 9 => return 3
        when 10 | 11 => return 4
    }
}
"#;
    let err = compile_source("missing_month.clarity", missing_month, &[Target::TypeScript])
        .expect_err("missing month 12 must fail exhaustiveness");
    assert!(
        err.1.iter().any(|d| d.code == "E310" && d.message.contains("12")),
        "expected E310 naming missing 12, got: {:?}",
        err.1
    );
}

#[test]
fn phase2_model_checker_proves_safe_airlock_catches_bugs_and_emits_ts_go_rust() {
    let safe_airlock = r#"
public model Airlock {
    state {
        outerOpen: Boolean = false
        innerOpen: Boolean = false
        pressurized: Boolean = true
    }

    always "doors never both open": not (outerOpen and innerOpen)
    always "outer door requires vacuum": not (outerOpen and pressurized)
    always eventually "can return to pressurized": pressurized
    when outerOpen leads to not outerOpen
    no deadlock
    fairness strong

    transition openOuter when not innerOpen and not pressurized { set outerOpen to true }
    transition closeOuter when outerOpen { set outerOpen to false }
    transition openInner when not outerOpen and pressurized { set innerOpen to true }
    transition closeInner when innerOpen { set innerOpen to false }
    transition depressurize when not outerOpen and not innerOpen and pressurized { set pressurized to false }
    transition repressurize when not outerOpen and not innerOpen and not pressurized { set pressurized to true }
}
"#;
    let (_, prog, rep) = verify_source("airlock.clarity", safe_airlock, &Target::all(), &verify_opts())
        .expect("safe airlock should compile");
    assert_eq!(rep.models.len(), 1);
    assert!(
        matches!(rep.models[0].report.verdict, ModelVerdict::Proved { .. }),
        "expected Proved, got: {:?}",
        rep.models[0].report.verdict
    );
    assert!(rep.models[0].report.mermaid.contains("stateDiagram-v2"));

    // Verify 3-target state-machine codegen emits Airlock types & step functions for TS, Go, Rust.
    let built = clarity::build_targets(&prog, &Target::all());
    assert_eq!(built.len(), 3);
    let ts_all: String = built[0].files.iter().map(|f| f.content.as_str()).collect();
    let go_all: String = built[1].files.iter().map(|f| f.content.as_str()).collect();
    let rs_all: String = built[2].files.iter().map(|f| f.content.as_str()).collect();
    assert!(ts_all.contains("export interface AirlockState") && ts_all.contains("stepAirlock"));
    assert!(go_all.contains("type AirlockState struct") && go_all.contains("StepAirlock"));
    assert!(rs_all.contains("pub struct AirlockState") && rs_all.contains("pub fn step_airlock"));

    // Weak fairness catches the outerOpen <-> closeOuter cycle starving repressurize (lasso trace).
    let weak_airlock = safe_airlock.replace("fairness strong", "fairness weak");
    let (_, _, weak_rep) =
        verify_source("airlock_weak.clarity", &weak_airlock, &[Target::TypeScript], &verify_opts())
            .expect("weak airlock should compile");
    match &weak_rep.models[0].report.verdict {
        ModelVerdict::Violated { trace, .. } => {
            assert!(
                matches!(trace, CounterexampleTrace::Lasso { cycle, .. } if !cycle.is_empty()),
                "expected non-empty lasso counterexample, got: {:?}",
                trace
            );
        }
        other => panic!("expected weak-fairness liveness violation, got: {:?}", other),
    }

    // Buggy interlock allows depressurizing with inner door open, then opening outer door ->
    // shortest finite counterexample violating "doors never both open".
    let buggy_airlock = safe_airlock
        .replace(
            "transition openOuter when not innerOpen and not pressurized",
            "transition openOuter when not pressurized",
        )
        .replace(
            "transition depressurize when not outerOpen and not innerOpen and pressurized",
            "transition depressurize when not outerOpen and pressurized",
        );
    let (_, _, buggy_rep) =
        verify_source("airlock_buggy.clarity", &buggy_airlock, &[Target::TypeScript], &verify_opts())
            .expect("buggy airlock should compile");
    let buggy_diags = buggy_rep.to_diagnostics();
    assert_eq!(buggy_diags[0].code, "E607");
    assert!(buggy_diags[0].message.contains("doors never both open"));

    // Deadlocking model violates `no deadlock`.
    let deadlock_model = r#"
model OneShot {
    state { done: Boolean = false }
    no deadlock
    transition finish when not done { set done to true }
}
"#;
    let (_, _, dl_rep) =
        verify_source("deadlock.clarity", deadlock_model, &[Target::TypeScript], &verify_opts())
            .expect("deadlock model should compile");
    assert!(
        dl_rep
            .to_diagnostics()
            .iter()
            .any(|d| d.code == "E607" && d.message.contains("no deadlock")),
        "expected E607 no deadlock violation, got: {:?}",
        dl_rep.to_diagnostics()
    );
}

#[test]
fn phase3_formal_semantic_diff_proves_refactor_equivalence_and_catches_boundary_bugs() {
    let before = r#"
pure function maxOf(a: Integer, b: Integer) returns Integer {
    if a > b {
        return a
    }
    return b
}

pure function isBigOrder(cents: Integer) returns Boolean {
    return cents > 100
}
"#;
    let after = r#"
pure function maxOf(a: Integer, b: Integer) returns Integer {
    let diff = a - b
    if diff > 0 {
        return a
    }
    return b
}

pure function isBigOrder(cents: Integer) returns Boolean {
    return cents >= 100
}
"#;
    let proofs = prove_clarity_source_diff(before, after, SolverMode::Builtin);
    assert_eq!(proofs.len(), 2);

    let max_proof = proofs.iter().find(|p| p.function_name == "maxOf").unwrap();
    assert_eq!(max_proof.verdict, SemanticDiffVerdict::ProvedEquivalent);

    let order_proof = proofs.iter().find(|p| p.function_name == "isBigOrder").unwrap();
    match &order_proof.verdict {
        SemanticDiffVerdict::BehaviorChanged {
            inputs,
            before_output,
            after_output,
        } => {
            assert_eq!(inputs.format_inline(), "cents = 100");
            assert_eq!(before_output.as_deref(), Some("false"));
            assert_eq!(after_output.as_deref(), Some("true"));
        }
        other => panic!("expected BehaviorChanged at cents = 100, got: {:?}", other),
    }

    // End-to-end CLI `clarity diff <old.clarity> <new.clarity> --prove`.
    let tmp = std::env::temp_dir().join(format!("clarity_diff_prove_{}", std::process::id()));
    std::fs::create_dir_all(&tmp).unwrap();
    let old_path = tmp.join("old.clarity");
    let new_path = tmp.join("new.clarity");
    std::fs::write(&old_path, before).unwrap();
    std::fs::write(&new_path, after).unwrap();

    let clarity_bin = env!("CARGO_BIN_EXE_clarity");
    let out = Command::new(clarity_bin)
        .args([
            "diff",
            old_path.to_str().unwrap(),
            new_path.to_str().unwrap(),
            "--prove",
            "--solver",
            "dvc4",
            "--no-color",
        ])
        .output()
        .expect("run clarity diff --prove");
    let _ = std::fs::remove_dir_all(&tmp);
    assert!(
        out.status.success(),
        "clarity diff --prove failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("[PROVED EQUIVALENT] 'maxOf'"), "stdout:\n{}", stdout);
    assert!(
        stdout.contains("[BEHAVIOR CHANGED] 'isBigOrder': differs for cents = 100"),
        "stdout:\n{}",
        stdout
    );
}

#[test]
fn phase4_enforces_capabilities_and_shrinks_properties_with_replay_tokens() {
    // E326: pure function cannot call print.
    let bad_pure = r#"
pure function noisy(x: Integer) returns Integer {
    print("{x}")
    return x
}
"#;
    let err = compile_source("bad_pure.clarity", bad_pure, &[Target::TypeScript])
        .expect_err("print inside pure must fail");
    assert!(err.1.iter().any(|d| d.code == "E326"), "got: {:?}", err.1);

    // E325: calling uses { db } without declaring or providing it fails.
    let bad_cap = r#"
function queryDb(id: Integer) returns Integer uses { db } {
    return id
}
function caller(id: Integer) returns Integer {
    return queryDb(id)
}
"#;
    let err = compile_source("bad_cap.clarity", bad_cap, &[Target::TypeScript])
        .expect_err("missing capability must fail");
    assert!(err.1.iter().any(|d| d.code == "E325"), "got: {:?}", err.1);

    // Discharging via `provide { db } { ... }` compiles cleanly.
    let ok_cap = r#"
function queryDb(id: Integer) returns Integer uses { db } {
    return id
}
function caller(id: Integer) returns Integer {
    provide { db } {
        return queryDb(id)
    }
}
"#;
    compile_source("ok_cap.clarity", ok_cap, &[Target::TypeScript])
        .expect("provide discharges capability cleanly");

    // Shrinking property test + deterministic clr1 replay token.
    let failing_prop = r#"
property "always under fifty" trials 120 seed 19 for (x: Integer in 0..=1000) {
    prove x < 50
}
"#;
    let (_, _, rep) =
        verify_source("fail_prop.clarity", failing_prop, &[Target::TypeScript], &verify_opts())
            .expect("should compile");
    assert_eq!(rep.properties.len(), 1);
    let replay_token = match &rep.properties[0].verdict {
        PropertyVerdict::Failed {
            shrunk_inputs,
            replay_token,
            ..
        } => {
            assert_eq!(
                shrunk_inputs.get("x").map(ToString::to_string).as_deref(),
                Some("50"),
                "expected minimal shrunk counterexample x = 50, got: {:?}",
                shrunk_inputs
            );
            assert!(replay_token.starts_with("clr1_"));
            replay_token.clone()
        }
        other => panic!("expected property failure, got: {:?}", other),
    };
    assert_eq!(rep.to_diagnostics()[0].code, "E609");

    // Replaying with the exact clr1 token deterministically reproduces x = 50 in 1 trial.
    let mut replay_opts = verify_opts();
    replay_opts.replay = Some(replay_token);
    let (_, _, replay_rep) =
        verify_source("fail_prop.clarity", failing_prop, &[Target::TypeScript], &replay_opts)
            .expect("should compile");
    assert!(matches!(
        &replay_rep.properties[0].verdict,
        PropertyVerdict::Failed { shrunk_inputs, .. }
            if shrunk_inputs.get("x").map(ToString::to_string).as_deref() == Some("50")
    ));
}

#[test]
fn lsp_publishes_live_dvc4_diagnostics_and_hover_proof_badges() {
    fn frame(body: &str) -> Vec<u8> {
        format!("Content-Length: {}\r\n\r\n{}", body.len(), body).into_bytes()
    }

    let tmp = std::env::temp_dir().join(format!("clarity_lsp_formal_{}", std::process::id()));
    std::fs::create_dir_all(&tmp).unwrap();
    let file_path: PathBuf = tmp.join("proof_demo.clarity");
    let src = r#"pure function goodDouble(x: Integer) returns Integer
    require x >= 0
    ensure result >= 0
{
    return x + x
}

pure function brokenPositive(x: Integer) returns Integer
    ensure result > 0
{
    return x
}
"#;
    std::fs::write(&file_path, src).unwrap();
    let uri = format!("file://{}", file_path.display());
    let escaped_src = src.replace('\\', "\\\\").replace('"', "\\\"").replace('\n', "\\n");

    let mut input = Vec::new();
    input.extend(frame(
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}"#,
    ));
    input.extend(frame(&format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{}","languageId":"clarity","version":1,"text":"{}"}}}}}}"#,
        uri, escaped_src
    )));
    input.extend(frame(&format!(
        r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/hover","params":{{"textDocument":{{"uri":"{}"}},"position":{{"line":0,"character":16}}}}}}"#,
        uri
    )));
    input.extend(frame(r#"{"jsonrpc":"2.0","id":3,"method":"shutdown","params":null}"#));
    input.extend(frame(r#"{"jsonrpc":"2.0","method":"exit","params":null}"#));

    let mut reader = BufReader::new(Cursor::new(input));
    let mut output = Vec::new();
    let code = clarity::lsp::run_on_streams(&mut reader, &mut output).expect("run LSP");
    let _ = std::fs::remove_dir_all(&tmp);
    assert_eq!(code, 0);

    let wire = String::from_utf8_lossy(&output);
    assert!(
        wire.contains("\"code\":\"E601\""),
        "expected live E601 proof failure diagnostic in LSP output:\n{}",
        wire
    );
    assert!(
        wire.contains("Formal verification (dvc4):"),
        "expected hover proof badge for goodDouble in LSP output:\n{}",
        wire
    );
}

#[test]
fn runtime_capability_handlers_compile_and_execute_across_ts_go_rust() {
    // Missing method on runtime capability handler fails with E325.
    let missing_method = r#"
capability Audit {
    function tag(msg: Text) returns Text
}
function logMsg(m: Text) returns Text uses { Audit } {
    return Audit.tag(m)
}
function main() {
    provide { Audit } {
        print(logMsg("hi"))
    }
}
"#;
    let err = compile_source("missing_method.clarity", missing_method, &[Target::TypeScript])
        .expect_err("bare provide on methodful capability must fail");
    assert!(err.1.iter().any(|d| d.code == "E325"), "got: {:?}", err.1);

    // Calling capability method inside pure function fails with E326.
    let pure_cap_call = r#"
capability Audit {
    function tag(msg: Text) returns Text
}
pure function badPure(m: Text) returns Text {
    return Audit.tag(m)
}
"#;
    let err = compile_source("pure_cap.clarity", pure_cap_call, &[Target::TypeScript])
        .expect_err("capability call inside pure must fail");
    assert!(err.1.iter().any(|d| d.code == "E326"), "got: {:?}", err.1);

    // Real runnable program swapping two runtime capability handlers across TS, Go, and Rust!
    let cap_program = r#"
public capability Audit {
    function tag(msg: Text) returns Text
}

function decorate(msg: Text) returns Text uses { Audit } {
    return Audit.tag(msg)
}

function main() {
    let prefix = "PROD"
    provide {
        Audit: {
            function tag(msg: Text) returns Text {
                return "[{prefix}] {msg}"
            }
        }
    } {
        print(decorate("order-1"))
    }
    provide {
        Audit: {
            function tag(msg: Text) returns Text {
                return "[MOCK] {msg}"
            }
        }
    } {
        print(decorate("order-1"))
    }
}
"#;
    let tmp = std::env::temp_dir().join(format!("clarity_cap_e2e_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    let src_path = tmp.join("cap_demo.clarity");
    std::fs::write(&src_path, cap_program).unwrap();

    let clarity_bin = env!("CARGO_BIN_EXE_clarity");
    let mut outputs = Vec::new();
    for target in ["ts", "go", "rust"] {
        let out_dir = tmp.join(format!("out_{}", target));
        let out = Command::new(clarity_bin)
            .args([
                "run",
                src_path.to_str().unwrap(),
                "--target",
                target,
                "--out",
                out_dir.to_str().unwrap(),
            ])
            .output()
            .unwrap_or_else(|e| panic!("failed to run clarity --target {}: {}", target, e));
        assert!(
            out.status.success(),
            "clarity run --target {} failed:\nstdout:\n{}\nstderr:\n{}",
            target,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout = String::from_utf8_lossy(&out.stdout).trim().to_string();
        assert_eq!(
            stdout, "[PROD] order-1\n[MOCK] order-1",
            "target {} produced unexpected output",
            target
        );
        outputs.push(stdout);
    }
    assert_eq!(outputs[0], outputs[1]);
    assert_eq!(outputs[1], outputs[2]);
    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn loop_invariants_and_array_theory_prove_and_disprove_with_dvc4() {
    // 1. Standalone dvc4 SMT-LIB2 array + clarity_len queries.
    let arr_sat = run_smtlib2(
        r#"
(set-logic QF_ALIA)
(declare-const a (Array Int Int))
(declare-const i Int)
(declare-const j Int)
(push 1)
(assert (not (= (select (store a i 42) i) 42)))
(check-sat)
(pop 1)
(push 1)
(assert (not (= (clarity_len (store a i 42)) (clarity_len a))))
(check-sat)
(pop 1)
(assert (= (select (store a i 42) j) 99))
(check-sat)
(get-value ((select (store a i 42) j)))
"#,
    )
    .expect("dvc4 array script should succeed");
    let lines: Vec<&str> = arr_sat.lines().collect();
    assert_eq!(lines[0], "unsat");
    assert_eq!(lines[1], "unsat");
    assert_eq!(lines[2], "sat");
    assert!(lines[3].contains("99"), "unexpected get-value: {}", lines[3]);

    // 2. Proved while invariant, for-range invariant, append length, list query take, and itemAt.
    let valid_loops_and_lists = r#"
pure function countDown(n: Integer) returns Integer
    require n is at least 0
    ensure result == 0
{
    mutable i = n
    while i > 0 invariant i is at least 0 {
        set i to i - 1
    }
    return i
}

pure function countFor(n: Integer) returns Integer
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

pure function buildGrowing(n: Integer) returns List of Integer
    require n is at least 0
    ensure size of result == n
{
    mutable xs: List of Integer = []
    for each i from 0 to n invariant size of xs == i and i is at least 0 {
        append i to xs
    }
    return xs
}

pure function boundedTake(items: List of Integer) returns List of Integer
    ensure size of result is at most 5
    ensure size of result is at most size of items
{
    return from items take 5
}

pure function firstElement() returns Integer
    ensure result == 10
{
    let xs = [10, 20]
    return first of xs or default 0
}
"#;
    let (_, _, rep) = verify_source(
        "loops_lists.clarity",
        valid_loops_and_lists,
        &[Target::TypeScript],
        &verify_opts(),
    )
    .expect("loops and lists program should compile");
    assert!(
        !rep.has_failures(),
        "expected zero failures, got: {:?}",
        rep.to_diagnostics()
    );
    assert!(
        rep.contracts.proved_count() >= 12,
        "expected >= 12 proved obligations, got {}",
        rep.contracts.proved_count()
    );

    // 3. E610: broken base case (invariant fails on loop entry).
    let bad_entry = r#"
pure function badBase(n: Integer) returns Integer {
    mutable x = -1
    while x < n invariant x is at least 0 {
        set x to x + 1
    }
    return x
}
"#;
    let (_, _, rep) = verify_source("bad_base.clarity", bad_entry, &[Target::TypeScript], &verify_opts())
        .expect("should type-check");
    assert!(
        rep.to_diagnostics().iter().any(|d| d.code == "E610"),
        "expected E610 for failing base case, got: {:?}",
        rep.to_diagnostics()
    );

    // 4. E610: broken inductive step (invariant holds on entry, fails after iteration).
    let bad_step = r#"
pure function badStep(n: Integer) returns Integer
    require n is at least 0
{
    mutable x = 0
    while x < n invariant x is at most 5 {
        set x to x + 1
    }
    return x
}
"#;
    let (_, _, rep) = verify_source("bad_step.clarity", bad_step, &[Target::TypeScript], &verify_opts())
        .expect("should type-check");
    assert!(
        rep.to_diagnostics().iter().any(|d| d.code == "E610"),
        "expected E610 for failing inductive step, got: {:?}",
        rep.to_diagnostics()
    );
}

#[test]
fn model_conformance_suites_run_on_real_ts_go_and_rust_toolchains() {
    let tmp = std::env::temp_dir().join(format!("clarity_conformance_e2e_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    let build_dir = tmp.join("build");
    let conf_dir = tmp.join("conformance");
    std::fs::create_dir_all(&tmp).unwrap();

    let clarity_bin = env!("CARGO_BIN_EXE_clarity");
    let example_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("examples/formal-verification");

    // 1. Verify + generate TS, Go, and Rust conformance suites from the verified Airlock model.
    let verify_out = Command::new(clarity_bin)
        .args([
            "verify",
            example_dir.to_str().unwrap(),
            "--solver",
            "dvc4",
            "--conformance",
            conf_dir.to_str().unwrap(),
        ])
        .output()
        .expect("run clarity verify --conformance");
    assert!(
        verify_out.status.success(),
        "clarity verify --conformance failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&verify_out.stdout),
        String::from_utf8_lossy(&verify_out.stderr)
    );

    // 2. Build production TS, Go, and Rust targets for examples/formal-verification.
    let build_out = Command::new(clarity_bin)
        .args([
            "build",
            example_dir.to_str().unwrap(),
            "--target",
            "all",
            "--out",
            build_dir.to_str().unwrap(),
        ])
        .output()
        .expect("run clarity build --target all");
    assert!(
        build_out.status.success(),
        "clarity build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&build_out.stdout),
        String::from_utf8_lossy(&build_out.stderr)
    );

    // 3. Execute TypeScript conformance suite (pnpm exec tsc --strict + node).
    let ts_suite = conf_dir.join("ts/airlock_conformance.test.ts");
    let ts_dir = build_dir.join("typescript");
    let ts_src_dir = ts_dir.join("src");
    std::fs::copy(&ts_suite, ts_src_dir.join("airlock_conformance.test.ts")).unwrap();
    let pnpm_install = Command::new("pnpm")
        .args(["install", "--silent"])
        .current_dir(&ts_dir)
        .output()
        .expect("run pnpm install");
    assert!(
        pnpm_install.status.success(),
        "pnpm install failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&pnpm_install.stdout),
        String::from_utf8_lossy(&pnpm_install.stderr)
    );
    let tsc = Command::new("pnpm")
        .args(["exec", "tsc"])
        .current_dir(&ts_dir)
        .output()
        .expect("run tsc on TS conformance suite");
    assert!(
        tsc.status.success(),
        "TS conformance tsc failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&tsc.stdout),
        String::from_utf8_lossy(&tsc.stderr)
    );
    let ts_out_dir = ts_dir.join("dist");
    let node = Command::new("node")
        .arg(ts_out_dir.join("airlock_conformance.test.js"))
        .output()
        .expect("run node TS conformance");
    assert!(
        node.status.success(),
        "TS conformance execution failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&node.stdout),
        String::from_utf8_lossy(&node.stderr)
    );
    let node_stdout = String::from_utf8_lossy(&node.stdout);
    assert!(
        node_stdout.contains("OK: Airlock TS conformance"),
        "unexpected TS conformance stdout:\n{}",
        node_stdout
    );

    // 4. Execute Go conformance suite (go test).
    let go_suite = conf_dir.join("go/airlock_conformance_test.go");
    let go_dir = build_dir.join("go");
    std::fs::copy(&go_suite, go_dir.join("airlock_conformance_test.go")).unwrap();
    let go_test = Command::new("go")
        .args(["test", "-v", "./..."])
        .current_dir(&go_dir)
        .output()
        .expect("run go test conformance");
    assert!(
        go_test.status.success(),
        "Go conformance `go test` failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&go_test.stdout),
        String::from_utf8_lossy(&go_test.stderr)
    );
    assert!(
        String::from_utf8_lossy(&go_test.stdout).contains("PASS: TestAirlockConformance"),
        "Go conformance test did not run:\n{}",
        String::from_utf8_lossy(&go_test.stdout)
    );

    // 5. Execute Rust conformance suite (cargo test).
    let rs_suite_code = std::fs::read_to_string(conf_dir.join("rust/airlock_conformance_tests.rs")).unwrap();
    let rs_main_path = build_dir.join("rust/src/main.rs");
    let mut rs_main = std::fs::read_to_string(&rs_main_path).unwrap();
    rs_main.push('\n');
    rs_main.push_str(&rs_suite_code);
    std::fs::write(&rs_main_path, rs_main).unwrap();
    let cargo_test = Command::new("cargo")
        .args(["test", "--", "--nocapture"])
        .current_dir(build_dir.join("rust"))
        .output()
        .expect("run cargo test conformance");
    assert!(
        cargo_test.status.success(),
        "Rust conformance `cargo test` failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&cargo_test.stdout),
        String::from_utf8_lossy(&cargo_test.stderr)
    );
    assert!(
        String::from_utf8_lossy(&cargo_test.stdout).contains("airlock_conformance ... ok"),
        "Rust conformance test did not pass:\n{}",
        String::from_utf8_lossy(&cargo_test.stdout)
    );

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn rich_property_shrinking_and_clr1_replay_for_text_and_lists() {
    let failing_list_prop = r#"
property "lists never have 3 items" trials 120 seed 11 for (xs: List of Integer) {
    prove size of xs < 3
}
"#;
    let (_, _, rep) = verify_source(
        "list_prop.clarity",
        failing_list_prop,
        &[Target::TypeScript],
        &verify_opts(),
    )
    .expect("should compile");
    let list_token = match &rep.properties[0].verdict {
        PropertyVerdict::Failed {
            shrunk_inputs,
            replay_token,
            ..
        } => {
            assert_eq!(
                shrunk_inputs.get("xs").map(ToString::to_string).as_deref(),
                Some("[0, 0, 0]"),
                "expected minimal shrunk list [0, 0, 0], got: {:?}",
                shrunk_inputs
            );
            replay_token.clone()
        }
        other => panic!("expected list property failure, got: {:?}", other),
    };
    let mut replay_opts = verify_opts();
    replay_opts.replay = Some(list_token);
    let (_, _, replay_rep) = verify_source(
        "list_prop.clarity",
        failing_list_prop,
        &[Target::TypeScript],
        &replay_opts,
    )
    .expect("should compile");
    assert!(matches!(
        &replay_rep.properties[0].verdict,
        PropertyVerdict::Failed { shrunk_inputs, .. }
            if shrunk_inputs.get("xs").map(ToString::to_string).as_deref() == Some("[0, 0, 0]")
    ));

    let failing_text_prop = r#"
property "text never contains z" trials 200 seed 5 for (s: Text) {
    prove not (s contains "z")
}
"#;
    let (_, _, trep) = verify_source(
        "text_prop.clarity",
        failing_text_prop,
        &[Target::TypeScript],
        &verify_opts(),
    )
    .expect("should compile");
    let text_token = match &trep.properties[0].verdict {
        PropertyVerdict::Failed {
            shrunk_inputs,
            replay_token,
            ..
        } => {
            assert_eq!(
                shrunk_inputs.get("s").map(ToString::to_string).as_deref(),
                Some("\"z\""),
                "expected minimal shrunk text \"z\", got: {:?}",
                shrunk_inputs
            );
            replay_token.clone()
        }
        other => panic!("expected text property failure, got: {:?}", other),
    };
    let mut text_replay_opts = verify_opts();
    text_replay_opts.replay = Some(text_token);
    let (_, _, text_replay_rep) = verify_source(
        "text_prop.clarity",
        failing_text_prop,
        &[Target::TypeScript],
        &text_replay_opts,
    )
    .expect("should compile");
    assert!(matches!(
        &text_replay_rep.properties[0].verdict,
        PropertyVerdict::Failed { shrunk_inputs, .. }
            if shrunk_inputs.get("s").map(ToString::to_string).as_deref() == Some("\"z\"")
    ));
}

#[test]
fn native_x86_64_elf_and_wasm_compilers_embed_authentic_proof_certificates() {
    let tmp = std::env::temp_dir().join(format!("clarity_wave3_compile_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();

    let clarity_bin = env!("CARGO_BIN_EXE_clarity");
    let example_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("examples/formal-verification");
    let elf_bin = tmp.join("fv-native");
    let wasm_bin = tmp.join("fv.wasm");
    let cert_file = tmp.join("fv.cert");

    // 1. Compile examples/formal-verification to both native ELF64 and WebAssembly 1.0 with proof certificates.
    let compile_out = Command::new(clarity_bin)
        .args([
            "compile",
            example_dir.to_str().unwrap(),
            "-o",
            elf_bin.to_str().unwrap(),
            "--emit-wasm",
            wasm_bin.to_str().unwrap(),
            "--cert",
            cert_file.to_str().unwrap(),
            "--verify-opt",
        ])
        .output()
        .expect("run clarity compile");
    assert!(
        compile_out.status.success(),
        "clarity compile failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&compile_out.stdout),
        String::from_utf8_lossy(&compile_out.stderr)
    );
    let compile_stdout = String::from_utf8_lossy(&compile_out.stdout);
    assert!(compile_stdout.contains("x86_64 ELF64"));
    assert!(compile_stdout.contains("Proof Merkle Root:"));
    assert!(compile_stdout.contains("[PROVED]  pricing_proofs__applyDiscount"));

    // 2. Execute the native Linux x86_64 ELF64 binary directly!
    let expected =
        "pct=100 total=2000 quarter=Q4 steps=4 top=5 receipt=[AUDIT:quote] subtotal=2500 discount=20% total=2000\n";
    let native_out = Command::new(&elf_bin)
        .output()
        .expect("execute native ELF64 binary");
    assert!(
        native_out.status.success(),
        "native ELF64 execution failed: {:?}",
        native_out.status
    );
    assert_eq!(String::from_utf8_lossy(&native_out.stdout), expected);

    // 3. Execute via `clarity run --target wasm` and verify identical stdout.
    let wasm_run = Command::new(clarity_bin)
        .args([
            "run",
            example_dir.to_str().unwrap(),
            "--target",
            "wasm",
        ])
        .output()
        .expect("run clarity run --target wasm");
    assert!(
        wasm_run.status.success(),
        "clarity run --target wasm failed:\nstderr:\n{}",
        String::from_utf8_lossy(&wasm_run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&wasm_run.stdout), expected);

    // 4. Inspect ELF64, Wasm, and standalone cert with `clarity inspect`.
    for artifact in [&elf_bin, &wasm_bin, &cert_file] {
        let insp = Command::new(clarity_bin)
            .args(["inspect", artifact.to_str().unwrap()])
            .output()
            .expect("run clarity inspect");
        assert!(
            insp.status.success(),
            "clarity inspect failed for {}:\nstderr:\n{}",
            artifact.display(),
            String::from_utf8_lossy(&insp.stderr)
        );
        let txt = String::from_utf8_lossy(&insp.stdout);
        assert!(txt.contains("AUTHENTIC (BLAKE3 Merkle root verified)"));
        assert!(txt.contains("Contracts proved:       26"));
        assert!(txt.contains("Models proved:          1"));
    }

    // 5. Tamper with 1 byte inside the embedded ELF64 proof certificate and assert `clarity inspect` fails!
    let mut tampered = std::fs::read(&elf_bin).unwrap();
    let needle = b"formal-verification";
    let pos = tampered
        .windows(needle.len())
        .rposition(|w| w == needle)
        .expect("project name in embedded proof certificate");
    tampered[pos] ^= 0x01;
    let tampered_bin = tmp.join("fv-tampered");
    std::fs::write(&tampered_bin, &tampered).unwrap();
    let bad_insp = Command::new(clarity_bin)
        .args(["inspect", tampered_bin.to_str().unwrap()])
        .output()
        .expect("run clarity inspect on tampered binary");
    assert!(
        !bad_insp.status.success(),
        "clarity inspect MUST reject a tampered proof certificate"
    );
    assert!(
        String::from_utf8_lossy(&bad_insp.stdout).contains("TAMPERED")
            || String::from_utf8_lossy(&bad_insp.stderr).contains("FAILED")
    );

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn proof_carrying_optimizer_eliminates_proved_div_check_and_traps_unproved() {
    let tmp = std::env::temp_dir().join(format!("clarity_wave3_pco_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();

    let src_path = tmp.join("pco.clarity");
    let src = r#"
pure function safeDiv(a: Integer, b: Integer) returns Integer
    require b != 0
{
    return a / b
}

function rawDiv(a: Integer, b: Integer) returns Integer {
    return a / b
}

function main() {
    let q = safeDiv(42, 6)
    print("q={q}")
    let z = rawDiv(10, 0)
    print("unreachable={z}")
}
"#;
    std::fs::write(&src_path, src).unwrap();

    let clarity_bin = env!("CARGO_BIN_EXE_clarity");
    let out_bin = tmp.join("pco-bin");
    let compile_out = Command::new(clarity_bin)
        .args([
            "compile",
            src_path.to_str().unwrap(),
            "-o",
            out_bin.to_str().unwrap(),
            "--skip-verify",
            "--verify-opt",
            "--emit-ir",
        ])
        .output()
        .expect("compile pco program");
    assert!(
        compile_out.status.success(),
        "compile failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&compile_out.stdout),
        String::from_utf8_lossy(&compile_out.stderr)
    );
    let stdout = String::from_utf8_lossy(&compile_out.stdout);
    assert!(
        stdout.contains("1 check(s) eliminated"),
        "expected safeDiv divisor check eliminated, got:\n{}",
        stdout
    );
    assert!(
        stdout.contains("[PROVED]  safeDiv"),
        "expected Alive2 translation validation proof on safeDiv, got:\n{}",
        stdout
    );

    // Running the compiled binary prints q=7 and then traps with non-zero exit on rawDiv(10, 0).
    let run_out = Command::new(&out_bin).output().expect("execute pco-bin");
    assert_eq!(String::from_utf8_lossy(&run_out.stdout), "q=7\n");
    assert!(
        !run_out.status.success(),
        "unproved rawDiv(10, 0) must still trap at runtime"
    );

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn resumable_algebraic_effects_run_across_ts_go_rust_native_and_wasm() {
    let tmp = std::env::temp_dir().join(format!("clarity_wave3_effects_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();

    let src_path = tmp.join("effects.clarity");
    let src = r#"
public capability Flip {
    function coin() returns Boolean
}

public capability Fail {
    function abort(code: Integer) returns Integer
}

public capability Ask {
    function read() returns Integer
}

function chooseSum() returns Integer uses Flip {
    let a = if Flip.coin() { 10 } else { 20 }
    let b = if Flip.coin() { 1 } else { 2 }
    return a + b
}

function doubleAsk() returns Integer uses Ask {
    let x = Ask.read()
    let y = Ask.read()
    return x + y + 5
}

function failFast() returns Integer uses Fail {
    let v = Fail.abort(404)
    return v + 1000
}

function main() {
    let aborted = handle {
        Fail: {
            function abort(code: Integer) returns Integer {
                return 0 - code
            }
        }
    } {
        return failFast()
    }

    let oneShot = handle {
        Ask: {
            function read() returns Integer {
                return resume(21)
            }
        }
    } {
        return doubleAsk()
    }

    let multiShot = handle {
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

    print("abort={aborted} oneshot={oneShot} multishot={multiShot}")
}
"#;
    std::fs::write(&src_path, src).unwrap();

    let clarity_bin = env!("CARGO_BIN_EXE_clarity");
    // Expected:
    // aborted   = -404 (zero-shot: never calls resume, skips +1000)
    // oneShot   = 21 + 21 + 5 = 47 (one-shot resume)
    // multiShot = (10+1) + (10+2) + (20+1) + (20+2) = 11 + 12 + 21 + 22 = 66 (multi-shot resume!)
    let expected = "abort=-404 oneshot=47 multishot=66\n";

    for target in ["native", "wasm", "ts", "go", "rust"] {
        let out_dir = tmp.join(format!("run-{}", target));
        let out = Command::new(clarity_bin)
            .args([
                "run",
                src_path.to_str().unwrap(),
                "--target",
                target,
                "--out",
                out_dir.to_str().unwrap(),
            ])
            .output()
            .unwrap_or_else(|e| panic!("failed to run target {}: {}", target, e));
        assert!(
            out.status.success(),
            "resumable effects failed on target '{}':\nstdout:\n{}\nstderr:\n{}",
            target,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            expected,
            "stdout mismatch on target '{}'",
            target
        );
    }

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn multi_target_native_compilation_and_universal_proof_inspection() {
    let tmp = std::env::temp_dir().join(format!("clarity_multi_target_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();

    let clarity_bin = env!("CARGO_BIN_EXE_clarity");
    let example_dir =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("examples/formal-verification");

    let x64_elf = tmp.join("app_linux_x86_64");
    let arm64_elf = tmp.join("app_linux_arm64");
    let macos_macho = tmp.join("app_macos_arm64");
    let win_exe = tmp.join("app_windows_x86_64.exe");
    let wasm_mod = tmp.join("app.wasm");

    let compile_out = Command::new(clarity_bin)
        .args([
            "compile",
            example_dir.to_str().unwrap(),
            "-o",
            x64_elf.to_str().unwrap(),
            "--emit-arm64-elf",
            arm64_elf.to_str().unwrap(),
            "--emit-macos-arm64",
            macos_macho.to_str().unwrap(),
            "--emit-windows-exe",
            win_exe.to_str().unwrap(),
            "--emit-wasm",
            wasm_mod.to_str().unwrap(),
        ])
        .output()
        .expect("run clarity compile across all 5 binary formats");
    assert!(
        compile_out.status.success(),
        "clarity compile failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&compile_out.stdout),
        String::from_utf8_lossy(&compile_out.stderr)
    );

    let targets = [
        (&x64_elf, "x86_64-linux-elf64"),
        (&arm64_elf, "aarch64-linux-elf64"),
        (&macos_macho, "arm64-macos-macho"),
        (&win_exe, "x86_64-windows-pe64"),
        (&wasm_mod, "wasm32"),
    ];
    for (bin_path, expected_target) in targets {
        let inspect = Command::new(clarity_bin)
            .args(["inspect", bin_path.to_str().unwrap()])
            .output()
            .unwrap_or_else(|e| panic!("inspect {} failed: {}", bin_path.display(), e));
        assert!(
            inspect.status.success(),
            "clarity inspect {} failed:\nstdout:\n{}\nstderr:\n{}",
            bin_path.display(),
            String::from_utf8_lossy(&inspect.stdout),
            String::from_utf8_lossy(&inspect.stderr)
        );
        let stdout = String::from_utf8_lossy(&inspect.stdout);
        assert!(
            stdout.contains(expected_target) && stdout.contains("AUTHENTIC"),
            "unexpected inspect output for {}:\n{}",
            bin_path.display(),
            stdout
        );
    }

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn linear_resource_types_enforce_exact_single_use_and_run_natively() {
    // 1. Valid linear record + linear choice: non-linear field borrow, move, consume, and match destructuring.
    let valid_src = r#"
linear record FileHandle {
    fd: Integer
    bytes: Integer
}

linear choice Lease {
    active(id: Integer)
    closed
}

pure function closeHandle(h: FileHandle) returns Integer {
    let fd = h.fd
    let n = h.bytes
    consume h
    return fd * 100 + n
}

pure function finishLease(lease: Lease) returns Integer {
    check lease {
        when active(id) => return id
        when closed => return -1
    }
}

function main() {
    let h = FileHandle { fd: 7, bytes: 42 }
    let a = closeHandle(h)
    let l1 = Lease.active(99)
    let b = finishLease(l1)
    let l2 = Lease.closed
    let c = finishLease(l2)
    print("a={a} b={b} c={c}")
}
"#;
    let tmp = std::env::temp_dir().join(format!("clarity_linear_e2e_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    let src_path = tmp.join("linear_demo.clarity");
    std::fs::write(&src_path, valid_src).unwrap();

    let clarity_bin = env!("CARGO_BIN_EXE_clarity");
    for target in ["native", "wasm"] {
        let out = Command::new(clarity_bin)
            .args(["run", src_path.to_str().unwrap(), "--target", target])
            .output()
            .unwrap_or_else(|e| panic!("linear run {} failed: {}", target, e));
        assert!(
            out.status.success(),
            "linear program failed on {}:\nstdout:\n{}\nstderr:\n{}",
            target,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&out.stdout), "a=742 b=99 c=-1\n");
    }
    let _ = std::fs::remove_dir_all(&tmp);

    // 2. E330: unconsumed linear handle leaked at end of function.
    let leak_src = r#"
linear record Handle { fd: Integer }
pure function leaky() returns Integer {
    let h = Handle { fd: 3 }
    return h.fd
}
"#;
    let err = compile_source("leak.clarity", leak_src, &[Target::Rust])
        .expect_err("leaked linear value must fail");
    assert!(
        err.1.iter().any(|d| d.code == "E330"),
        "expected E330 leak error, got: {:?}",
        err.1
    );

    // 3. E331: use-after-move of linear value.
    let uaf_src = r#"
linear record Handle { fd: Integer }
pure function closeIt(h: Handle) returns Integer {
    let x = h.fd
    consume h
    return x
}
pure function doubleUse() returns Integer {
    let h = Handle { fd: 5 }
    let a = closeIt(h)
    let b = closeIt(h)
    return a + b
}
"#;
    let err = compile_source("uaf.clarity", uaf_src, &[Target::Rust])
        .expect_err("use-after-move must fail");
    assert!(
        err.1.iter().any(|d| d.code == "E331"),
        "expected E331 use-after-move, got: {:?}",
        err.1
    );

    // 4. E332: asymmetric consumption across if/else branches.
    let asym_src = r#"
linear record Handle { fd: Integer }
pure function halfClose(flag: Boolean) returns Integer {
    let h = Handle { fd: 9 }
    if flag {
        consume h
    }
    return 1
}
"#;
    let err = compile_source("asym.clarity", asym_src, &[Target::Rust])
        .expect_err("asymmetric branch consumption must fail");
    assert!(
        err.1.iter().any(|d| d.code == "E332"),
        "expected E332 asymmetric branch error, got: {:?}",
        err.1
    );

    // 5. E333: outer linear variable consumed inside a loop.
    let loop_src = r#"
linear record Handle { fd: Integer }
pure function loopConsume(n: Integer) returns Integer {
    let h = Handle { fd: 1 }
    mutable i = 0
    while i < n {
        consume h
        set i to i + 1
    }
    return i
}
"#;
    let err = compile_source("loop_lin.clarity", loop_src, &[Target::Rust])
        .expect_err("consuming outer linear value inside loop must fail");
    assert!(
        err.1.iter().any(|d| d.code == "E333"),
        "expected E333 loop linear error, got: {:?}",
        err.1
    );

    // 6. E330: cannot silently discard nested linear field with `consume`.
    let nested_src = r#"
linear record Inner { id: Integer }
linear record Outer { inner: Inner }
pure function badNested() returns Integer {
    let o = Outer { inner: Inner { id: 1 } }
    consume o
    return 0
}
"#;
    let err = compile_source("nested_lin.clarity", nested_src, &[Target::Rust])
        .expect_err("consume on nested linear field must fail");
    assert!(
        err.1.iter().any(|d| d.code == "E330"),
        "expected E330 nested linear field error, got: {:?}",
        err.1
    );
}

#[test]
fn declarative_static_budgets_and_decreases_termination_prove_and_embed_in_cert() {
    let valid_src = r#"
record Pair {
    a: Integer
    b: Integer
}

pure function zeroAllocPair(x: Integer) returns Integer
    budget max allocs 0, max steps 100, max stack 1
{
    let p = Pair { a: x, b: x + 1 }
    return p.a + p.b
}

pure function tailSum(n: Integer, acc: Integer) returns Integer
    require n is at least 0
    decreases n
    budget { max_allocs: 0, max_stack: 1 }
{
    if n == 0 {
        return acc
    }
    return tailSum(n - 1, acc + n)
}

pure function loopDown(n: Integer) returns Integer
    require n is at least 0
    ensure result == 0
{
    mutable i = n
    while i > 0 invariant i is at least 0 decreases i {
        set i to i - 1
    }
    return i
}

function main() {
    let p = zeroAllocPair(20)
    let s = tailSum(10, 0)
    let z = loopDown(5)
    print("p={p} s={s} z={z}")
}
"#;
    let (_, _, rep) = verify_source("budget_term.clarity", valid_src, &[Target::Rust], &verify_opts())
        .expect("should type-check");
    assert!(
        !rep.has_failures(),
        "expected all budgets and termination proofs to succeed, got: {:?}",
        rep.to_diagnostics()
    );
    assert!(
        rep.budgets_proved_count() >= 5,
        "expected >= 5 static budget proofs, got {}",
        rep.budgets_proved_count()
    );
    assert!(
        rep.termination_proved_count() >= 2,
        "expected >= 2 termination proofs (recursive + while), got {}",
        rep.termination_proved_count()
    );

    // Compile to x86_64 ELF64, macOS ARM64 Mach-O, and Wasm 1.0 and verify embedded certificate counts!
    let tmp = std::env::temp_dir().join(format!("clarity_budget_cert_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    let src_path = tmp.join("budget_term.clarity");
    std::fs::write(&src_path, valid_src).unwrap();
    let elf_bin = tmp.join("bt-elf");
    let mac_bin = tmp.join("bt-mac");
    let wasm_bin = tmp.join("bt.wasm");

    let clarity_bin = env!("CARGO_BIN_EXE_clarity");
    let comp = Command::new(clarity_bin)
        .args([
            "compile",
            src_path.to_str().unwrap(),
            "-o",
            elf_bin.to_str().unwrap(),
            "--emit-macos-arm64",
            mac_bin.to_str().unwrap(),
            "--emit-wasm",
            wasm_bin.to_str().unwrap(),
        ])
        .output()
        .expect("compile budget+termination program");
    assert!(
        comp.status.success(),
        "compile failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&comp.stdout),
        String::from_utf8_lossy(&comp.stderr)
    );

    let run = Command::new(&elf_bin).output().expect("run native elf");
    assert!(run.status.success());
    assert_eq!(String::from_utf8_lossy(&run.stdout), "p=41 s=55 z=0\n");

    for artifact in [&elf_bin, &mac_bin, &wasm_bin] {
        let insp = Command::new(clarity_bin)
            .args(["inspect", artifact.to_str().unwrap()])
            .output()
            .expect("inspect artifact");
        assert!(insp.status.success());
        let txt = String::from_utf8_lossy(&insp.stdout);
        assert!(txt.contains("AUTHENTIC"), "not authentic:\n{}", txt);
        assert!(
            txt.contains("Static budgets proved:  5"),
            "missing static budgets count in {}:\n{}",
            artifact.display(),
            txt
        );
        assert!(
            txt.contains("Termination proved:     3"),
            "missing termination proof count in {}:\n{}",
            artifact.display(),
            txt
        );
    }
    let _ = std::fs::remove_dir_all(&tmp);

    // Negative E612: escaping heap allocation violates `budget max allocs 0`.
    let bad_budget = r#"
record Boxed { v: Integer }
pure function escapes(x: Integer) returns Boxed
    budget max allocs 0
{
    return Boxed { v: x }
}
"#;
    let (_, _, bad_rep) =
        verify_source("bad_budget.clarity", bad_budget, &[Target::Rust], &verify_opts())
            .expect("should type-check");
    assert!(
        bad_rep.to_diagnostics().iter().any(|d| d.code == "E612"),
        "expected E612 static budget failure, got: {:?}",
        bad_rep.to_diagnostics()
    );

    // Negative E611: non-decreasing while loop violates `decreases i`.
    let bad_loop_term = r#"
pure function infiniteUp(n: Integer) returns Integer
    require n is at least 0
{
    mutable i = n
    while i > 0 invariant i is at least 0 decreases i {
        set i to i + 1
    }
    return i
}
"#;
    let (_, _, bad_loop_rep) =
        verify_source("bad_loop_term.clarity", bad_loop_term, &[Target::Rust], &verify_opts())
            .expect("should type-check");
    assert!(
        bad_loop_rep.to_diagnostics().iter().any(|d| d.code == "E611"),
        "expected E611 loop termination failure, got: {:?}",
        bad_loop_rep.to_diagnostics()
    );

    // Negative E611: non-decreasing recursion violates `decreases n`.
    let bad_rec_term = r#"
pure function divergeRec(n: Integer) returns Integer
    require n is at least 0
    decreases n
{
    if n == 0 {
        return 0
    }
    return divergeRec(n + 1)
}
"#;
    let (_, _, bad_rec_rep) =
        verify_source("bad_rec_term.clarity", bad_rec_term, &[Target::Rust], &verify_opts())
            .expect("should type-check");
    assert!(
        bad_rec_rep.to_diagnostics().iter().any(|d| d.code == "E611"),
        "expected E611 recursive termination failure, got: {:?}",
        bad_rec_rep.to_diagnostics()
    );
}

#[test]
fn model_symmetry_reduction_compresses_state_space_and_validates_groups() {
    let base_model = r#"
model ThreeWorkers {
    state {
        w1: Integer = 0
        w2: Integer = 0
        w3: Integer = 0
    }
    always "at most one in critical section": (if w1 == 2 { 1 } else { 0 }) + (if w2 == 2 { 1 } else { 0 }) + (if w3 == 2 { 1 } else { 0 }) <= 1

    transition req1 when w1 == 0 { set w1 to 1 }
    transition enter1 when w1 == 1 and w2 != 2 and w3 != 2 { set w1 to 2 }
    transition exit1 when w1 == 2 { set w1 to 0 }

    transition req2 when w2 == 0 { set w2 to 1 }
    transition enter2 when w2 == 1 and w1 != 2 and w3 != 2 { set w2 to 2 }
    transition exit2 when w2 == 2 { set w2 to 0 }

    transition req3 when w3 == 0 { set w3 to 1 }
    transition enter3 when w3 == 1 and w1 != 2 and w2 != 2 { set w3 to 2 }
    transition exit3 when w3 == 2 { set w3 to 0 }
}
"#;
    let sym_model = base_model.replace(
        "    always \"at most one",
        "    symmetry { w1, w2, w3 }\n    always \"at most one",
    );

    let (_, _, rep_plain) =
        verify_source("plain_3w.clarity", base_model, &[Target::Rust], &verify_opts())
            .expect("plain model compiles");
    let (_, _, rep_sym) =
        verify_source("sym_3w.clarity", &sym_model, &[Target::Rust], &verify_opts())
            .expect("symmetric model compiles");

    let plain_states = match &rep_plain.models[0].report.verdict {
        ModelVerdict::Proved { stats } => stats.states_explored,
        other => panic!("expected plain model proved, got: {:?}", other),
    };
    let sym_states = match &rep_sym.models[0].report.verdict {
        ModelVerdict::Proved { stats } => stats.states_explored,
        other => panic!("expected symmetric model proved, got: {:?}", other),
    };
    // 3 identical workers with states {0,1,2} and mutual exclusion on 2:
    // Full reachable space = 20 states; canonical symmetry space = 7 states (~2.86x smaller!).
    assert_eq!(plain_states, 20, "unexpected plain 3-worker state count");
    assert_eq!(sym_states, 7, "unexpected symmetry-reduced 3-worker state count");
    assert!(sym_states * 2 < plain_states);

    // Invalid symmetry group (mismatched field types) rejected statically.
    let bad_sym = r#"
model BadSym {
    state {
        a: Integer = 0
        b: Boolean = false
    }
    symmetry { a, b }
    transition flip when not b { set b to true }
}
"#;
    assert!(
        compile_source("bad_sym.clarity", bad_sym, &[Target::Rust]).is_err(),
        "mismatched types in symmetry group must fail type check"
    );
}

#[test]
fn cli_incremental_blake3_store_differential_profile_and_bench_e2e() {
    let tmp = std::env::temp_dir().join(format!("clarity_cli_store_e2e_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    let src_path = tmp.join("suite.clarity");
    let store_dir = tmp.join("store");

    let v1 = r#"
pure function alpha(x: Integer) returns Integer
    require x is at least 0
    ensure result is at least 1
    budget max allocs 0, max stack 1
{
    return x + 1
}

pure function beta(x: Integer) returns Integer
    require x is at least 0
    ensure result == x * 2
{
    return x + x
}

pure function specClamp(x: Integer) returns Integer {
    if x < 0 {
        return 0
    }
    if x > 100 {
        return 100
    }
    return x
}

pure function fastClamp(x: Integer) returns Integer {
    return clamp x between 0 and 100
}

pure function buggyClamp(x: Integer) returns Integer {
    if x < 0 {
        return 0
    }
    if x > 99 {
        return 99
    }
    return x
}

model Toggle {
    state { on: Boolean = false }
    always "valid": on or not on
    transition flip when true { set on to not on }
}

property "beta is non-negative" trials 40 seed 7 for (x: Integer in 0..=50) {
    prove beta(x) >= 0
}

function main() {
    print("{alpha(5)} {beta(5)} {fastClamp(120)}")
}
"#;
    std::fs::write(&src_path, v1).unwrap();
    let clarity_bin = env!("CARGO_BIN_EXE_clarity");

    let run_test_json = || -> String {
        let out = Command::new(clarity_bin)
            .args([
                "test",
                src_path.to_str().unwrap(),
                "--store",
                store_dir.to_str().unwrap(),
                "--solver",
                "dvc4",
                "--json",
            ])
            .output()
            .expect("run clarity test");
        assert!(
            out.status.success(),
            "clarity test failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).trim().to_string()
    };

    // 1. Cold run: 0 cached, all 8 items (6 functions + 1 model + 1 property) executed.
    let j1 = run_test_json();
    assert!(j1.contains("\"ok\":true"), "j1={}", j1);
    assert!(j1.contains("\"cached\":0,"), "expected cold cache 0: {}", j1);
    assert!(j1.contains("\"executed\":8,"), "expected 8 executed: {}", j1);

    // 2. Warm re-run: all 8 cached, 0 executed!
    let j2 = run_test_json();
    assert!(j2.contains("\"cached\":8,"), "expected all 8 cached: {}", j2);
    assert!(j2.contains("\"executed\":0,"), "expected 0 executed: {}", j2);

    // 3. Comment + whitespace edit only: STILL 8 cached, 0 executed!
    let v2 = format!("// Extra comment\n\n{}\n// Trailing note\n", v1);
    std::fs::write(&src_path, &v2).unwrap();
    let j3 = run_test_json();
    assert!(
        j3.contains("\"cached\":8,") && j3.contains("\"executed\":0,"),
        "comment-only edit must stay 100% cached: {}",
        j3
    );

    // 4. Modify only `alpha` body (keeping contract true): only `alpha` + `main` (caller) re-execute (2), 6 stay cached!
    let v3 = v2.replace("return x + 1", "return x + 2");
    std::fs::write(&src_path, &v3).unwrap();
    let j4 = run_test_json();
    assert!(
        j4.contains("\"cached\":6,") && j4.contains("\"executed\":2,"),
        "editing alpha should re-verify only alpha + main (6 cached, 2 executed): {}",
        j4
    );

    // 5. Differential verification: `specClamp:fastClamp` PROVED EQUIVALENT by dvc4!
    let diff_ok = Command::new(clarity_bin)
        .args([
            "verify",
            src_path.to_str().unwrap(),
            "--compare",
            "specClamp:fastClamp",
            "--solver",
            "dvc4",
        ])
        .output()
        .expect("run clarity verify --compare eq");
    assert!(
        diff_ok.status.success(),
        "expected specClamp:fastClamp equivalent:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&diff_ok.stdout),
        String::from_utf8_lossy(&diff_ok.stderr)
    );
    assert!(
        String::from_utf8_lossy(&diff_ok.stdout).contains("PROVED EQUIVALENT"),
        "stdout:\n{}",
        String::from_utf8_lossy(&diff_ok.stdout)
    );

    // 6. Differential verification: `specClamp:buggyClamp` fails with shrunk counterexample + clr1_diff_ token!
    let diff_bad = Command::new(clarity_bin)
        .args([
            "verify",
            src_path.to_str().unwrap(),
            "--compare",
            "specClamp:buggyClamp",
            "--solver",
            "dvc4",
        ])
        .output()
        .expect("run clarity verify --compare bug");
    assert!(!diff_bad.status.success(), "buggyClamp must fail equivalence");
    let bad_out = String::from_utf8_lossy(&diff_bad.stdout);
    assert!(
        bad_out.contains("DIVERGED") && bad_out.contains("clr1_diff_"),
        "expected DIVERGED + clr1_diff_ replay token:\n{}",
        bad_out
    );

    // 7. Static profile (`clarity profile --static` and `--static --json`).
    let prof_json = Command::new(clarity_bin)
        .args(["profile", src_path.to_str().unwrap(), "--static", "--json"])
        .output()
        .expect("run clarity profile --static --json");
    assert!(
        prof_json.status.success(),
        "profile failed:\n{}",
        String::from_utf8_lossy(&prof_json.stderr)
    );
    let ptxt = String::from_utf8_lossy(&prof_json.stdout);
    assert!(
        ptxt.contains("\"functions\"") && ptxt.contains("\"alpha\"") && ptxt.contains("\"budgets\""),
        "unexpected profile json:\n{}",
        ptxt
    );

    // 8. Native benchmark + persistent store baseline save & compare (`clarity bench`).
    let bench_save = Command::new(clarity_bin)
        .args([
            "bench",
            src_path.to_str().unwrap(),
            "--samples",
            "2",
            "--store",
            store_dir.to_str().unwrap(),
            "--save",
            "v1",
        ])
        .output()
        .expect("run clarity bench --save");
    assert!(
        bench_save.status.success(),
        "bench save failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&bench_save.stdout),
        String::from_utf8_lossy(&bench_save.stderr)
    );
    let bench_cmp = Command::new(clarity_bin)
        .args([
            "bench",
            src_path.to_str().unwrap(),
            "--samples",
            "2",
            "--store",
            store_dir.to_str().unwrap(),
            "--compare",
            "v1",
            "--max-regression",
            "500",
        ])
        .output()
        .expect("run clarity bench --compare");
    assert!(
        bench_cmp.status.success(),
        "bench compare failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&bench_cmp.stdout),
        String::from_utf8_lossy(&bench_cmp.stderr)
    );
    assert!(
        String::from_utf8_lossy(&bench_cmp.stdout).contains("vs baseline 'v1'"),
        "stdout:\n{}",
        String::from_utf8_lossy(&bench_cmp.stdout)
    );

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn native_simd_float_select_and_deterministic_sim_e2e() {
    use clarity::formal::sim::{
        KvBugMode, KvClusterSim, SimVerifyConfig, replay_simulation, verify_simulation,
    };

    // 1. Native x86_64 + Wasm + macOS ARM64 Mach-O E2E for float XMM Select,
    //    even-guarded integer Select, and SSE2/NEON ListSum reductions.
    let tmp = std::env::temp_dir().join(format!(
        "clarity_simd_float_e2e_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    let src_path = tmp.join("numeric.clarity");
    let x86_bin = tmp.join("numeric_x86");
    let m4_bin = tmp.join("numeric_m4");
    let wasm_bin = tmp.join("numeric.wasm");

    let src = r#"
function main() {
    mutable x: Float = 0.5
    mutable facc: Float = 0.0
    mutable i = 0
    while i < 1000 {
        if x < 1.0 {
            set x to (x + 0.75) * 0.75
        } else {
            set x to (x - 0.5) * 0.875
        }
        set facc to facc + x
        set i to i + 1
    }

    mutable n = 27
    mutable iacc = 0
    mutable j = 0
    while j < 1000 {
        if (n % 2) == 0 {
            set n to (n / 2) + 17
        } else {
            set n to (n * 3) + 5
        }
        if n > 1000000 {
            set n to n - 999983
        }
        set iacc to iacc + n
        set j to j + 1
    }

    mutable ints: List of Integer = []
    mutable floats: List of Decimal = []
    mutable k = 0
    while k < 35 {
        let iv = (k * 7) - 50
        append iv to ints
        append 1.25 to floats
        set k to k + 1
    }
    let isum = sum of ints
    let fsum = sum of floats
    print("{facc}|{iacc}|{isum}|{fsum}")
}
"#;
    std::fs::write(&src_path, src).unwrap();

    let clarity_bin = env!("CARGO_BIN_EXE_clarity");
    let compile = Command::new(clarity_bin)
        .args([
            "compile",
            src_path.to_str().unwrap(),
            "-o",
            x86_bin.to_str().unwrap(),
            "--emit-macos-arm64",
            m4_bin.to_str().unwrap(),
            "--emit-wasm",
            wasm_bin.to_str().unwrap(),
        ])
        .output()
        .expect("compile numeric.clarity");
    assert!(
        compile.status.success(),
        "compile failed:\n{}",
        String::from_utf8_lossy(&compile.stderr)
    );
    assert!(m4_bin.exists() && std::fs::metadata(&m4_bin).unwrap().len() > 16384);
    assert!(wasm_bin.exists());

    let run_x86 = Command::new(&x86_bin).output().expect("run x86_64 binary");
    assert!(run_x86.status.success());
    let x86_out = String::from_utf8_lossy(&run_x86.stdout).trim().to_string();

    // Verify exact parity against Wasm execution via Node.
    let runner_js = r#"
const fs = require('fs');
const bytes = fs.readFileSync(process.argv[1]);
let out = '';
const mod = new WebAssembly.Module(bytes);
let mem;
const inst = new WebAssembly.Instance(mod, {
  env: {
    print_str(ptr, len) { out += Buffer.from(mem.buffer, ptr, len).toString('utf8') + '\n'; },
    clock_ms() { return BigInt(0); },
    read_file() { return 0; },
    write_file() {},
    serve_http() { return BigInt(-1); },
  },
});
mem = inst.exports.memory;
(inst.exports._start || inst.exports.main)();
process.stdout.write(out);
"#;
    let run_wasm = Command::new("node")
        .args(["-e", runner_js, wasm_bin.to_str().unwrap()])
        .output()
        .expect("run wasm binary");
    assert!(
        run_wasm.status.success(),
        "wasm failed:\n{}",
        String::from_utf8_lossy(&run_wasm.stderr)
    );
    let wasm_out = String::from_utf8_lossy(&run_wasm.stdout).trim().to_string();
    assert_eq!(x86_out, wasm_out, "x86_64 vs wasm output mismatch");
    assert!(x86_out.ends_with("|2415|43.75"), "unexpected output: {x86_out}");

    // 2. Deterministic simulation: correct cluster passes under fault injection;
    //    buggy SkipFsync cluster fails, shrinks, and replays bit-deterministically.
    let ok_cfg = SimVerifyConfig {
        trials: 25,
        seed: 42,
        ..SimVerifyConfig::default()
    };
    let ok_report = verify_simulation(&KvClusterSim::new(KvBugMode::None), &ok_cfg);
    assert!(
        ok_report.all_passed(),
        "correct KvClusterSim failed: {ok_report:?}"
    );

    let bug_sim = KvClusterSim::new(KvBugMode::SkipFsync);
    let bug_cfg = SimVerifyConfig {
        trials: 200,
        seed: 42,
        ..SimVerifyConfig::default()
    };
    let bug_report = verify_simulation(&bug_sim, &bug_cfg);
    assert!(!bug_report.all_passed(), "SkipFsync bug should be caught");
    let fail = bug_report.failure.as_ref().expect("failure details");
    let token_str = &fail.replay_token;
    assert!(token_str.starts_with("clr1_sim_"), "token: {token_str}");
    let replayed = replay_simulation(&bug_sim, &bug_cfg, token_str)
        .expect("replay SkipFsync counterexample");
    assert!(
        !matches!(replayed.outcome, clarity::formal::sim::SimOutcome::Passed),
        "replayed SkipFsync counterexample must reproduce failure"
    );

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn cli_sim_sarif_inspect_attestation_and_wasm_memo_e2e() {
    let clarity_bin = env!("CARGO_BIN_EXE_clarity");
    let tmp = std::env::temp_dir().join(format!(
        "clarity_platform_200x_e2e_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();

    // 1. clarity sim --builtin kv-raft (passes) & kv-skip-fsync (fails + replay + SARIF)
    let raft_ok = Command::new(clarity_bin)
        .args(["sim", "--builtin", "kv-raft", "--trials", "40", "--seed", "1", "--format", "json"])
        .output()
        .expect("run clarity sim --builtin kv-raft");
    assert!(
        raft_ok.status.success(),
        "kv-raft should pass:\n{}\n{}",
        String::from_utf8_lossy(&raft_ok.stdout),
        String::from_utf8_lossy(&raft_ok.stderr)
    );
    let raft_json = String::from_utf8_lossy(&raft_ok.stdout);
    assert!(raft_json.contains("\"ok\":true"), "raft json: {raft_json}");
    assert!(raft_json.contains("\"status\":\"passed\""), "raft json: {raft_json}");

    let skip_fail = Command::new(clarity_bin)
        .args(["sim", "--builtin", "kv-skip-fsync", "--trials", "100", "--seed", "1", "--format", "json"])
        .output()
        .expect("run clarity sim --builtin kv-skip-fsync");
    assert!(
        !skip_fail.status.success(),
        "kv-skip-fsync must fail under fault injection"
    );
    let skip_json = String::from_utf8_lossy(&skip_fail.stdout);
    let tok_start = skip_json
        .find("clr1_sim_")
        .expect("expected clr1_sim_ replay token in kv-skip-fsync json");
    let token: String = skip_json[tok_start..]
        .chars()
        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '-')
        .collect();
    assert!(token.len() > 16, "unexpected token: {token}");

    let replay_out = Command::new(clarity_bin)
        .args(["sim", "--builtin", "kv-skip-fsync", "--replay", &token, "--format", "sarif"])
        .output()
        .expect("replay kv-skip-fsync token in sarif format");
    assert!(!replay_out.status.success(), "replayed failure must exit non-zero");
    let sarif = String::from_utf8_lossy(&replay_out.stdout);
    assert!(sarif.contains("\"version\":\"2.1.0\""), "missing SARIF 2.1.0 version: {sarif}");
    assert!(sarif.contains("sarif-2.1.0.json"), "missing SARIF schema: {sarif}");
    assert!(sarif.contains(&token), "SARIF should carry replay token: {sarif}");

    // 2. clarity sim <model.clarity> + verify --sim --format sarif + fixed-model replay
    let model_path = tmp.join("ledger.clarity");
    let buggy_model_src = r#"
model Ledger {
    state {
        balance: Integer = 10
    }
    always "non_negative": balance >= 0
    transition withdraw {
        set balance to balance - 6
    }
}

function main() {
    print("ok")
}
"#;
    let fixed_model_src = r#"
model Ledger {
    state {
        balance: Integer = 10
    }
    always "non_negative": balance >= 0
    transition withdraw when balance >= 6 {
        set balance to balance - 6
    }
}

function main() {
    print("ok")
}
"#;
    std::fs::write(&model_path, buggy_model_src).unwrap();

    let model_fail = Command::new(clarity_bin)
        .args([
            "sim",
            model_path.to_str().unwrap(),
            "--trials",
            "20",
            "--seed",
            "1",
            "--format",
            "json",
        ])
        .output()
        .expect("run clarity sim on buggy model");
    assert!(!model_fail.status.success(), "buggy model must fail");
    let model_json = String::from_utf8_lossy(&model_fail.stdout);
    let mt_start = model_json
        .find("clr1_sim_")
        .expect("expected clr1_sim_ replay token for buggy model");
    let model_token: String = model_json[mt_start..]
        .chars()
        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '-')
        .collect();

    // Fix the bug in place and replay the exact failure token -> trace can no longer happen!
    std::fs::write(&model_path, fixed_model_src).unwrap();
    let fixed_replay = Command::new(clarity_bin)
        .args([
            "sim",
            model_path.to_str().unwrap(),
            "--replay",
            &model_token,
        ])
        .output()
        .expect("replay buggy token on fixed model");
    assert!(
        fixed_replay.status.success(),
        "replaying old failure token on fixed model should succeed:\n{}\n{}",
        String::from_utf8_lossy(&fixed_replay.stdout),
        String::from_utf8_lossy(&fixed_replay.stderr)
    );

    let verify_sarif = Command::new(clarity_bin)
        .args([
            "verify",
            model_path.to_str().unwrap(),
            "--sim",
            "--sim-trials",
            "10",
            "--format",
            "sarif",
        ])
        .output()
        .expect("run clarity verify --sim --format sarif");
    assert!(
        verify_sarif.status.success(),
        "verify --sim on fixed model failed:\n{}\n{}",
        String::from_utf8_lossy(&verify_sarif.stdout),
        String::from_utf8_lossy(&verify_sarif.stderr)
    );
    let vs_out = String::from_utf8_lossy(&verify_sarif.stdout);
    assert!(vs_out.contains("\"version\":\"2.1.0\""), "verify sarif: {vs_out}");

    // 3. clarity inspect --verify-source --json + tamper detection + Wasm memoized fib(36)
    let fib_path = tmp.join("fib36.clarity");
    let fib_bin = tmp.join("fib36_x86");
    let fib_wasm = tmp.join("fib36.wasm");
    let fib_src = r#"
pure function fib(n: Integer) returns Integer {
    if n <= 1 {
        return n
    }
    return fib(n - 1) + fib(n - 2)
}

function main() {
    print("{fib(36)}")
}
"#;
    std::fs::write(&fib_path, fib_src).unwrap();
    let compile_fib = Command::new(clarity_bin)
        .args([
            "compile",
            fib_path.to_str().unwrap(),
            "-o",
            fib_bin.to_str().unwrap(),
            "--emit-wasm",
            fib_wasm.to_str().unwrap(),
        ])
        .output()
        .expect("compile fib36");
    assert!(
        compile_fib.status.success(),
        "compile fib36 failed:\n{}",
        String::from_utf8_lossy(&compile_fib.stderr)
    );

    // Matching source passes attestation
    let inspect_ok = Command::new(clarity_bin)
        .args([
            "inspect",
            fib_bin.to_str().unwrap(),
            "--verify-source",
            fib_path.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("inspect matching source");
    assert!(
        inspect_ok.status.success(),
        "inspect --verify-source failed:\n{}\n{}",
        String::from_utf8_lossy(&inspect_ok.stdout),
        String::from_utf8_lossy(&inspect_ok.stderr)
    );
    let inspect_json = String::from_utf8_lossy(&inspect_ok.stdout);
    assert!(inspect_json.contains("\"source_match\":true"), "inspect json: {inspect_json}");

    // Modified source fails attestation
    let modified_path = tmp.join("fib36_modified.clarity");
    std::fs::write(&modified_path, fib_src.replace("fib(36)", "fib(35)")).unwrap();
    let inspect_mismatch = Command::new(clarity_bin)
        .args([
            "inspect",
            fib_bin.to_str().unwrap(),
            "--verify-source",
            modified_path.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("inspect modified source");
    assert!(
        !inspect_mismatch.status.success(),
        "modified source must fail attestation"
    );

    // Tampered binary fails attestation
    let tampered_bin = tmp.join("fib36_tampered");
    let mut bin_bytes = std::fs::read(&fib_bin).unwrap();
    let flip_idx = bin_bytes.len() - 4;
    bin_bytes[flip_idx] ^= 0xff;
    std::fs::write(&tampered_bin, &bin_bytes).unwrap();
    let inspect_tampered = Command::new(clarity_bin)
        .args([
            "inspect",
            tampered_bin.to_str().unwrap(),
            "--verify-source",
            fib_path.to_str().unwrap(),
        ])
        .output()
        .expect("inspect tampered binary");
    assert!(
        !inspect_tampered.status.success(),
        "tampered binary must fail attestation"
    );

    // Wasm memoized fib(36) produces exact 14930352 instantaneously
    let runner_js = r#"
const fs = require('fs');
const bytes = fs.readFileSync(process.argv[1]);
let out = '', mem;
const inst = new WebAssembly.Instance(new WebAssembly.Module(bytes), {
  env: {
    print_str(ptr, len) { out += Buffer.from(mem.buffer, ptr, len).toString('utf8') + '\n'; },
    clock_ms() { return BigInt(0); },
    read_file() { return 0; },
    write_file() {},
    serve_http() { return BigInt(-1); },
  },
});
mem = inst.exports.memory;
(inst.exports._start || inst.exports.main)();
process.stdout.write(out);
"#;
    let run_wasm = Command::new("node")
        .args(["-e", runner_js, fib_wasm.to_str().unwrap()])
        .output()
        .expect("run fib36 wasm");
    assert!(run_wasm.status.success(), "fib36 wasm failed");
    assert_eq!(String::from_utf8_lossy(&run_wasm.stdout).trim(), "14930352");

    let _ = std::fs::remove_dir_all(&tmp);
}
