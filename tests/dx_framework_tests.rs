use std::fs;
use std::io::{Read, Write};
use std::net::TcpStream;
use std::path::{Path, PathBuf};
use std::process::Command;

use clarity::cli::run_args;
use clarity::docs::{self, DocsFormat};
use clarity::gui_host::{self, GuiEvent, GuiNode, GuiOptions};
use clarity::learn;
use clarity::tui_host::{self, TuiKeyEvent, TuiNode};

fn scratch_dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "clarity-dx-test-{}-{}",
        name,
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create scratch dir");
    dir
}

fn s(items: &[&str]) -> Vec<String> {
    items.iter().map(|x| (*x).to_string()).collect()
}

#[test]
fn docs_cover_all_topics_error_codes_search_and_exports() {
    assert!(docs::all_topics().len() >= 21);
    assert!(docs::all_errors().len() >= 55);

    for topic in docs::all_topics() {
        assert!(
            docs::find_topic(topic.id).is_some(),
            "missing topic lookup for {}",
            topic.id
        );
        let text = docs::render_topic(topic, DocsFormat::Text, false);
        let md = docs::render_topic(topic, DocsFormat::Markdown, false);
        let html = docs::render_topic(topic, DocsFormat::Html, false);
        assert!(!text.trim().is_empty(), "empty text for {}", topic.id);
        assert!(!md.trim().is_empty(), "empty md for {}", topic.id);
        assert!(html.contains("<!doctype html>"), "bad html for {}", topic.id);
    }

    for code in [
        "E101", "E106", "E110", "E113", "E200", "E207", "E301", "E310", "E325", "E330", "E401",
        "E501", "E601", "E607", "E609", "E612", "E615",
    ] {
        let err = docs::find_error(code).unwrap_or_else(|| panic!("missing error doc {code}"));
        let rendered = docs::render_error(err, DocsFormat::Markdown, false);
        assert!(rendered.contains(code));
        assert!(rendered.contains(err.name));
    }

    let chromium_hits = docs::search_docs("chromium");
    assert!(
        chromium_hits.iter().any(|h| h.id == "gui"),
        "expected 'gui' topic in search hits for chromium: {chromium_hits:?}"
    );
    let snap_hits = docs::search_docs("assertSnapshot");
    assert!(
        snap_hits.iter().any(|h| h.id == "testing"),
        "expected 'testing' topic in search hits for assertSnapshot"
    );

    let dir = scratch_dir("docs-export");
    let out_html = dir.join("handbook.html");
    run_args(&s(&[
        "docs",
        "--all",
        "--format",
        "html",
        "--out",
        &out_html.to_string_lossy(),
    ]))
    .expect("export complete html handbook");
    let html = fs::read_to_string(&out_html).expect("read handbook html");
    assert!(html.contains("Clarity Complete Handbook"));
    assert!(html.contains("E615"));
    assert!(html.contains("clarity:gui"));

    run_args(&s(&["guide", "tui", "--no-color"])).expect("guide alias works");
    run_args(&s(&["docs", "E601", "--no-color"])).expect("error lookup via CLI works");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn learn_all_15_lessons_starter_fails_and_solution_passes() {
    let lessons = learn::all_lessons();
    assert_eq!(lessons.len(), 15, "expected 15 progressive lessons");

    for lesson in lessons {
        let starter_res = learn::verify_lesson_source(lesson, lesson.starter);
        assert!(
            !starter_res.passed,
            "Lesson {} starter should FAIL before user solves it, but it passed: {}",
            lesson.id, starter_res.message
        );

        let solution_res = learn::verify_lesson_source(lesson, lesson.solution);
        assert!(
            solution_res.passed,
            "Lesson {} reference solution MUST pass, got:\n{}",
            lesson.id, solution_res.message
        );
    }

    // Exercise the real CLI start -> check (fail) -> solution --apply -> check (pass) -> progress -> reset flow.
    let dir = scratch_dir("learn-cli");
    let dstr = dir.to_string_lossy().into_owned();
    run_args(&s(&["learn", "list", "--dir", &dstr])).expect("learn list");
    run_args(&s(&["learn", "start", "01", "--dir", &dstr])).expect("learn start 01");
    assert!(
        run_args(&s(&["learn", "check", "01", "--dir", &dstr])).is_err(),
        "starter should fail check"
    );
    run_args(&s(&["learn", "hint", "01"])).expect("learn hint 01");
    run_args(&s(&["learn", "solution", "01", "--apply", "--dir", &dstr]))
        .expect("apply solution 01");
    run_args(&s(&["learn", "check", "01", "--dir", &dstr])).expect("solution should pass check");
    assert!(learn::load_progress(&dir).contains("01-hello-functions"));

    run_args(&s(&["learn", "reset", "01", "--dir", &dstr])).expect("reset 01");
    assert!(!learn::load_progress(&dir).contains("01-hello-functions"));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn unit_test_framework_runs_caches_filters_fails_and_writes_junit() {
    let dir = scratch_dir("unit-test");
    let store = dir.join("store");
    let junit = dir.join("junit.xml");

    // 1. Run examples/testing-showcase with Clarity runtime + BLAKE3 cache + JUnit export.
    run_args(&s(&[
        "test",
        "examples/testing-showcase",
        "--store",
        &store.to_string_lossy(),
        "--junit",
        &junit.to_string_lossy(),
    ]))
    .expect("testing-showcase passes on Clarity runtime");

    let xml = fs::read_to_string(&junit).expect("junit xml written");
    assert!(xml.contains("<testsuites"));
    assert!(xml.contains("subtotal sums items accurately"));
    assert!(xml.contains("<skipped />"));

    // 2. Second run hits BLAKE3 incremental cache cleanly.
    run_args(&s(&[
        "test",
        "examples/testing-showcase",
        "--store",
        &store.to_string_lossy(),
    ]))
    .expect("cached second run passes");

    // 3. Tag filter works.
    run_args(&s(&[
        "test",
        "examples/testing-showcase",
        "-k",
        "#snapshot",
        "--no-cache",
    ]))
    .expect("tag filter passes");

    // 4. Failing assertion & snapshot diff report E615 with clear diff.
    let failing = dir.join("failing.clarity");
    fs::write(
        &failing,
        r#"from "clarity:test" use { assertEqual, assertSnapshot }

test "detects mismatch" {
    assertEqual(2 + 2, 5)
}

test "detects snapshot diff" {
    assertSnapshot("banner", "line1\nwrong", "line1\nright")
}
"#,
    )
    .expect("write failing test");
    let err = run_args(&s(&["test", &failing.to_string_lossy(), "--no-cache"]))
        .expect_err("failing tests must return Err");
    assert!(err.contains("E615"), "expected E615 diagnostic, got:\n{err}");
    assert!(
        err.contains("actual:   4") && err.contains("expected: 5"),
        "expected actual vs expected diff, got:\n{err}"
    );
    assert!(
        err.contains("expected L2: right") && err.contains("actual   L2: wrong"),
        "expected snapshot line diff, got:\n{err}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn multi_target_tests_pass_across_clarity_ts_go_and_rust() {
    for example in [
        "examples/testing-showcase",
        "examples/tui-dashboard",
        "examples/gui-studio",
    ] {
        run_args(&s(&["test", example, "--target", "all", "--no-cache"]))
            .unwrap_or_else(|e| panic!("`clarity test {example} --target all` failed:\n{e}"));
    }
}

#[test]
fn tui_and_gui_examples_run_headlessly_via_clarity_run() {
    let bin = env!("CARGO_BIN_EXE_clarity");

    let out_test = Command::new(bin)
        .args(["run", "examples/testing-showcase"])
        .stdin(std::process::Stdio::null())
        .output()
        .expect("run testing-showcase binary");
    assert!(
        out_test.status.success(),
        "testing-showcase failed: {}",
        String::from_utf8_lossy(&out_test.stderr)
    );
    let stdout_test = String::from_utf8_lossy(&out_test.stdout);
    assert!(stdout_test.contains("Customer: Dominic"));

    let out_tui = Command::new(bin)
        .args(["run", "examples/tui-dashboard"])
        .env("CLARITY_TUI_HEADLESS", "1")
        .stdin(std::process::Stdio::null())
        .output()
        .expect("run tui-dashboard binary");
    assert!(
        out_tui.status.success(),
        "tui-dashboard failed: {}",
        String::from_utf8_lossy(&out_tui.stderr)
    );
    let stdout_tui = String::from_utf8_lossy(&out_tui.stdout);
    assert!(stdout_tui.contains("Clarity Ops TUI"));

    let out_gui = Command::new(bin)
        .args(["run", "examples/gui-studio"])
        .env("CLARITY_GUI_HEADLESS", "1")
        .stdin(std::process::Stdio::null())
        .output()
        .expect("run gui-studio binary headlessly");
    assert!(
        out_gui.status.success(),
        "gui-studio headless failed: {}",
        String::from_utf8_lossy(&out_gui.stderr)
    );
    let stdout_gui = String::from_utf8_lossy(&out_gui.stdout);
    assert!(stdout_gui.contains("Clarity Release Studio"));
    assert!(stdout_gui.contains("Ship Verified Build"));
}

#[test]
fn tui_host_renders_plain_and_ansi_and_steps_state() {
    let node = tui_host::step_app(
        0i64,
        vec![
            TuiKeyEvent {
                key: "+".into(),
                ctrl: false,
                alt: false,
                width: 80,
                height: 24,
            },
            TuiKeyEvent {
                key: "+".into(),
                ctrl: false,
                alt: false,
                width: 80,
                height: 24,
            },
        ],
        |n| {
            Ok(TuiNode::panel(
                "Counter",
                TuiNode::column(vec![
                    TuiNode::heading("State"),
                    TuiNode::text(format!("Count={n}")),
                    TuiNode::progress("Goal", *n, 4),
                ]),
            ))
        },
        |n, ev| Ok(if ev.key == "+" { Some(n + 1) } else { None }),
    )
    .expect("step_app");

    let plain = tui_host::render_text(&node, 50, 20);
    let ansi = tui_host::render_ansi(&node, 50, 20);
    assert!(plain.contains("Counter"));
    assert!(plain.contains("Count=2"));
    assert!(plain.contains("50%"));
    assert!(!plain.contains("\x1b["));
    assert!(ansi.contains("\x1b["));
}

fn http_request(port: u16, req: &str) -> String {
    let mut stream = TcpStream::connect(("127.0.0.1", port)).expect("connect loopback gui");
    stream.write_all(req.as_bytes()).expect("write request");
    let _ = stream.flush();
    let mut buf = String::new();
    let _ = stream.read_to_string(&mut buf);
    buf
}

#[test]
fn gui_host_loopback_bridge_auth_and_native_python_drivers() {
    let info = gui_host::detect_backends();
    assert!(!info.active.is_empty());

    // Verify embedded Linux GTK3 and Tk Python drivers have valid Python syntax.
    for (name, script) in [
        ("LINUX_GTK3_DRIVER_PY", gui_host::LINUX_GTK3_DRIVER_PY),
        ("LINUX_TK_DRIVER_PY", gui_host::LINUX_TK_DRIVER_PY),
    ] {
        let py = if Path::new("/usr/bin/python3").is_file() {
            "/usr/bin/python3"
        } else {
            "python3"
        };
        let out = Command::new(py)
            .args(["-c", "import ast, sys; ast.parse(sys.stdin.read())"])
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .and_then(|mut ch| {
                if let Some(mut stdin) = ch.stdin.take() {
                    stdin.write_all(script.as_bytes())?;
                }
                ch.wait_with_output()
            })
            .expect("run python3 syntax check");
        assert!(
            out.status.success(),
            "{name} failed Python ast.parse: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // Exercise the real loopback HTTP bridge (auth rejection, GET /, GET /tree, POST /action, close).
    let opts = GuiOptions::web("Loopback Demo", 0);
    gui_host::test_loopback_roundtrip(
        &opts,
        1i64,
        |n| {
            Ok(GuiNode {
                kind: "window".into(),
                label: "Loopback Demo".into(),
                children: vec![
                    GuiNode {
                        kind: "text".into(),
                        text: format!("Count={n}"),
                        ..Default::default()
                    },
                    GuiNode {
                        kind: "button".into(),
                        id: "inc".into(),
                        label: "Increment".into(),
                        tone: "primary".into(),
                        ..Default::default()
                    },
                ],
                ..Default::default()
            })
        },
        |n, ev: GuiEvent| {
            if ev.kind == "close" {
                Ok(None)
            } else if ev.action_id == "inc" {
                Ok(Some(n + 1))
            } else {
                Ok(Some(n))
            }
        },
        |port, token| {
            // 1. Wrong token -> 403 Forbidden
            let bad = http_request(
                port,
                "GET /tree?token=wrong HTTP/1.1\r\nHost: 127.0.0.1\r\n\r\n",
            );
            assert!(bad.starts_with("HTTP/1.1 403"), "expected 403, got: {bad}");

            // 2. GET / returns HTML with live bridge script
            let index = http_request(
                port,
                &format!("GET /?token={token} HTTP/1.1\r\nHost: 127.0.0.1\r\n\r\n"),
            );
            assert!(index.starts_with("HTTP/1.1 200"));
            assert!(index.contains("Count=1"));
            assert!(index.contains("claritySend"));

            // 3. GET /tree returns JSON tree
            let tree = http_request(
                port,
                &format!("GET /tree?token={token} HTTP/1.1\r\nHost: 127.0.0.1\r\n\r\n"),
            );
            assert!(tree.starts_with("HTTP/1.1 200"));
            assert!(tree.contains("\"kind\":\"window\""));

            // 4. POST /action mutates state from 1 -> 2
            let body = r#"{"kind":"click","actionId":"inc","value":""}"#;
            let action_req = format!(
                "POST /action?token={token} HTTP/1.1\r\nHost: 127.0.0.1\r\nContent-Length: {}\r\n\r\n{body}",
                body.len()
            );
            let act = http_request(port, &action_req);
            assert!(act.starts_with("HTTP/1.1 200"));
            assert!(act.contains("\"closed\":false"));
            assert!(act.contains("Count=2"));

            // 5. Close window shuts server loop down cleanly
            let close_body = r#"{"kind":"close","actionId":"window","value":""}"#;
            let close_req = format!(
                "POST /action?token={token} HTTP/1.1\r\nHost: 127.0.0.1\r\nContent-Length: {}\r\n\r\n{close_body}",
                close_body.len()
            );
            let closed = http_request(port, &close_req);
            assert!(closed.contains("\"closed\":true"));
            Ok(())
        },
    )
    .expect("loopback gui roundtrip");
}
