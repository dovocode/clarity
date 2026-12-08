use std::fs;
use std::io::Cursor;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

use clarity::lsp::json::{JsonValue, parse_json, read_lsp_message, write_lsp_message};
use clarity::lsp::{path_to_uri, run_on_streams};

static LSP_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn temp_dir(prefix: &str) -> PathBuf {
    let id = LSP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "clarity-lsp-test-{}-{}-{}",
        prefix,
        std::process::id(),
        id
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn send(buf: &mut Vec<u8>, msg: JsonValue) {
    write_lsp_message(buf, &msg).expect("write lsp message");
}

fn read_all_messages(raw: &[u8]) -> Vec<JsonValue> {
    let mut cur = Cursor::new(raw);
    let mut out = Vec::new();
    while let Some(msg) = read_lsp_message(&mut cur).expect("read lsp message") {
        out.push(msg);
    }
    out
}

#[test]
fn lsp_supports_multi_file_diagnostics_hover_definition_symbols_completion_and_quickfix() {
    let dir = temp_dir("project");
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::write(
        dir.join("clarity.toml"),
        "[project]\nname = \"demo\"\nversion = \"0.1.0\"\nentry = \"src/main.clarity\"\n",
    )
    .unwrap();

    let pricing_path = dir.join("src/pricing.clarity");
    let pricing_src = r#"public record Line Item {
    title: Text
    cents: Whole
}

public choice Billing Error {
    empty order
    invalid discount(reason: Text)
}

public to calculate subtotal of (items: List of Line Item) returning Whole or fails with Billing Error {
    if items is empty {
        fail with Billing Error.empty order
    }
    mutable total = 0
    for each item in items {
        add item.cents to total
    }
    succeed with total
}
"#;
    fs::write(&pricing_path, pricing_src).unwrap();

    let main_path = dir.join("src/main.clarity");
    let main_src = r#"from "./pricing" use { Line Item, Billing Error, calculate subtotal }

to main {
    first = Line Item { title: "Coffee", cents: 1800 }
    items = [first]
    check calculate subtotal of (items) {
        when ok(total) { print(total) }
        when error(err) { print("failed") }
    }
}
"#;
    fs::write(&main_path, main_src).unwrap();

    let pricing_canon = fs::canonicalize(&pricing_path).unwrap();
    let main_canon = fs::canonicalize(&main_path).unwrap();
    let main_uri = path_to_uri(&main_canon);
    let pricing_uri = path_to_uri(&pricing_canon);

    let mut input = Vec::new();
    // 1. initialize
    send(
        &mut input,
        JsonValue::obj(vec![
            ("jsonrpc", JsonValue::str("2.0")),
            ("id", JsonValue::Int(1)),
            ("method", JsonValue::str("initialize")),
            ("params", JsonValue::obj(vec![])),
        ]),
    );
    // 2. didOpen main.clarity (clean)
    send(
        &mut input,
        JsonValue::obj(vec![
            ("jsonrpc", JsonValue::str("2.0")),
            ("method", JsonValue::str("textDocument/didOpen")),
            (
                "params",
                JsonValue::obj(vec![(
                    "textDocument",
                    JsonValue::obj(vec![
                        ("uri", JsonValue::str(&main_uri)),
                        ("languageId", JsonValue::str("clarity")),
                        ("version", JsonValue::Int(1)),
                        ("text", JsonValue::str(main_src)),
                    ]),
                )]),
            ),
        ]),
    );
    // 3. hover on `Line Item` in main.clarity (line 3, col 14)
    send(
        &mut input,
        JsonValue::obj(vec![
            ("jsonrpc", JsonValue::str("2.0")),
            ("id", JsonValue::Int(2)),
            ("method", JsonValue::str("textDocument/hover")),
            (
                "params",
                JsonValue::obj(vec![
                    ("textDocument", JsonValue::obj(vec![("uri", JsonValue::str(&main_uri))])),
                    (
                        "position",
                        JsonValue::obj(vec![
                            ("line", JsonValue::Int(3)),
                            ("character", JsonValue::Int(14)),
                        ]),
                    ),
                ]),
            ),
        ]),
    );
    // 4. definition on `calculate subtotal` in main.clarity (line 5, col 15) -> pricing.clarity
    send(
        &mut input,
        JsonValue::obj(vec![
            ("jsonrpc", JsonValue::str("2.0")),
            ("id", JsonValue::Int(3)),
            ("method", JsonValue::str("textDocument/definition")),
            (
                "params",
                JsonValue::obj(vec![
                    ("textDocument", JsonValue::obj(vec![("uri", JsonValue::str(&main_uri))])),
                    (
                        "position",
                        JsonValue::obj(vec![
                            ("line", JsonValue::Int(5)),
                            ("character", JsonValue::Int(15)),
                        ]),
                    ),
                ]),
            ),
        ]),
    );
    // 5. documentSymbol on pricing.clarity
    send(
        &mut input,
        JsonValue::obj(vec![
            ("jsonrpc", JsonValue::str("2.0")),
            ("method", JsonValue::str("textDocument/didOpen")),
            (
                "params",
                JsonValue::obj(vec![(
                    "textDocument",
                    JsonValue::obj(vec![
                        ("uri", JsonValue::str(&pricing_uri)),
                        ("languageId", JsonValue::str("clarity")),
                        ("version", JsonValue::Int(1)),
                        ("text", JsonValue::str(pricing_src)),
                    ]),
                )]),
            ),
        ]),
    );
    send(
        &mut input,
        JsonValue::obj(vec![
            ("jsonrpc", JsonValue::str("2.0")),
            ("id", JsonValue::Int(4)),
            ("method", JsonValue::str("textDocument/documentSymbol")),
            (
                "params",
                JsonValue::obj(vec![(
                    "textDocument",
                    JsonValue::obj(vec![("uri", JsonValue::str(&pricing_uri))]),
                )]),
            ),
        ]),
    );
    // 6. dot-completion after `Billing Error.` in pricing.clarity (line 12, col 32)
    send(
        &mut input,
        JsonValue::obj(vec![
            ("jsonrpc", JsonValue::str("2.0")),
            ("id", JsonValue::Int(5)),
            ("method", JsonValue::str("textDocument/completion")),
            (
                "params",
                JsonValue::obj(vec![
                    (
                        "textDocument",
                        JsonValue::obj(vec![("uri", JsonValue::str(&pricing_uri))]),
                    ),
                    (
                        "position",
                        JsonValue::obj(vec![
                            ("line", JsonValue::Int(12)),
                            ("character", JsonValue::Int(32)),
                        ]),
                    ),
                ]),
            ),
        ]),
    );
    // 7. semanticTokens/full on pricing.clarity
    send(
        &mut input,
        JsonValue::obj(vec![
            ("jsonrpc", JsonValue::str("2.0")),
            ("id", JsonValue::Int(6)),
            ("method", JsonValue::str("textDocument/semanticTokens/full")),
            (
                "params",
                JsonValue::obj(vec![(
                    "textDocument",
                    JsonValue::obj(vec![("uri", JsonValue::str(&pricing_uri))]),
                )]),
            ),
        ]),
    );
    // 8. didChange introducing invalid `==` operator -> diagnostic + quick fix
    let broken_src = "to main {\n    x = 1\n    if x == 1 {\n        print(x)\n    }\n}\n";
    send(
        &mut input,
        JsonValue::obj(vec![
            ("jsonrpc", JsonValue::str("2.0")),
            ("method", JsonValue::str("textDocument/didChange")),
            (
                "params",
                JsonValue::obj(vec![
                    (
                        "textDocument",
                        JsonValue::obj(vec![
                            ("uri", JsonValue::str(&main_uri)),
                            ("version", JsonValue::Int(2)),
                        ]),
                    ),
                    (
                        "contentChanges",
                        JsonValue::Array(vec![JsonValue::obj(vec![(
                            "text",
                            JsonValue::str(broken_src),
                        )])]),
                    ),
                ]),
            ),
        ]),
    );
    // 9. codeAction for `Unexpected '==' operator`
    send(
        &mut input,
        JsonValue::obj(vec![
            ("jsonrpc", JsonValue::str("2.0")),
            ("id", JsonValue::Int(7)),
            ("method", JsonValue::str("textDocument/codeAction")),
            (
                "params",
                JsonValue::obj(vec![
                    ("textDocument", JsonValue::obj(vec![("uri", JsonValue::str(&main_uri))])),
                    (
                        "context",
                        JsonValue::obj(vec![(
                            "diagnostics",
                            JsonValue::Array(vec![JsonValue::obj(vec![
                                ("message", JsonValue::str("Unexpected '==' operator")),
                                (
                                    "range",
                                    JsonValue::obj(vec![
                                        (
                                            "start",
                                            JsonValue::obj(vec![
                                                ("line", JsonValue::Int(2)),
                                                ("character", JsonValue::Int(9)),
                                            ]),
                                        ),
                                        (
                                            "end",
                                            JsonValue::obj(vec![
                                                ("line", JsonValue::Int(2)),
                                                ("character", JsonValue::Int(11)),
                                            ]),
                                        ),
                                    ]),
                                ),
                            ])]),
                        )]),
                    ),
                ]),
            ),
        ]),
    );
    // 10. shutdown + exit
    send(
        &mut input,
        JsonValue::obj(vec![
            ("jsonrpc", JsonValue::str("2.0")),
            ("id", JsonValue::Int(8)),
            ("method", JsonValue::str("shutdown")),
        ]),
    );
    send(
        &mut input,
        JsonValue::obj(vec![
            ("jsonrpc", JsonValue::str("2.0")),
            ("method", JsonValue::str("exit")),
        ]),
    );

    let mut output = Vec::new();
    let exit_code = run_on_streams(&mut Cursor::new(input), &mut output).expect("run lsp");
    assert_eq!(exit_code, 0);

    let messages = read_all_messages(&output);

    // Verify initialize response
    let init_resp = messages
        .iter()
        .find(|m| m.get("id") == Some(&JsonValue::Int(1)))
        .expect("init response");
    assert_eq!(
        init_resp
            .get("result")
            .and_then(|r| r.get("serverInfo"))
            .and_then(|s| s.get("name"))
            .and_then(JsonValue::as_str),
        Some("clarity-lsp")
    );

    // Verify hover on `Line Item` returns record fields
    let hover_resp = messages
        .iter()
        .find(|m| m.get("id") == Some(&JsonValue::Int(2)))
        .expect("hover response");
    let hover_text = hover_resp
        .get("result")
        .and_then(|r| r.get("contents"))
        .and_then(|c| c.get("value"))
        .and_then(JsonValue::as_str)
        .unwrap_or("");
    assert!(hover_text.contains("public record Line Item"), "got: {}", hover_text);
    assert!(hover_text.contains("cents: Whole"), "got: {}", hover_text);

    // Verify cross-module go-to-definition lands in pricing.clarity
    let def_resp = messages
        .iter()
        .find(|m| m.get("id") == Some(&JsonValue::Int(3)))
        .expect("definition response");
    let def_uri = def_resp
        .get("result")
        .and_then(|r| r.get("uri"))
        .and_then(JsonValue::as_str)
        .unwrap_or("");
    assert_eq!(def_uri, pricing_uri);

    // Verify document symbols for pricing.clarity
    let sym_resp = messages
        .iter()
        .find(|m| m.get("id") == Some(&JsonValue::Int(4)))
        .expect("symbol response");
    let syms = sym_resp
        .get("result")
        .and_then(JsonValue::as_array)
        .expect("symbol array");
    let sym_names: Vec<&str> = syms
        .iter()
        .filter_map(|s| s.get("name").and_then(JsonValue::as_str))
        .collect();
    assert!(sym_names.contains(&"Line Item"), "got: {:?}", sym_names);
    assert!(sym_names.contains(&"Billing Error"), "got: {:?}", sym_names);
    assert!(sym_names.contains(&"calculate subtotal"), "got: {:?}", sym_names);

    // Verify dot-completion after `Billing Error.` suggests choice variants
    let comp_resp = messages
        .iter()
        .find(|m| m.get("id") == Some(&JsonValue::Int(5)))
        .expect("completion response");
    let comp_labels: Vec<&str> = comp_resp
        .get("result")
        .and_then(JsonValue::as_array)
        .unwrap()
        .iter()
        .filter_map(|i| i.get("label").and_then(JsonValue::as_str))
        .collect();
    assert!(comp_labels.contains(&"empty order"), "got: {:?}", comp_labels);
    assert!(comp_labels.contains(&"invalid discount"), "got: {:?}", comp_labels);

    // Verify semantic tokens returned (multiple of 5 integers)
    let sem_resp = messages
        .iter()
        .find(|m| m.get("id") == Some(&JsonValue::Int(6)))
        .expect("semantic tokens response");
    let sem_data = sem_resp
        .get("result")
        .and_then(|r| r.get("data"))
        .and_then(JsonValue::as_array)
        .expect("semantic tokens data");
    assert!(!sem_data.is_empty());
    assert_eq!(sem_data.len() % 5, 0);

    // Verify broken edit published a diagnostic about `==`
    let has_eq_diag = messages.iter().any(|m| {
        m.get("method").and_then(JsonValue::as_str) == Some("textDocument/publishDiagnostics")
            && m.get("params")
                .and_then(|p| p.get("diagnostics"))
                .and_then(JsonValue::as_array)
                .is_some_and(|ds| {
                    ds.iter().any(|d| {
                        d.get("message")
                            .and_then(JsonValue::as_str)
                            .is_some_and(|s| s.contains("Unexpected '==' operator"))
                    })
                })
    });
    assert!(has_eq_diag, "expected diagnostic for '==' operator");

    // Verify quick-fix code action replaces `==` with `is`
    let ca_resp = messages
        .iter()
        .find(|m| m.get("id") == Some(&JsonValue::Int(7)))
        .expect("code action response");
    let ca_json = ca_resp.to_json_string();
    assert!(ca_json.contains("Replace with 'is'"), "got: {}", ca_json);
    assert!(ca_json.contains("\"newText\":\"is\""), "got: {}", ca_json);
}

#[test]
fn textmate_grammar_and_vscode_manifests_are_valid_json() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let tm_raw = fs::read_to_string(manifest_dir.join("editors/vscode/syntaxes/clarity.tmLanguage.json"))
        .expect("read clarity.tmLanguage.json");
    let tm = parse_json(&tm_raw).expect("parse clarity.tmLanguage.json");
    assert_eq!(
        tm.get("scopeName").and_then(JsonValue::as_str),
        Some("source.clarity")
    );
    assert!(tm.get("repository").and_then(|r| r.get("strings")).is_some());
    assert!(tm.get("repository").and_then(|r| r.get("declarations")).is_some());
    assert!(tm.get("repository").and_then(|r| r.get("control-phrases")).is_some());

    let lc_raw = fs::read_to_string(manifest_dir.join("editors/vscode/language-configuration.json"))
        .expect("read language-configuration.json");
    let _ = parse_json(&lc_raw).expect("parse language-configuration.json");

    let pkg_raw = fs::read_to_string(manifest_dir.join("editors/vscode/package.json"))
        .expect("read vscode package.json");
    let pkg = parse_json(&pkg_raw).expect("parse vscode package.json");
    assert_eq!(
        pkg.get("name").and_then(JsonValue::as_str),
        Some("clarity-language")
    );
}
