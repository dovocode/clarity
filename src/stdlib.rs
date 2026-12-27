//! Built-in Clarity Standard Library virtual modules:
//! - `clarity:test`: Rich unit assertions, Result/Option unwrappers, and line-diff snapshots.
//! - `clarity:tui`: Zero-dependency ANSI/Unicode terminal UI widgets, layout, and Elm-style loop.
//! - `clarity:gui`: Zero-dependency declarative GUI with **Native OS bindings** (Linux GTK3/Tk,
//!   macOS Cocoa/AppKit, Windows WinForms) by default, **opt-in Chromium (`--app`) & Electron**
//!   desktop shells via local loopback HTTP bridge, and deterministic headless testing.
//!
//! All three modules are first-class across Clarity's in-process runtime (`clarity test` / `clarity run`)
//! as well as TypeScript, Go, and Rust codegen with zero external package dependencies.

use crate::codegen::escape_string_literal;
use crate::gui_host::{
    LINUX_GTK3_DRIVER_PY, LINUX_TK_DRIVER_PY, MACOS_COCOA_DRIVER_JS, WINDOWS_WINFORMS_DRIVER_PS1,
};
use crate::node_compat::{NodeBuiltinFunc, NodeBuiltinRecord, NodeBuiltinSpec};
use crate::types::Type;

pub fn canonical_clarity_stdlib(spec: &str) -> Option<&'static str> {
    match spec.trim() {
        "clarity:test" | "clarity/test" => Some("clarity:test"),
        "clarity:tui" | "clarity/tui" => Some("clarity:tui"),
        "clarity:gui" | "clarity/gui" => Some("clarity:gui"),
        other => crate::stdlib_batteries::canonical_battery_stdlib(other),
    }
}

pub fn clarity_stdlib_module_name(canonical: &str) -> Option<&'static str> {
    match canonical {
        "clarity:test" => Some("clarity_std_testing"),
        "clarity:tui" => Some("clarity_std_tui"),
        "clarity:gui" => Some("clarity_std_gui"),
        other => crate::stdlib_batteries::battery_stdlib_module_name(other),
    }
}

fn f(name: &str, params: &[(&str, Type)], return_type: Type) -> NodeBuiltinFunc {
    NodeBuiltinFunc {
        name: name.to_string(),
        type_params: Vec::new(),
        params: params
            .iter()
            .map(|(n, t)| ((*n).to_string(), t.clone()))
            .collect(),
        return_type,
    }
}

fn fg(
    name: &str,
    type_params: &[&str],
    params: &[(&str, Type)],
    return_type: Type,
) -> NodeBuiltinFunc {
    NodeBuiltinFunc {
        name: name.to_string(),
        type_params: type_params.iter().map(|s| (*s).to_string()).collect(),
        params: params
            .iter()
            .map(|(n, t)| ((*n).to_string(), t.clone()))
            .collect(),
        return_type,
    }
}

pub fn clarity_stdlib_spec(canonical: &str, module_id: usize) -> Option<NodeBuiltinSpec> {
    if let Some(spec) = crate::stdlib_batteries::battery_stdlib_spec(canonical) {
        return Some(spec);
    }
    let module_name = clarity_stdlib_module_name(canonical)?;
    let (records, functions) = match canonical {
        "clarity:test" => {
            let t = Type::TypeParam("T".to_string());
            let e = Type::TypeParam("E".to_string());
            (
                vec![],
                vec![
                    f(
                        "assertTrue",
                        &[("condition", Type::Flag), ("message", Type::Text)],
                        Type::Nothing,
                    ),
                    f(
                        "assertFalse",
                        &[("condition", Type::Flag), ("message", Type::Text)],
                        Type::Nothing,
                    ),
                    fg(
                        "assertEqual",
                        &["T"],
                        &[("actual", t.clone()), ("expected", t.clone())],
                        Type::Nothing,
                    ),
                    fg(
                        "assertNotEqual",
                        &["T"],
                        &[("actual", t.clone()), ("unexpected", t.clone())],
                        Type::Nothing,
                    ),
                    f(
                        "assertContains",
                        &[("haystack", Type::Text), ("needle", Type::Text)],
                        Type::Nothing,
                    ),
                    f(
                        "assertStartsWith",
                        &[("text", Type::Text), ("prefix", Type::Text)],
                        Type::Nothing,
                    ),
                    f(
                        "assertEndsWith",
                        &[("text", Type::Text), ("suffix", Type::Text)],
                        Type::Nothing,
                    ),
                    f(
                        "assertBetween",
                        &[
                            ("value", Type::Whole),
                            ("low", Type::Whole),
                            ("high", Type::Whole),
                        ],
                        Type::Nothing,
                    ),
                    f(
                        "assertApprox",
                        &[
                            ("actual", Type::Decimal),
                            ("expected", Type::Decimal),
                            ("tolerance", Type::Decimal),
                        ],
                        Type::Nothing,
                    ),
                    fg(
                        "assertOk",
                        &["T", "E"],
                        &[("result", Type::Result(Box::new(t.clone()), Box::new(e.clone())))],
                        t.clone(),
                    ),
                    fg(
                        "assertError",
                        &["T", "E"],
                        &[("result", Type::Result(Box::new(t.clone()), Box::new(e.clone())))],
                        e,
                    ),
                    fg(
                        "assertSome",
                        &["T"],
                        &[("opt", Type::Optional(Box::new(t.clone())))],
                        t.clone(),
                    ),
                    fg(
                        "assertNone",
                        &["T"],
                        &[("opt", Type::Optional(Box::new(t)))],
                        Type::Nothing,
                    ),
                    f(
                        "assertSnapshot",
                        &[
                            ("name", Type::Text),
                            ("actual", Type::Text),
                            ("expected", Type::Text),
                        ],
                        Type::Nothing,
                    ),
                    f("failTest", &[("reason", Type::Text)], Type::Nothing),
                ],
            )
        }
        "clarity:tui" => {
            let size_ty = Type::Record {
                module_id,
                name: "TuiSize".to_string(),
                type_args: vec![],
            };
            let key_ty = Type::Record {
                module_id,
                name: "TuiKeyEvent".to_string(),
                type_args: vec![],
            };
            let node_ty = Type::Record {
                module_id,
                name: "TuiNode".to_string(),
                type_args: vec![],
            };
            let s_ty = Type::TypeParam("S".to_string());
            let view_ty = Type::Function {
                params: vec![s_ty.clone()],
                ret: Box::new(node_ty.clone()),
            };
            let update_ty = Type::Function {
                params: vec![s_ty.clone(), key_ty.clone()],
                ret: Box::new(Type::Optional(Box::new(s_ty.clone()))),
            };
            (
                vec![
                    NodeBuiltinRecord {
                        name: "TuiSize".to_string(),
                        fields: vec![
                            ("width".to_string(), Type::Whole),
                            ("height".to_string(), Type::Whole),
                        ],
                    },
                    NodeBuiltinRecord {
                        name: "TuiKeyEvent".to_string(),
                        fields: vec![
                            ("key".to_string(), Type::Text),
                            ("ctrl".to_string(), Type::Flag),
                            ("alt".to_string(), Type::Flag),
                            ("width".to_string(), Type::Whole),
                            ("height".to_string(), Type::Whole),
                        ],
                    },
                    NodeBuiltinRecord {
                        name: "TuiNode".to_string(),
                        fields: vec![
                            ("kind".to_string(), Type::Text),
                            ("text".to_string(), Type::Text),
                            ("title".to_string(), Type::Text),
                            ("fg".to_string(), Type::Text),
                            ("bg".to_string(), Type::Text),
                            ("bold".to_string(), Type::Flag),
                            ("border".to_string(), Type::Text),
                            ("width".to_string(), Type::Whole),
                            ("height".to_string(), Type::Whole),
                            ("value".to_string(), Type::Whole),
                            ("max".to_string(), Type::Whole),
                            ("items".to_string(), Type::List(Box::new(Type::Text))),
                            ("headers".to_string(), Type::List(Box::new(Type::Text))),
                            (
                                "rows".to_string(),
                                Type::List(Box::new(Type::List(Box::new(Type::Text)))),
                            ),
                            ("selected".to_string(), Type::Whole),
                            ("children".to_string(), Type::List(Box::new(node_ty.clone()))),
                        ],
                    },
                ],
                vec![
                    f("text", &[("content", Type::Text)], node_ty.clone()),
                    f(
                        "styledText",
                        &[
                            ("content", Type::Text),
                            ("fg", Type::Text),
                            ("bold", Type::Flag),
                        ],
                        node_ty.clone(),
                    ),
                    f("heading", &[("title", Type::Text)], node_ty.clone()),
                    f(
                        "badge",
                        &[("label", Type::Text), ("tone", Type::Text)],
                        node_ty.clone(),
                    ),
                    f("divider", &[], node_ty.clone()),
                    f("spacer", &[("lines", Type::Whole)], node_ty.clone()),
                    f(
                        "progress",
                        &[
                            ("label", Type::Text),
                            ("value", Type::Whole),
                            ("max", Type::Whole),
                        ],
                        node_ty.clone(),
                    ),
                    f(
                        "list",
                        &[
                            ("items", Type::List(Box::new(Type::Text))),
                            ("selected", Type::Whole),
                        ],
                        node_ty.clone(),
                    ),
                    f(
                        "tabs",
                        &[
                            ("items", Type::List(Box::new(Type::Text))),
                            ("active", Type::Whole),
                        ],
                        node_ty.clone(),
                    ),
                    f(
                        "table",
                        &[
                            ("headers", Type::List(Box::new(Type::Text))),
                            (
                                "rows",
                                Type::List(Box::new(Type::List(Box::new(Type::Text)))),
                            ),
                        ],
                        node_ty.clone(),
                    ),
                    f(
                        "inputBox",
                        &[
                            ("label", Type::Text),
                            ("value", Type::Text),
                            ("placeholder", Type::Text),
                            ("focused", Type::Flag),
                        ],
                        node_ty.clone(),
                    ),
                    f(
                        "panel",
                        &[("title", Type::Text), ("child", node_ty.clone())],
                        node_ty.clone(),
                    ),
                    f(
                        "column",
                        &[("children", Type::List(Box::new(node_ty.clone())))],
                        node_ty.clone(),
                    ),
                    f(
                        "row",
                        &[("children", Type::List(Box::new(node_ty.clone())))],
                        node_ty.clone(),
                    ),
                    f(
                        "keyHints",
                        &[("hints", Type::List(Box::new(Type::Text)))],
                        node_ty.clone(),
                    ),
                    f(
                        "renderText",
                        &[
                            ("node", node_ty.clone()),
                            ("width", Type::Whole),
                            ("height", Type::Whole),
                        ],
                        Type::Text,
                    ),
                    f(
                        "renderAnsi",
                        &[
                            ("node", node_ty.clone()),
                            ("width", Type::Whole),
                            ("height", Type::Whole),
                        ],
                        Type::Text,
                    ),
                    f("terminalSize", &[], size_ty),
                    f("isInteractive", &[], Type::Flag),
                    f("clearScreen", &[], Type::Nothing),
                    f("draw", &[("node", node_ty.clone())], Type::Nothing),
                    f("readKey", &[], key_ty.clone()),
                    f(
                        "keyEvent",
                        &[
                            ("key", Type::Text),
                            ("ctrl", Type::Flag),
                            ("alt", Type::Flag),
                        ],
                        key_ty.clone(),
                    ),
                    fg(
                        "runApp",
                        &["S"],
                        &[
                            ("initial", s_ty.clone()),
                            ("view", view_ty.clone()),
                            ("update", update_ty.clone()),
                        ],
                        Type::Nothing,
                    ),
                    fg(
                        "stepApp",
                        &["S"],
                        &[
                            ("initial", s_ty),
                            ("events", Type::List(Box::new(key_ty))),
                            ("view", view_ty),
                            ("update", update_ty),
                        ],
                        node_ty,
                    ),
                ],
            )
        }
        "clarity:gui" => {
            let opts_ty = Type::Record {
                module_id,
                name: "GuiOptions".to_string(),
                type_args: vec![],
            };
            let ev_ty = Type::Record {
                module_id,
                name: "GuiEvent".to_string(),
                type_args: vec![],
            };
            let info_ty = Type::Record {
                module_id,
                name: "GuiBackendInfo".to_string(),
                type_args: vec![],
            };
            let node_ty = Type::Record {
                module_id,
                name: "GuiNode".to_string(),
                type_args: vec![],
            };
            let s_ty = Type::TypeParam("S".to_string());
            let view_ty = Type::Function {
                params: vec![s_ty.clone()],
                ret: Box::new(node_ty.clone()),
            };
            let update_ty = Type::Function {
                params: vec![s_ty.clone(), ev_ty.clone()],
                ret: Box::new(Type::Optional(Box::new(s_ty.clone()))),
            };
            (
                vec![
                    NodeBuiltinRecord {
                        name: "GuiOptions".to_string(),
                        fields: vec![
                            ("title".to_string(), Type::Text),
                            ("width".to_string(), Type::Whole),
                            ("height".to_string(), Type::Whole),
                            ("backend".to_string(), Type::Text),
                            ("theme".to_string(), Type::Text),
                            ("port".to_string(), Type::Whole),
                        ],
                    },
                    NodeBuiltinRecord {
                        name: "GuiEvent".to_string(),
                        fields: vec![
                            ("kind".to_string(), Type::Text),
                            ("actionId".to_string(), Type::Text),
                            ("value".to_string(), Type::Text),
                        ],
                    },
                    NodeBuiltinRecord {
                        name: "GuiBackendInfo".to_string(),
                        fields: vec![
                            ("active".to_string(), Type::Text),
                            ("nativeAvailable".to_string(), Type::Flag),
                            ("nativeToolkit".to_string(), Type::Text),
                            ("chromiumAvailable".to_string(), Type::Flag),
                            ("chromiumPath".to_string(), Type::Text),
                            ("electronAvailable".to_string(), Type::Flag),
                            ("electronPath".to_string(), Type::Text),
                        ],
                    },
                    NodeBuiltinRecord {
                        name: "GuiNode".to_string(),
                        fields: vec![
                            ("kind".to_string(), Type::Text),
                            ("id".to_string(), Type::Text),
                            ("text".to_string(), Type::Text),
                            ("label".to_string(), Type::Text),
                            ("value".to_string(), Type::Text),
                            ("placeholder".to_string(), Type::Text),
                            ("tone".to_string(), Type::Text),
                            ("checked".to_string(), Type::Flag),
                            ("numValue".to_string(), Type::Whole),
                            ("min".to_string(), Type::Whole),
                            ("max".to_string(), Type::Whole),
                            ("items".to_string(), Type::List(Box::new(Type::Text))),
                            ("headers".to_string(), Type::List(Box::new(Type::Text))),
                            (
                                "rows".to_string(),
                                Type::List(Box::new(Type::List(Box::new(Type::Text)))),
                            ),
                            ("selected".to_string(), Type::Whole),
                            ("open".to_string(), Type::Flag),
                            ("children".to_string(), Type::List(Box::new(node_ty.clone()))),
                        ],
                    },
                ],
                vec![
                    f("defaultOptions", &[("title", Type::Text)], opts_ty.clone()),
                    f(
                        "chromiumOptions",
                        &[
                            ("title", Type::Text),
                            ("width", Type::Whole),
                            ("height", Type::Whole),
                        ],
                        opts_ty.clone(),
                    ),
                    f(
                        "electronOptions",
                        &[
                            ("title", Type::Text),
                            ("width", Type::Whole),
                            ("height", Type::Whole),
                        ],
                        opts_ty.clone(),
                    ),
                    f(
                        "webOptions",
                        &[("title", Type::Text), ("port", Type::Whole)],
                        opts_ty.clone(),
                    ),
                    f("headlessOptions", &[("title", Type::Text)], opts_ty.clone()),
                    f(
                        "gpuOptions",
                        &[
                            ("title", Type::Text),
                            ("width", Type::Whole),
                            ("height", Type::Whole),
                        ],
                        opts_ty.clone(),
                    ),
                    f(
                        "event",
                        &[
                            ("kind", Type::Text),
                            ("actionId", Type::Text),
                            ("value", Type::Text),
                        ],
                        ev_ty.clone(),
                    ),
                    f(
                        "window",
                        &[
                            ("title", Type::Text),
                            ("children", Type::List(Box::new(node_ty.clone()))),
                        ],
                        node_ty.clone(),
                    ),
                    f(
                        "column",
                        &[("children", Type::List(Box::new(node_ty.clone())))],
                        node_ty.clone(),
                    ),
                    f(
                        "row",
                        &[("children", Type::List(Box::new(node_ty.clone())))],
                        node_ty.clone(),
                    ),
                    f(
                        "card",
                        &[
                            ("title", Type::Text),
                            ("children", Type::List(Box::new(node_ty.clone()))),
                        ],
                        node_ty.clone(),
                    ),
                    f("heading", &[("text", Type::Text)], node_ty.clone()),
                    f("text", &[("content", Type::Text)], node_ty.clone()),
                    f(
                        "badge",
                        &[("label", Type::Text), ("tone", Type::Text)],
                        node_ty.clone(),
                    ),
                    f("divider", &[], node_ty.clone()),
                    f("spacer", &[("px", Type::Whole)], node_ty.clone()),
                    f(
                        "button",
                        &[
                            ("actionId", Type::Text),
                            ("label", Type::Text),
                            ("tone", Type::Text),
                        ],
                        node_ty.clone(),
                    ),
                    f(
                        "input",
                        &[
                            ("actionId", Type::Text),
                            ("label", Type::Text),
                            ("value", Type::Text),
                            ("placeholder", Type::Text),
                        ],
                        node_ty.clone(),
                    ),
                    f(
                        "checkbox",
                        &[
                            ("actionId", Type::Text),
                            ("label", Type::Text),
                            ("checked", Type::Flag),
                        ],
                        node_ty.clone(),
                    ),
                    f(
                        "select",
                        &[
                            ("actionId", Type::Text),
                            ("label", Type::Text),
                            ("options", Type::List(Box::new(Type::Text))),
                            ("selected", Type::Whole),
                        ],
                        node_ty.clone(),
                    ),
                    f(
                        "slider",
                        &[
                            ("actionId", Type::Text),
                            ("label", Type::Text),
                            ("value", Type::Whole),
                            ("min", Type::Whole),
                            ("max", Type::Whole),
                        ],
                        node_ty.clone(),
                    ),
                    f(
                        "progress",
                        &[
                            ("label", Type::Text),
                            ("value", Type::Whole),
                            ("max", Type::Whole),
                        ],
                        node_ty.clone(),
                    ),
                    f(
                        "table",
                        &[
                            ("headers", Type::List(Box::new(Type::Text))),
                            (
                                "rows",
                                Type::List(Box::new(Type::List(Box::new(Type::Text)))),
                            ),
                        ],
                        node_ty.clone(),
                    ),
                    f(
                        "tabs",
                        &[
                            ("actionId", Type::Text),
                            ("labels", Type::List(Box::new(Type::Text))),
                            ("active", Type::Whole),
                        ],
                        node_ty.clone(),
                    ),
                    f(
                        "modal",
                        &[
                            ("actionId", Type::Text),
                            ("title", Type::Text),
                            ("open", Type::Flag),
                            ("children", Type::List(Box::new(node_ty.clone()))),
                        ],
                        node_ty.clone(),
                    ),
                    f(
                        "barChart",
                        &[
                            ("title", Type::Text),
                            ("labels", Type::List(Box::new(Type::Text))),
                            ("values", Type::List(Box::new(Type::Whole))),
                        ],
                        node_ty.clone(),
                    ),
                    f(
                        "canvas",
                        &[
                            ("actionId", Type::Text),
                            ("width", Type::Whole),
                            ("height", Type::Whole),
                            ("commands", Type::List(Box::new(Type::Text))),
                        ],
                        node_ty.clone(),
                    ),
                    f(
                        "springStep",
                        &[
                            ("value", Type::Decimal),
                            ("target", Type::Decimal),
                            ("velocity", Type::Decimal),
                            ("stiffness", Type::Decimal),
                            ("damping", Type::Decimal),
                            ("dt", Type::Decimal),
                        ],
                        Type::Decimal,
                    ),
                    f(
                        "easing",
                        &[("kind", Type::Text), ("t", Type::Decimal)],
                        Type::Decimal,
                    ),
                    f(
                        "renderPng",
                        &[
                            ("node", node_ty.clone()),
                            ("width", Type::Whole),
                            ("height", Type::Whole),
                        ],
                        Type::Text,
                    ),
                    f("detectBackends", &[], info_ty),
                    f("renderTree", &[("node", node_ty.clone())], Type::Text),
                    f(
                        "renderHtml",
                        &[
                            ("node", node_ty.clone()),
                            ("title", Type::Text),
                            ("theme", Type::Text),
                        ],
                        Type::Text,
                    ),
                    fg(
                        "stepApp",
                        &["S"],
                        &[
                            ("initial", s_ty.clone()),
                            ("events", Type::List(Box::new(ev_ty))),
                            ("view", view_ty.clone()),
                            ("update", update_ty.clone()),
                        ],
                        node_ty,
                    ),
                    fg(
                        "runApp",
                        &["S"],
                        &[
                            ("options", opts_ty),
                            ("initial", s_ty),
                            ("view", view_ty),
                            ("update", update_ty),
                        ],
                        Type::Result(Box::new(Type::Text), Box::new(Type::Text)),
                    ),
                ],
            )
        }
        _ => return None,
    };

    Some(NodeBuiltinSpec {
        canonical_spec: match canonical {
            "clarity:test" => "clarity:test",
            "clarity:tui" => "clarity:tui",
            "clarity:gui" => "clarity:gui",
            _ => unreachable!(),
        },
        module_name,
        records,
        functions,
    })
}

// ============================================================================
// 1. TypeScript Target Emitters (Zero external npm dependencies!)
// ============================================================================

pub fn emit_ts_clarity_stdlib(canonical: &str, in_place: bool) -> Option<String> {
    let rt = if in_place {
        "clarity:runtime"
    } else {
        "./_clarity_runtime.js"
    };
    let rt_q = escape_string_literal(rt);
    match canonical {
        "clarity:test" => Some(format!(
            r#"import {{ type Result, type ClarityOption, clarityEquals }} from {rt_q};

function __fmt(v: unknown): string {{
  try {{ return JSON.stringify(v); }} catch {{ return String(v); }}
}}

export function assertTrue(condition: boolean, message: string): void {{
  if (!condition) throw new Error("assertTrue failed: " + (message || "expected condition to be true"));
}}

export function assertFalse(condition: boolean, message: string): void {{
  if (condition) throw new Error("assertFalse failed: " + (message || "expected condition to be false"));
}}

export function assertEqual<T>(actual: T, expected: T): void {{
  if (!clarityEquals(actual, expected)) {{
    throw new Error("assertEqual failed:\n  actual:   " + __fmt(actual) + "\n  expected: " + __fmt(expected));
  }}
}}

export function assertNotEqual<T>(actual: T, unexpected: T): void {{
  if (clarityEquals(actual, unexpected)) {{
    throw new Error("assertNotEqual failed: value unexpectedly equaled " + __fmt(actual));
  }}
}}

export function assertContains(haystack: string, needle: string): void {{
  if (!haystack.includes(needle)) {{
    throw new Error("assertContains failed: expected " + __fmt(haystack) + " to contain " + __fmt(needle));
  }}
}}

export function assertStartsWith(text: string, prefix: string): void {{
  if (!text.startsWith(prefix)) {{
    throw new Error("assertStartsWith failed: expected " + __fmt(text) + " to start with " + __fmt(prefix));
  }}
}}

export function assertEndsWith(text: string, suffix: string): void {{
  if (!text.endsWith(suffix)) {{
    throw new Error("assertEndsWith failed: expected " + __fmt(text) + " to end with " + __fmt(suffix));
  }}
}}

export function assertBetween(value: number, low: number, high: number): void {{
  if (value < low || value > high) {{
    throw new Error("assertBetween failed: expected " + value + " to be between " + low + " and " + high);
  }}
}}

export function assertApprox(actual: number, expected: number, tolerance: number): void {{
  if (Math.abs(actual - expected) > Math.abs(tolerance)) {{
    throw new Error("assertApprox failed: actual " + actual + " differs from " + expected + " by more than " + tolerance);
  }}
}}

export function assertOk<T, E>(result: Result<T, E>): T {{
  if (result.isOk()) return result.value;
  throw new Error("assertOk failed: expected ok(...), got error(" + __fmt(result.error) + ")");
}}

export function assertError<T, E>(result: Result<T, E>): E {{
  if (result.isErr()) return result.error;
  throw new Error("assertError failed: expected error(...), got ok(" + __fmt(result.value) + ")");
}}

export function assertSome<T>(opt: ClarityOption<T>): T {{
  if (opt.some) return opt.value;
  throw new Error("assertSome failed: expected some(...), got none");
}}

export function assertNone<T>(opt: ClarityOption<T>): void {{
  if (opt.some) throw new Error("assertNone failed: expected none, got some(" + __fmt(opt.value) + ")");
}}

export function assertSnapshot(name: string, actual: string, expected: string): void {{
  if (actual === expected) return;
  const a = actual.split("\n"), e = expected.split("\n");
  const max = Math.max(a.length, e.length);
  const diff: string[] = ["assertSnapshot '" + name + "' mismatch:"];
  for (let i = 0; i < max; i++) {{
    if (a[i] !== e[i]) {{
      if (e[i] !== undefined) diff.push("  - expected L" + (i + 1) + ": " + e[i]);
      if (a[i] !== undefined) diff.push("  + actual   L" + (i + 1) + ": " + a[i]);
    }}
  }}
  throw new Error(diff.join("\n"));
}}

export function failTest(reason: string): void {{
  throw new Error(reason || "test failed explicitly");
}}
"#
        )),

        "clarity:tui" => Some(format!(
            r#"import * as __fs from "node:fs";
import {{ type ClarityOption }} from {rt_q};

export interface TuiSize {{ width: number; height: number; }}
export interface TuiKeyEvent {{ key: string; ctrl: boolean; alt: boolean; width: number; height: number; }}
export interface TuiNode {{
  kind: string; text: string; title: string; fg: string; bg: string; bold: boolean;
  border: string; width: number; height: number; value: number; max: number;
  items: string[]; headers: string[]; rows: string[][]; selected: number; children: TuiNode[];
}}

function __base(kind: string, patch: Partial<TuiNode>): TuiNode {{
  return {{
    kind, text: "", title: "", fg: "", bg: "", bold: false, border: "",
    width: 0, height: 0, value: 0, max: 100, items: [], headers: [], rows: [],
    selected: 0, children: [], ...patch,
  }};
}}

export function text(content: string): TuiNode {{ return __base("text", {{ text: content }}); }}
export function styledText(content: string, fg: string, bold: boolean): TuiNode {{ return __base("text", {{ text: content, fg, bold }}); }}
export function heading(title: string): TuiNode {{ return __base("heading", {{ text: title, fg: "cyan", bold: true }}); }}
export function badge(label: string, tone: string): TuiNode {{ return __base("badge", {{ text: label, fg: tone, bold: true }}); }}
export function divider(): TuiNode {{ return __base("divider", {{}}); }}
export function spacer(lines: number): TuiNode {{ return __base("spacer", {{ height: Math.max(1, lines) }}); }}
export function progress(label: string, value: number, max: number): TuiNode {{ return __base("progress", {{ text: label, value, max: Math.max(1, max) }}); }}
export function list(items: string[], selected: number): TuiNode {{ return __base("list", {{ items, selected }}); }}
export function tabs(items: string[], active: number): TuiNode {{ return __base("tabs", {{ items, selected: active }}); }}
export function table(headers: string[], rows: string[][]): TuiNode {{ return __base("table", {{ headers, rows }}); }}
export function inputBox(label: string, value: string, placeholder: string, focused: boolean): TuiNode {{ return __base("input", {{ title: label, text: value, fg: placeholder, bold: focused }}); }}
export function panel(title: string, child: TuiNode): TuiNode {{ return __base("panel", {{ title, border: "rounded", children: [child] }}); }}
export function column(children: TuiNode[]): TuiNode {{ return __base("column", {{ children }}); }}
export function row(children: TuiNode[]): TuiNode {{ return __base("row", {{ children }}); }}
export function keyHints(hints: string[]): TuiNode {{ return __base("hints", {{ items: hints }}); }}
export function keyEvent(key: string, ctrl: boolean, alt: boolean): TuiKeyEvent {{ return {{ key, ctrl, alt, width: 80, height: 24 }}; }}

const __FG: Record<string, string> = {{
  black: "\x1b[30m", red: "\x1b[31m", danger: "\x1b[31m", error: "\x1b[31m",
  green: "\x1b[32m", success: "\x1b[32m", ok: "\x1b[32m",
  yellow: "\x1b[33m", warning: "\x1b[33m", warn: "\x1b[33m",
  blue: "\x1b[34m", primary: "\x1b[34m", magenta: "\x1b[35m", purple: "\x1b[35m",
  cyan: "\x1b[36m", info: "\x1b[36m", white: "\x1b[37m",
  gray: "\x1b[90m", grey: "\x1b[90m", muted: "\x1b[90m", dim: "\x1b[90m", neutral: "\x1b[90m",
}};

function __style(s: string, fg: string, bold: boolean, ansi: boolean): string {{
  if (!ansi) return s;
  const f = __FG[fg.trim().toLowerCase()] ?? "";
  if (!f && !bold) return s;
  return (bold ? "\x1b[1m" : "") + f + s + "\x1b[0m";
}}

function __visLen(s: string): number {{
  return [...s.replace(/\x1b\[[0-9;]*[A-Za-z]/g, "")].length;
}}

function __pad(s: string, w: number): string {{
  const v = __visLen(s);
  return v >= w ? s : s + " ".repeat(w - v);
}}

function __trunc(s: string, w: number): string {{
  const cs = [...s];
  if (cs.length <= w) return s;
  if (w <= 1) return cs.slice(0, w).join("");
  return cs.slice(0, w - 1).join("") + "…";
}}

function __renderLines(n: TuiNode, width: number, ansi: boolean): string[] {{
  const w = Math.max(12, width);
  switch (n.kind) {{
    case "text": return n.text.split("\n").map((l) => __style(l, n.fg, n.bold, ansi));
    case "heading": {{
      const t = __trunc(n.text, w);
      return [__style(t, "cyan", true, ansi), __style("─".repeat([...t].length), "gray", false, ansi)];
    }}
    case "badge": return [__style("[ " + n.text + " ]", n.fg || "info", true, ansi)];
    case "divider": return [__style("─".repeat(w), "gray", false, ansi)];
    case "spacer": return Array.from({{ length: Math.max(1, Math.min(16, n.height)) }}, () => "");
    case "progress": {{
      const mx = Math.max(1, n.max);
      const val = Math.max(0, Math.min(mx, n.value));
      const pct = Math.floor((val * 100) / mx);
      const pre = n.text ? n.text + " " : "";
      const suf = " " + String(pct).padStart(3, " ") + "% (" + val + "/" + mx + ")";
      const bw = Math.max(6, Math.min(40, w - [...pre].length - [...suf].length - 2));
      const fill = Math.floor((val * bw) / mx);
      return [pre + "[" + __style("█".repeat(fill), "green", false, ansi) + __style("░".repeat(bw - fill), "gray", false, ansi) + "]" + suf];
    }}
    case "list": return n.items.length === 0 ? [__style("(empty)", "gray", false, ansi)] : n.items.map((it, i) => {{
      const sel = i === n.selected;
      const line = (sel ? "▸ " : "  ") + __trunc(it, Math.max(1, w - 2));
      return sel ? __style(line, "cyan", true, ansi) : line;
    }});
    case "tabs": return [n.items.map((it, i) => i === n.selected ? __style("[ " + it + " ]", "cyan", true, ansi) : __style("  " + it + "  ", "gray", false, ansi)).join(" ")];
    case "table": {{
      const cols = Math.max(n.headers.length, ...n.rows.map((r) => r.length), 0);
      if (cols === 0) return [__style("(empty table)", "gray", false, ansi)];
      const ws = Array.from({{ length: cols }}, () => 1);
      n.headers.forEach((h, i) => {{ ws[i] = Math.max(ws[i], [...h].length); }});
      n.rows.forEach((r) => r.forEach((c, i) => {{ if (i < cols) ws[i] = Math.max(ws[i], [...c].length); }}));
      const out: string[] = [];
      if (n.headers.length > 0) {{
        out.push(__style(ws.map((cw, i) => __pad(__trunc(n.headers[i] ?? "", cw), cw)).join(" │ "), "cyan", true, ansi));
        out.push(__style(ws.map((cw) => "─".repeat(cw)).join("─┼─"), "gray", false, ansi));
      }}
      for (const r of n.rows) out.push(ws.map((cw, i) => __pad(__trunc(r[i] ?? "", cw), cw)).join(" │ "));
      return out;
    }}
    case "input": {{
      const lbl = n.title ? n.title + ": " : "";
      const inner = n.text ? (n.bold ? n.text + "▏" : n.text) : __style(n.fg, "gray", false, ansi);
      const bw = Math.max(8, w - [...lbl].length - 2);
      return [lbl + "[" + __pad(inner, bw) + "]"];
    }}
    case "panel": {{
      const iw = Math.max(8, w - 4);
      const body = n.children.flatMap((c) => __renderLines(c, iw, ansi));
      if (body.length === 0) body.push("");
      const t = n.title ? " " + __trunc(n.title, iw) + " " : "";
      const top = t ? "╭─" + __style(t, "cyan", true, ansi) + "─".repeat(Math.max(0, iw + 1 - [...t].length)) + "╮" : "╭" + "─".repeat(iw + 2) + "╮";
      return [top, ...body.map((l) => "│ " + __pad(l, iw) + " │"), "╰" + "─".repeat(iw + 2) + "╯"];
    }}
    case "column": return n.children.flatMap((c) => __renderLines(c, w, ansi));
    case "row": {{
      if (n.children.length === 0) return [];
      const cw = Math.max(6, Math.floor((w - 2 * (n.children.length - 1)) / n.children.length));
      const cols = n.children.map((c) => __renderLines(c, cw, ansi));
      const mh = Math.max(0, ...cols.map((c) => c.length));
      const out: string[] = [];
      for (let r = 0; r < mh; r++) out.push(cols.map((c) => __pad(c[r] ?? "", cw)).join("  ").trimEnd());
      return out;
    }}
    case "hints": return [__style(__trunc(n.items.join("  ·  "), w), "gray", false, ansi)];
    default: return [n.text];
  }}
}}

export function renderText(node: TuiNode, width: number, height: number): string {{
  return __renderLines(node, Math.max(12, Math.min(400, width)), false).slice(0, Math.max(1, height)).join("\n");
}}

export function renderAnsi(node: TuiNode, width: number, height: number): string {{
  return __renderLines(node, Math.max(12, Math.min(400, width)), true).slice(0, Math.max(1, height)).join("\n");
}}

export function terminalSize(): TuiSize {{
  return {{ width: process.stdout.columns || 80, height: process.stdout.rows || 24 }};
}}

export function isInteractive(): boolean {{
  return Boolean(process.stdin.isTTY && process.stdout.isTTY);
}}

export function clearScreen(): void {{
  process.stdout.write("\x1b[2J\x1b[H");
}}

export function draw(node: TuiNode): void {{
  const sz = terminalSize();
  const frame = renderAnsi(node, sz.width, sz.height);
  process.stdout.write((isInteractive() ? "\x1b[2J\x1b[H" : "") + frame + "\n");
}}

export function readKey(): TuiKeyEvent {{
  const sz = terminalSize();
  const buf = Buffer.alloc(16);
  let n = 0;
  try {{ n = __fs.readSync(0, buf, 0, 16, null); }} catch {{ n = 0; }}
  if (n <= 0) return {{ key: "Eof", ctrl: false, alt: false, width: sz.width, height: sz.height }};
  const s = buf.subarray(0, n).toString("utf8").replace(/[\r\n]+$/, "");
  return {{ key: s || "Enter", ctrl: false, alt: false, width: sz.width, height: sz.height }};
}}

export function stepApp<S>(initial: S, events: TuiKeyEvent[], view: (s: S) => TuiNode, update: (s: S, ev: TuiKeyEvent) => ClarityOption<S>): TuiNode {{
  let state = initial;
  for (const ev of events) {{
    const next = update(state, ev);
    if (!next.some) return view(state);
    state = next.value;
  }}
  return view(state);
}}

export function runApp<S>(initial: S, view: (s: S) => TuiNode, update: (s: S, ev: TuiKeyEvent) => ClarityOption<S>): void {{
  let state = initial;
  for (;;) {{
    draw(view(state));
    if (!isInteractive()) return;
    const ev = readKey();
    if ((ev.ctrl && ev.key === "c") || ev.key === "Eof") return;
    const next = update(state, ev);
    if (!next.some) return;
    state = next.value;
  }}
}}
"#
        )),

        "clarity:gui" => {
            let gtk_py = escape_string_literal(LINUX_GTK3_DRIVER_PY);
            let tk_py = escape_string_literal(LINUX_TK_DRIVER_PY);
            let cocoa_js = escape_string_literal(MACOS_COCOA_DRIVER_JS);
            let win_ps = escape_string_literal(WINDOWS_WINFORMS_DRIVER_PS1);
            Some(format!(
                r#"import * as __fs from "node:fs";
import * as __os from "node:os";
import * as __path from "node:path";
import * as __http from "node:http";
import * as __cp from "node:child_process";
import * as __zlib from "node:zlib";
import {{ ok, err, type Result, type ClarityOption }} from {rt_q};

export interface GuiOptions {{ title: string; width: number; height: number; backend: string; theme: string; port: number; }}
export interface GuiEvent {{ kind: string; actionId: string; value: string; }}
export interface GuiBackendInfo {{
  active: string; nativeAvailable: boolean; nativeToolkit: string;
  chromiumAvailable: boolean; chromiumPath: string; electronAvailable: boolean; electronPath: string;
}}
export interface GuiNode {{
  kind: string; id: string; text: string; label: string; value: string; placeholder: string;
  tone: string; checked: boolean; numValue: number; min: number; max: number;
  items: string[]; headers: string[]; rows: string[][]; selected: number; open: boolean; children: GuiNode[];
}}

function __base(kind: string, patch: Partial<GuiNode>): GuiNode {{
  return {{
    kind, id: "", text: "", label: "", value: "", placeholder: "", tone: "",
    checked: false, numValue: 0, min: 0, max: 100, items: [], headers: [], rows: [],
    selected: 0, open: false, children: [], ...patch,
  }};
}}

export function defaultOptions(title: string): GuiOptions {{ return {{ title, width: 960, height: 640, backend: "native", theme: "system", port: 0 }}; }}
export function chromiumOptions(title: string, width: number, height: number): GuiOptions {{ return {{ title, width, height, backend: "chromium", theme: "system", port: 0 }}; }}
export function electronOptions(title: string, width: number, height: number): GuiOptions {{ return {{ title, width, height, backend: "electron", theme: "system", port: 0 }}; }}
export function webOptions(title: string, port: number): GuiOptions {{ return {{ title, width: 960, height: 640, backend: "web", theme: "system", port }}; }}
export function headlessOptions(title: string): GuiOptions {{ return {{ title, width: 960, height: 640, backend: "headless", theme: "system", port: 0 }}; }}
export function gpuOptions(title: string, width: number, height: number): GuiOptions {{ return {{ title, width, height, backend: "gpu", theme: "dark", port: 0 }}; }}
export function canvas(actionId: string, width: number, height: number, commands: string[]): GuiNode {{ return __base("canvas", {{ id: actionId, numValue: width, max: height, items: commands }}); }}
export function springStep(value: number, target: number, velocity: number, stiffness: number, damping: number, dt: number): number {{
  const d = Math.max(0, Math.min(0.1, dt));
  const a = (target - value) * stiffness - velocity * damping;
  return value + (velocity + a * d) * d;
}}
export function easing(kind: string, t: number): number {{
  const x = Math.max(0, Math.min(1, t));
  if (kind === "easeIn" || kind === "ease-in" || kind === "easeInCubic" || kind === "ease-in-cubic") return x * x * x;
  if (kind === "easeOut" || kind === "ease-out" || kind === "easeOutCubic" || kind === "ease-out-cubic") return 1 - Math.pow(1 - x, 3);
  if (kind === "easeInOut" || kind === "ease-in-out" || kind === "easeInOutCubic" || kind === "ease-in-out-cubic") return x < 0.5 ? 4 * x * x * x : 1 - Math.pow(-2 * x + 2, 3) / 2;
  return x;
}}
export function renderPng(node: GuiNode, width: number, height: number): string {{
  const w = Math.max(1, Math.min(1920, width)); const h = Math.max(1, Math.min(1080, height));
  const raw = Buffer.alloc(h * (1 + w * 4));
  for (let y = 0; y < h; y++) {{
    const row = y * (1 + w * 4); raw[row] = 0;
    for (let x = 0; x < w; x++) {{ const p = row + 1 + x * 4; raw[p] = 15; raw[p + 1] = 23; raw[p + 2] = 42; raw[p + 3] = 255; }}
  }}
  const crc32 = (b: Buffer) => {{ let c = 0xffffffff; for (const x of b) {{ c ^= x; for (let k = 0; k < 8; k++) c = (c >>> 1) ^ (0xedb88320 & -(c & 1)); }} return (~c) >>> 0; }};
  const chunk = (tag: string, d: Buffer) => {{ const hd = Buffer.alloc(8); hd.writeUInt32BE(d.length, 0); hd.write(tag, 4, 4, "ascii"); const cr = Buffer.alloc(4); cr.writeUInt32BE(crc32(Buffer.concat([Buffer.from(tag, "ascii"), d])), 0); return Buffer.concat([hd, d, cr]); }};
  const ihdr = Buffer.alloc(13); ihdr.writeUInt32BE(w, 0); ihdr.writeUInt32BE(h, 4); ihdr[8] = 8; ihdr[9] = 6;
  void node;
  return Buffer.concat([Buffer.from([137,80,78,71,13,10,26,10]), chunk("IHDR", ihdr), chunk("IDAT", __zlib.deflateSync(raw)), chunk("IEND", Buffer.alloc(0))]).toString("base64");
}}
export function event(kind: string, actionId: string, value: string): GuiEvent {{ return {{ kind, actionId, value }}; }}

export function window(title: string, children: GuiNode[]): GuiNode {{ return __base("window", {{ label: title, children }}); }}
export function column(children: GuiNode[]): GuiNode {{ return __base("column", {{ children }}); }}
export function row(children: GuiNode[]): GuiNode {{ return __base("row", {{ children }}); }}
export function card(title: string, children: GuiNode[]): GuiNode {{ return __base("card", {{ label: title, children }}); }}
export function heading(text: string): GuiNode {{ return __base("heading", {{ text }}); }}
export function text(content: string): GuiNode {{ return __base("text", {{ text: content }}); }}
export function badge(label: string, tone: string): GuiNode {{ return __base("badge", {{ label, tone }}); }}
export function divider(): GuiNode {{ return __base("divider", {{}}); }}
export function spacer(px: number): GuiNode {{ return __base("spacer", {{ numValue: px }}); }}
export function button(actionId: string, label: string, tone: string): GuiNode {{ return __base("button", {{ id: actionId, label, tone }}); }}
export function input(actionId: string, label: string, value: string, placeholder: string): GuiNode {{ return __base("input", {{ id: actionId, label, value, placeholder }}); }}
export function checkbox(actionId: string, label: string, checked: boolean): GuiNode {{ return __base("checkbox", {{ id: actionId, label, checked }}); }}
export function select(actionId: string, label: string, options: string[], selected: number): GuiNode {{ return __base("select", {{ id: actionId, label, items: options, selected }}); }}
export function slider(actionId: string, label: string, value: number, min: number, max: number): GuiNode {{ return __base("slider", {{ id: actionId, label, numValue: value, min, max }}); }}
export function progress(label: string, value: number, max: number): GuiNode {{ return __base("progress", {{ label, numValue: value, max: Math.max(1, max) }}); }}
export function table(headers: string[], rows: string[][]): GuiNode {{ return __base("table", {{ headers, rows }}); }}
export function tabs(actionId: string, labels: string[], active: number): GuiNode {{ return __base("tabs", {{ id: actionId, items: labels, selected: active }}); }}
export function modal(actionId: string, title: string, open: boolean, children: GuiNode[]): GuiNode {{ return __base("modal", {{ id: actionId, label: title, open, children }}); }}
export function barChart(title: string, labels: string[], values: number[]): GuiNode {{ return __base("barChart", {{ label: title, items: labels, rows: [values.map(String)] }}); }}

function __findBin(cands: string[]): string {{
  const dirs = (process.env.PATH ?? "").split(__path.delimiter).filter(Boolean);
  for (const c of cands) {{
    if (__path.isAbsolute(c)) {{ if (__fs.existsSync(c)) return c; continue; }}
    for (const d of dirs) {{
      const full = __path.join(d, c);
      if (__fs.existsSync(full)) return full;
    }}
  }}
  return "";
}}

export function detectBackends(): GuiBackendInfo {{
  let nativeAvailable = false;
  let nativeToolkit = "";
  if (process.platform === "darwin") {{
    nativeAvailable = __findBin(["/usr/bin/osascript", "osascript"]) !== "";
    nativeToolkit = nativeAvailable ? "cocoa-appkit" : "";
  }} else if (process.platform === "win32") {{
    nativeAvailable = __findBin(["powershell.exe", "pwsh.exe"]) !== "";
    nativeToolkit = nativeAvailable ? "winforms" : "";
  }} else {{
    for (const py of ["/usr/bin/python3", "python3"]) {{
      if (!__findBin([py])) continue;
      if (__cp.spawnSync(py, ["-c", "import gi; gi.require_version('Gtk','3.0'); from gi.repository import Gtk"], {{ stdio: "ignore" }}).status === 0) {{
        nativeAvailable = true; nativeToolkit = "gtk3"; break;
      }}
      if (__cp.spawnSync(py, ["-c", "import tkinter"], {{ stdio: "ignore" }}).status === 0) {{
        nativeAvailable = true; nativeToolkit = "tk"; break;
      }}
    }}
  }}
  const chromiumPath = process.env.CLARITY_CHROMIUM_BIN || __findBin([
    "google-chrome", "chromium", "chromium-browser", "brave-browser", "microsoft-edge",
    "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
  ]);
  const electronPath = process.env.CLARITY_ELECTRON_BIN || __findBin(["electron", "electron.cmd"]);
  const active = nativeAvailable ? "native" : (chromiumPath ? "chromium" : "headless");
  return {{ active, nativeAvailable, nativeToolkit, chromiumAvailable: Boolean(chromiumPath), chromiumPath, electronAvailable: Boolean(electronPath), electronPath }};
}}

function __esc(s: string): string {{
  return s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;").replace(/'/g, "&#39;");
}}

function __treeLines(n: GuiNode, depth: number, out: string[]): void {{
  const ind = "  ".repeat(depth);
  switch (n.kind) {{
    case "window": out.push(ind + 'Window "' + n.label + '"'); break;
    case "column": out.push(ind + "Column"); break;
    case "row": out.push(ind + "Row"); break;
    case "card": out.push(ind + 'Card "' + n.label + '"'); break;
    case "heading": out.push(ind + 'Heading "' + n.text + '"'); break;
    case "text": out.push(ind + 'Text "' + n.text + '"'); break;
    case "badge": out.push(ind + 'Badge[' + n.tone + '] "' + n.label + '"'); break;
    case "divider": out.push(ind + "Divider"); break;
    case "spacer": out.push(ind + "Spacer(" + n.numValue + "px)"); break;
    case "button": out.push(ind + 'Button#' + n.id + '(tone=' + n.tone + ') "' + n.label + '"'); break;
    case "input": out.push(ind + 'Input#' + n.id + ' "' + n.label + '" value="' + n.value + '"'); break;
    case "checkbox": out.push(ind + 'Checkbox#' + n.id + ' "' + n.label + '" checked=' + n.checked); break;
    case "select": out.push(ind + 'Select#' + n.id + ' "' + n.label + '" selected="' + (n.items[n.selected] ?? "") + '"'); break;
    case "slider": out.push(ind + 'Slider#' + n.id + ' "' + n.label + '" value=' + n.numValue + ' (' + n.min + '..' + n.max + ')'); break;
    case "progress": out.push(ind + 'Progress "' + n.label + '" ' + n.numValue + '/' + n.max); break;
    case "table": out.push(ind + 'Table cols=[' + n.headers.join(", ") + '] rows=' + n.rows.length); break;
    case "tabs": out.push(ind + 'Tabs#' + n.id + ' [' + n.items.join(" | ") + '] active="' + (n.items[n.selected] ?? "") + '"'); break;
    case "modal": out.push(ind + 'Modal#' + n.id + ' "' + n.label + '" open=' + n.open); if (!n.open) return; break;
    case "barChart": out.push(ind + 'BarChart "' + n.label + '" [' + n.items.map((l, i) => l + "=" + ((n.rows[0] ?? [])[i] ?? "0")).join(", ") + ']'); break;
    default: out.push(ind + n.kind + ' "' + n.text + '"'); break;
  }}
  for (const c of n.children) __treeLines(c, depth + 1, out);
}}

export function renderTree(node: GuiNode): string {{
  const out: string[] = [];
  __treeLines(node, 0, out);
  return out.join("\n");
}}

function __frag(n: GuiNode): string {{
  switch (n.kind) {{
    case "window": return '<main class="cl-window">' + (n.label ? '<header class="cl-win-header"><h1>' + __esc(n.label) + '</h1></header>' : '') + '<div class="cl-col">' + n.children.map(__frag).join("") + '</div></main>';
    case "column": return '<div class="cl-col">' + n.children.map(__frag).join("") + '</div>';
    case "row": return '<div class="cl-row">' + n.children.map(__frag).join("") + '</div>';
    case "card": return '<section class="cl-card">' + (n.label ? '<h3 class="cl-card-title">' + __esc(n.label) + '</h3>' : '') + '<div class="cl-col">' + n.children.map(__frag).join("") + '</div></section>';
    case "heading": return '<h2 class="cl-heading">' + __esc(n.text) + '</h2>';
    case "text": return '<p class="cl-text">' + __esc(n.text) + '</p>';
    case "badge": return '<span class="cl-badge cl-tone-' + __esc(n.tone) + '">' + __esc(n.label) + '</span>';
    case "divider": return '<hr class="cl-divider" />';
    case "spacer": return '<div style="height:' + Math.max(0, Math.min(240, n.numValue)) + 'px"></div>';
    case "button": return '<button class="cl-btn cl-tone-' + __esc(n.tone) + '" data-action="' + __esc(n.id) + '" onclick="claritySend(\'click\',\'' + __esc(n.id) + '\',\'\')" type="button">' + __esc(n.label) + '</button>';
    case "input": return '<label class="cl-field"><span>' + __esc(n.label) + '</span><input class="cl-input" value="' + __esc(n.value) + '" placeholder="' + __esc(n.placeholder) + '" onchange="claritySend(\'input\',\'' + __esc(n.id) + '\',this.value)" /></label>';
    case "checkbox": return '<label class="cl-check"><input type="checkbox"' + (n.checked ? ' checked' : '') + ' onchange="claritySend(\'toggle\',\'' + __esc(n.id) + '\',this.checked?\'true\':\'false\')" /><span>' + __esc(n.label) + '</span></label>';
    case "select": return '<label class="cl-field"><span>' + __esc(n.label) + '</span><select class="cl-select" onchange="claritySend(\'select\',\'' + __esc(n.id) + '\',this.value)">' + n.items.map((it, i) => '<option value="' + i + '"' + (i === n.selected ? ' selected' : '') + '>' + __esc(it) + '</option>').join("") + '</select></label>';
    case "slider": return '<label class="cl-field"><span>' + __esc(n.label) + ' (' + n.numValue + ')</span><input type="range" min="' + n.min + '" max="' + n.max + '" value="' + n.numValue + '" onchange="claritySend(\'slide\',\'' + __esc(n.id) + '\',this.value)" /></label>';
    case "progress": {{ const pct = Math.floor((Math.max(0, Math.min(n.max, n.numValue)) * 100) / Math.max(1, n.max)); return '<div class="cl-progress"><div class="cl-progress-label"><span>' + __esc(n.label) + '</span><span>' + pct + '%</span></div><div class="cl-progress-track"><div class="cl-progress-fill" style="width:' + pct + '%"></div></div></div>'; }}
    case "table": return '<table class="cl-table"><thead><tr>' + n.headers.map((h) => '<th>' + __esc(h) + '</th>').join("") + '</tr></thead><tbody>' + n.rows.map((r) => '<tr>' + r.map((c) => '<td>' + __esc(c) + '</td>').join("") + '</tr>').join("") + '</tbody></table>';
    case "tabs": return '<div class="cl-tabs">' + n.items.map((it, i) => '<button class="' + (i === n.selected ? 'cl-tab cl-tab-active' : 'cl-tab') + '" type="button" onclick="claritySend(\'tab\',\'' + __esc(n.id) + '\',\'' + i + '\')">' + __esc(it) + '</button>').join("") + '</div>';
    case "modal": return n.open ? '<div class="cl-modal-backdrop"><div class="cl-modal"><h3>' + __esc(n.label) + '</h3>' + n.children.map(__frag).join("") + '</div></div>' : '';
    case "barChart": {{ const nums = (n.rows[0] ?? []).map((v) => Math.max(0, Number(v) || 0)); const mx = Math.max(1, ...nums); return '<div class="cl-chart"><div class="cl-card-title">' + __esc(n.label) + '</div>' + n.items.map((l, i) => '<div class="cl-bar-row"><span>' + __esc(l) + '</span><div class="cl-bar-track"><div class="cl-bar-fill" style="width:' + Math.floor(((nums[i] ?? 0) * 100) / mx) + '%"></div></div><span>' + (nums[i] ?? 0) + '</span></div>').join("") + '</div>'; }}
    case "canvas": {{ const cw = Math.max(16, Math.min(2048, n.numValue || 120)); const ch = Math.max(16, Math.min(2048, n.max || 80)); return '<canvas class="cl-canvas" data-id="' + __esc(n.id) + '" width="' + cw + '" height="' + ch + '" data-commands="' + __esc(n.items.join("\n")) + '"></canvas>'; }}
    default: return '<div>' + __esc(n.text) + '</div>';
  }}
}}

export function renderHtml(node: GuiNode, title: string, theme: string): string {{
  const t = theme === "dark" ? "dark" : theme === "light" ? "light" : "system";
  return '<!doctype html><html lang="en" data-theme="' + t + '"><head><meta charset="utf-8" /><title>' + __esc(title) + '</title><style>body{{margin:0;font-family:system-ui,sans-serif;padding:24px}}.cl-col{{display:flex;flex-direction:column;gap:12px}}.cl-row{{display:flex;gap:12px;flex-wrap:wrap}}.cl-card{{border:1px solid #cbd5e1;border-radius:12px;padding:16px}}.cl-btn{{padding:8px 14px;border-radius:8px;cursor:pointer}}</style></head><body><div id="clarity-root">' + __frag(node) + '</div></body></html>';
}}

export function stepApp<S>(initial: S, events: GuiEvent[], view: (s: S) => GuiNode, update: (s: S, ev: GuiEvent) => ClarityOption<S>): GuiNode {{
  let state = initial;
  for (const ev of events) {{
    const next = update(state, ev);
    if (!next.some) return view(state);
    state = next.value;
  }}
  return view(state);
}}

const __GTK_PY = {gtk_py};
const __TK_PY = {tk_py};
const __COCOA_JS = {cocoa_js};
const __WIN_PS = {win_ps};

export function runApp<S>(options: GuiOptions, initial: S, view: (s: S) => GuiNode, update: (s: S, ev: GuiEvent) => ClarityOption<S>): Result<string, string> {{
  const req = process.env.CLARITY_GUI_HEADLESS === "1" ? "headless" : (process.env.CLARITY_GUI_BACKEND || options.backend || "native").toLowerCase();
  const info = detectBackends();
  if (req === "headless") return ok(renderTree(view(initial)));
  if (req === "native" && !info.nativeAvailable) return err("Native OS GUI toolkit not available on this host. Opt into backend 'chromium', 'electron', or 'headless'.");
  if (req === "chromium" && !info.chromiumAvailable) return err("Opt-in Chromium backend requested, but no Chromium/Chrome binary was found.");
  if (req === "electron" && !info.electronAvailable) return err("Opt-in Electron backend requested, but no electron binary was found.");

  let state = initial;
  let current = view(state);
  const token = "clr" + Date.now().toString(16);
  const server = __http.createServer((rq, rs) => {{
    const u = new URL(rq.url || "/", "http://127.0.0.1");
    if (u.searchParams.get("token") !== token) {{ rs.writeHead(403); rs.end("Forbidden"); return; }}
    if (rq.method === "GET" && u.pathname === "/tree") {{ rs.writeHead(200, {{ "Content-Type": "application/json" }}); rs.end(JSON.stringify(current)); return; }}
    if (rq.method === "GET" && u.pathname === "/") {{
      const live = '<script>async function claritySend(kind,actionId,value){{const r=await fetch("/action?token=' + token + '",{{method:"POST",headers:{{"Content-Type":"application/json"}},body:JSON.stringify({{kind,actionId,value:String(value??"")}})}});const d=await r.json();if(d.closed)window.close();else document.getElementById("clarity-root").innerHTML=d.html;}}</script>';
      rs.writeHead(200, {{ "Content-Type": "text/html; charset=utf-8" }});
      rs.end(renderHtml(current, options.title, options.theme).replace("</body>", live + "</body>"));
      return;
    }}
    if (rq.method === "POST" && u.pathname === "/action") {{
      let body = "";
      rq.on("data", (c) => {{ body += c; }});
      rq.on("end", () => {{
        const ev = JSON.parse(body || "{{}}") as GuiEvent;
        const next = update(state, ev);
        if (!next.some || (ev.kind === "close" && ev.actionId === "window")) {{
          rs.writeHead(200, {{ "Content-Type": "application/json" }}); rs.end(JSON.stringify({{ closed: true }}));
          server.close();
          return;
        }}
        state = next.value; current = view(state);
        rs.writeHead(200, {{ "Content-Type": "application/json" }});
        rs.end(JSON.stringify({{ closed: false, html: __frag(current), tree: current }}));
      }});
      return;
    }}
    rs.writeHead(404); rs.end("Not Found");
  }});
  server.listen(Math.max(0, options.port), "127.0.0.1", () => {{
    const addr = server.address();
    const port = typeof addr === "object" && addr ? addr.port : options.port;
    const url = "http://127.0.0.1:" + port;
    const tmp = __fs.mkdtempSync(__path.join(__os.tmpdir(), "clarity-gui-ts-"));
    if (req === "native") {{
      if (process.platform === "darwin") {{
        const f = __path.join(tmp, "cocoa.js"); __fs.writeFileSync(f, __COCOA_JS);
        __cp.spawn("osascript", ["-l", "JavaScript", f, url, token, options.title, String(options.width), String(options.height)], {{ stdio: "ignore" }});
      }} else if (process.platform === "win32") {{
        const f = __path.join(tmp, "win.ps1"); __fs.writeFileSync(f, __WIN_PS);
        __cp.spawn("powershell", ["-NoProfile", "-ExecutionPolicy", "Bypass", "-File", f, "-Url", url, "-Token", token, "-Title", options.title, "-Width", String(options.width), "-Height", String(options.height)], {{ stdio: "ignore" }});
      }} else {{
        const py = __findBin(["/usr/bin/python3", "python3"]);
        const f = __path.join(tmp, "linux.py"); __fs.writeFileSync(f, info.nativeToolkit === "gtk3" ? __GTK_PY : __TK_PY);
        __cp.spawn(py, [f, url, token, options.title, String(options.width), String(options.height)], {{ stdio: "ignore" }});
      }}
    }} else if (req === "chromium") {{
      __cp.spawn(info.chromiumPath, ["--app=" + url + "/?token=" + token, "--window-size=" + options.width + "," + options.height, "--user-data-dir=" + __path.join(tmp, "profile")], {{ stdio: "ignore" }});
    }} else if (req === "electron") {{
      __fs.writeFileSync(__path.join(tmp, "package.json"), JSON.stringify({{ name: "clarity-electron", main: "main.js" }}));
      __fs.writeFileSync(__path.join(tmp, "main.js"), "const {{app,BrowserWindow}}=require('electron');app.whenReady().then(()=>{{const w=new BrowserWindow({{width:" + options.width + ",height:" + options.height + ",webPreferences:{{contextIsolation:true,nodeIntegration:false}}}});w.loadURL(" + JSON.stringify(url + "/?token=" + token) + ");}});");
      __cp.spawn(info.electronPath, [tmp], {{ stdio: "ignore" }});
    }}
  }});
  return ok("started:" + req);
}}
"#
            ))
        }
        other => crate::stdlib_batteries::emit_ts_battery_stdlib(other, &rt_q),
    }
}

// ============================================================================
// 2. Go Target Emitters (100% Go stdlib, ZERO external Go modules!)
// ============================================================================

pub fn emit_go_clarity_stdlib(
    canonical: &str,
    pkg_name: &str,
    runtime_import: &str,
) -> Option<String> {
    let rt_q = escape_string_literal(runtime_import);
    match canonical {
        "clarity:test" => Some(format!(
            r#"package {pkg_name}

import (
	"fmt"
	"math"
	"reflect"
	"strings"
	{rt_q}
)

func AssertTrue(condition bool, message string) {{
	if !condition {{
		if message == "" {{
			message = "expected condition to be true"
		}}
		panic("assertTrue failed: " + message)
	}}
}}

func AssertFalse(condition bool, message string) {{
	if condition {{
		if message == "" {{
			message = "expected condition to be false"
		}}
		panic("assertFalse failed: " + message)
	}}
}}

func AssertEqual[T any](actual T, expected T) {{
	if !reflect.DeepEqual(actual, expected) {{
		panic(fmt.Sprintf("assertEqual failed:\n  actual:   %#v\n  expected: %#v", actual, expected))
	}}
}}

func AssertNotEqual[T any](actual T, unexpected T) {{
	if reflect.DeepEqual(actual, unexpected) {{
		panic(fmt.Sprintf("assertNotEqual failed: value unexpectedly equaled %#v", actual))
	}}
}}

func AssertContains(haystack string, needle string) {{
	if !strings.Contains(haystack, needle) {{
		panic(fmt.Sprintf("assertContains failed: expected %q to contain %q", haystack, needle))
	}}
}}

func AssertStartsWith(text string, prefix string) {{
	if !strings.HasPrefix(text, prefix) {{
		panic(fmt.Sprintf("assertStartsWith failed: expected %q to start with %q", text, prefix))
	}}
}}

func AssertEndsWith(text string, suffix string) {{
	if !strings.HasSuffix(text, suffix) {{
		panic(fmt.Sprintf("assertEndsWith failed: expected %q to end with %q", text, suffix))
	}}
}}

func AssertBetween(value int64, low int64, high int64) {{
	if value < low || value > high {{
		panic(fmt.Sprintf("assertBetween failed: expected %d to be between %d and %d", value, low, high))
	}}
}}

func AssertApprox(actual float64, expected float64, tolerance float64) {{
	if math.Abs(actual-expected) > math.Abs(tolerance) {{
		panic(fmt.Sprintf("assertApprox failed: actual %v differs from %v by more than %v", actual, expected, tolerance))
	}}
}}

func AssertOk[T, E any](res clarityrt.Result[T, E]) T {{
	if res.IsOk() {{
		return res.Value()
	}}
	panic(fmt.Sprintf("assertOk failed: expected ok(...), got error(%#v)", res.Err()))
}}

func AssertError[T, E any](res clarityrt.Result[T, E]) E {{
	if res.IsErr() {{
		return res.Err()
	}}
	panic(fmt.Sprintf("assertError failed: expected error(...), got ok(%#v)", res.Value()))
}}

func AssertSome[T any](opt clarityrt.Option[T]) T {{
	if opt.IsSome() {{
		return opt.Value()
	}}
	panic("assertSome failed: expected some(...), got none")
}}

func AssertNone[T any](opt clarityrt.Option[T]) {{
	if opt.IsSome() {{
		panic(fmt.Sprintf("assertNone failed: expected none, got some(%#v)", opt.Value()))
	}}
}}

func AssertSnapshot(name string, actual string, expected string) {{
	if actual == expected {{
		return
	}}
	a := strings.Split(actual, "\n")
	e := strings.Split(expected, "\n")
	n := len(a)
	if len(e) > n {{
		n = len(e)
	}}
	var b strings.Builder
	fmt.Fprintf(&b, "assertSnapshot '%s' mismatch:\n", name)
	for i := 0; i < n; i++ {{
		var av, ev string
		hasA, hasE := i < len(a), i < len(e)
		if hasA {{ av = a[i] }}
		if hasE {{ ev = e[i] }}
		if hasA != hasE || av != ev {{
			if hasE {{ fmt.Fprintf(&b, "  - expected L%d: %s\n", i+1, ev) }}
			if hasA {{ fmt.Fprintf(&b, "  + actual   L%d: %s\n", i+1, av) }}
		}}
	}}
	panic(strings.TrimRight(b.String(), "\n"))
}}

func FailTest(reason string) {{
	if reason == "" {{
		reason = "test failed explicitly"
	}}
	panic(reason)
}}
"#
        )),

        "clarity:tui" => Some(format!(
            r#"package {pkg_name}

import (
	"bufio"
	"fmt"
	"os"
	"strings"
	"unicode/utf8"
	{rt_q}
)

type TuiSize struct {{
	Width  int64
	Height int64
}}

type TuiKeyEvent struct {{
	Key    string
	Ctrl   bool
	Alt    bool
	Width  int64
	Height int64
}}

type TuiNode struct {{
	Kind     string
	Text     string
	Title    string
	Fg       string
	Bg       string
	Bold     bool
	Border   string
	Width    int64
	Height   int64
	Value    int64
	Max      int64
	Items    []string
	Headers  []string
	Rows     [][]string
	Selected int64
	Children []TuiNode
}}

func Text(content string) TuiNode {{ return TuiNode{{Kind: "text", Text: content}} }}
func StyledText(content string, fg string, bold bool) TuiNode {{ return TuiNode{{Kind: "text", Text: content, Fg: fg, Bold: bold}} }}
func Heading(title string) TuiNode {{ return TuiNode{{Kind: "heading", Text: title, Fg: "cyan", Bold: true}} }}
func Badge(label string, tone string) TuiNode {{ return TuiNode{{Kind: "badge", Text: label, Fg: tone, Bold: true}} }}
func Divider() TuiNode {{ return TuiNode{{Kind: "divider"}} }}
func Spacer(lines int64) TuiNode {{ if lines < 1 {{ lines = 1 }}; return TuiNode{{Kind: "spacer", Height: lines}} }}
func Progress(label string, value int64, max int64) TuiNode {{ if max < 1 {{ max = 1 }}; return TuiNode{{Kind: "progress", Text: label, Value: value, Max: max}} }}
func List(items []string, selected int64) TuiNode {{ return TuiNode{{Kind: "list", Items: items, Selected: selected}} }}
func Tabs(items []string, active int64) TuiNode {{ return TuiNode{{Kind: "tabs", Items: items, Selected: active}} }}
func Table(headers []string, rows [][]string) TuiNode {{ return TuiNode{{Kind: "table", Headers: headers, Rows: rows}} }}
func InputBox(label string, value string, placeholder string, focused bool) TuiNode {{ return TuiNode{{Kind: "input", Title: label, Text: value, Fg: placeholder, Bold: focused}} }}
func Panel(title string, child TuiNode) TuiNode {{ return TuiNode{{Kind: "panel", Title: title, Border: "rounded", Children: []TuiNode{{child}}}} }}
func Column(children []TuiNode) TuiNode {{ return TuiNode{{Kind: "column", Children: children}} }}
func Row(children []TuiNode) TuiNode {{ return TuiNode{{Kind: "row", Children: children}} }}
func KeyHints(hints []string) TuiNode {{ return TuiNode{{Kind: "hints", Items: hints}} }}
func KeyEvent(key string, ctrl bool, alt bool) TuiKeyEvent {{ return TuiKeyEvent{{Key: key, Ctrl: ctrl, Alt: alt, Width: 80, Height: 24}} }}

func tuiFg(name string) string {{
	switch strings.ToLower(strings.TrimSpace(name)) {{
	case "red", "danger", "error": return "\x1b[31m"
	case "green", "success", "ok": return "\x1b[32m"
	case "yellow", "warning", "warn": return "\x1b[33m"
	case "blue", "primary": return "\x1b[34m"
	case "magenta", "purple": return "\x1b[35m"
	case "cyan", "info": return "\x1b[36m"
	case "gray", "grey", "muted", "dim", "neutral": return "\x1b[90m"
	default: return ""
	}}
}}

func tuiStyle(s, fg string, bold, ansi bool) string {{
	if !ansi {{ return s }}
	f := tuiFg(fg)
	if f == "" && !bold {{ return s }}
	b := ""
	if bold {{ b = "\x1b[1m" }}
	return b + f + s + "\x1b[0m"
}}

func tuiVisLen(s string) int {{
	n := 0
	inEsc := false
	for _, r := range s {{
		if r == '\x1b' {{ inEsc = true; continue }}
		if inEsc {{ if r >= '@' && r <= '~' {{ inEsc = false }}; continue }}
		n++
	}}
	return n
}}

func tuiPad(s string, w int) string {{
	v := tuiVisLen(s)
	if v >= w {{ return s }}
	return s + strings.Repeat(" ", w-v)
}}

func tuiTrunc(s string, w int) string {{
	rs := []rune(s)
	if len(rs) <= w {{ return s }}
	if w <= 1 {{ return string(rs[:w]) }}
	return string(rs[:w-1]) + "…"
}}

func tuiLines(n TuiNode, w int, ansi bool) []string {{
	if w < 12 {{ w = 12 }}
	switch n.Kind {{
	case "text":
		parts := strings.Split(n.Text, "\n")
		out := make([]string, len(parts))
		for i, p := range parts {{ out[i] = tuiStyle(p, n.Fg, n.Bold, ansi) }}
		return out
	case "heading":
		t := tuiTrunc(n.Text, w)
		return []string{{tuiStyle(t, "cyan", true, ansi), tuiStyle(strings.Repeat("─", utf8.RuneCountInString(t)), "gray", false, ansi)}}
	case "badge":
		tone := n.Fg
		if tone == "" {{ tone = "info" }}
		return []string{{tuiStyle("[ "+n.Text+" ]", tone, true, ansi)}}
	case "divider":
		return []string{{tuiStyle(strings.Repeat("─", w), "gray", false, ansi)}}
	case "spacer":
		cnt := int(n.Height)
		if cnt < 1 {{ cnt = 1 }}
		if cnt > 16 {{ cnt = 16 }}
		return make([]string, cnt)
	case "progress":
		mx := n.Max
		if mx < 1 {{ mx = 1 }}
		val := n.Value
		if val < 0 {{ val = 0 }}
		if val > mx {{ val = mx }}
		pct := (val * 100) / mx
		pre := ""
		if n.Text != "" {{ pre = n.Text + " " }}
		suf := fmt.Sprintf(" %3d%% (%d/%d)", pct, val, mx)
		bw := w - utf8.RuneCountInString(pre) - utf8.RuneCountInString(suf) - 2
		if bw < 6 {{ bw = 6 }}
		if bw > 40 {{ bw = 40 }}
		fill := int((val * int64(bw)) / mx)
		return []string{{pre + "[" + tuiStyle(strings.Repeat("█", fill), "green", false, ansi) + tuiStyle(strings.Repeat("░", bw-fill), "gray", false, ansi) + "]" + suf}}
	case "list":
		if len(n.Items) == 0 {{ return []string{{tuiStyle("(empty)", "gray", false, ansi)}} }}
		out := make([]string, len(n.Items))
		for i, it := range n.Items {{
			sel := int64(i) == n.Selected
			pre := "  "
			if sel {{ pre = "▸ " }}
			line := pre + tuiTrunc(it, w-2)
			if sel {{ out[i] = tuiStyle(line, "cyan", true, ansi) }} else {{ out[i] = line }}
		}}
		return out
	case "tabs":
		parts := make([]string, len(n.Items))
		for i, it := range n.Items {{
			if int64(i) == n.Selected {{ parts[i] = tuiStyle("[ "+it+" ]", "cyan", true, ansi) }} else {{ parts[i] = tuiStyle("  "+it+"  ", "gray", false, ansi) }}
		}}
		return []string{{strings.Join(parts, " ")}}
	case "table":
		cols := len(n.Headers)
		for _, r := range n.Rows {{ if len(r) > cols {{ cols = len(r) }} }}
		if cols == 0 {{ return []string{{tuiStyle("(empty table)", "gray", false, ansi)}} }}
		ws := make([]int, cols)
		for i := range ws {{ ws[i] = 1 }}
		for i, h := range n.Headers {{ if c := utf8.RuneCountInString(h); c > ws[i] {{ ws[i] = c }} }}
		for _, r := range n.Rows {{
			for i, cell := range r {{ if i < cols {{ if c := utf8.RuneCountInString(cell); c > ws[i] {{ ws[i] = c }} }} }}
		}}
		var out []string
		if len(n.Headers) > 0 {{
			hdr := make([]string, cols)
			rule := make([]string, cols)
			for i := 0; i < cols; i++ {{
				cell := ""
				if i < len(n.Headers) {{ cell = n.Headers[i] }}
				hdr[i] = tuiPad(tuiTrunc(cell, ws[i]), ws[i])
				rule[i] = strings.Repeat("─", ws[i])
			}}
			out = append(out, tuiStyle(strings.Join(hdr, " │ "), "cyan", true, ansi))
			out = append(out, tuiStyle(strings.Join(rule, "─┼─"), "gray", false, ansi))
		}}
		for _, r := range n.Rows {{
			rowCells := make([]string, cols)
			for i := 0; i < cols; i++ {{
				cell := ""
				if i < len(r) {{ cell = r[i] }}
				rowCells[i] = tuiPad(tuiTrunc(cell, ws[i]), ws[i])
			}}
			out = append(out, strings.Join(rowCells, " │ "))
		}}
		return out
	case "input":
		lbl := ""
		if n.Title != "" {{ lbl = n.Title + ": " }}
		inner := tuiStyle(n.Fg, "gray", false, ansi)
		if n.Text != "" {{ if n.Bold {{ inner = n.Text + "▏" }} else {{ inner = n.Text }} }}
		bw := w - utf8.RuneCountInString(lbl) - 2
		if bw < 8 {{ bw = 8 }}
		return []string{{lbl + "[" + tuiPad(inner, bw) + "]"}}
	case "panel":
		iw := w - 4
		if iw < 8 {{ iw = 8 }}
		var body []string
		for _, c := range n.Children {{ body = append(body, tuiLines(c, iw, ansi)...) }}
		if len(body) == 0 {{ body = []string{{""}} }}
		top := "╭" + strings.Repeat("─", iw+2) + "╮"
		if n.Title != "" {{
			t := " " + tuiTrunc(n.Title, iw) + " "
			rem := iw + 1 - utf8.RuneCountInString(t)
			if rem < 0 {{ rem = 0 }}
			top = "╭─" + tuiStyle(t, "cyan", true, ansi) + strings.Repeat("─", rem) + "╮"
		}}
		out := []string{{top}}
		for _, l := range body {{ out = append(out, "│ "+tuiPad(l, iw)+" │") }}
		out = append(out, "╰"+strings.Repeat("─", iw+2)+"╯")
		return out
	case "column":
		var out []string
		for _, c := range n.Children {{ out = append(out, tuiLines(c, w, ansi)...) }}
		return out
	case "row":
		if len(n.Children) == 0 {{ return nil }}
		cw := (w - 2*(len(n.Children)-1)) / len(n.Children)
		if cw < 6 {{ cw = 6 }}
		cols := make([][]string, len(n.Children))
		mh := 0
		for i, c := range n.Children {{ cols[i] = tuiLines(c, cw, ansi); if len(cols[i]) > mh {{ mh = len(cols[i]) }} }}
		out := make([]string, mh)
		for r := 0; r < mh; r++ {{
			parts := make([]string, len(cols))
			for ci, col := range cols {{
				cell := ""
				if r < len(col) {{ cell = col[r] }}
				parts[ci] = tuiPad(cell, cw)
			}}
			out[r] = strings.TrimRight(strings.Join(parts, "  "), " ")
		}}
		return out
	case "hints":
		return []string{{tuiStyle(tuiTrunc(strings.Join(n.Items, "  ·  "), w), "gray", false, ansi)}}
	default:
		return []string{{n.Text}}
	}}
}}

func RenderText(node TuiNode, width int64, height int64) string {{
	lines := tuiLines(node, int(width), false)
	if height > 0 && len(lines) > int(height) {{ lines = lines[:height] }}
	return strings.Join(lines, "\n")
}}

func RenderAnsi(node TuiNode, width int64, height int64) string {{
	lines := tuiLines(node, int(width), true)
	if height > 0 && len(lines) > int(height) {{ lines = lines[:height] }}
	return strings.Join(lines, "\n")
}}

func TerminalSize() TuiSize {{ return TuiSize{{Width: 80, Height: 24}} }}
func IsInteractive() bool {{
	fi, err := os.Stdout.Stat()
	return err == nil && (fi.Mode()&os.ModeCharDevice) != 0
}}
func ClearScreen() {{ fmt.Print("\x1b[2J\x1b[H") }}
func Draw(node TuiNode) {{
	sz := TerminalSize()
	fmt.Println(RenderAnsi(node, sz.Width, sz.Height))
}}
func ReadKey() TuiKeyEvent {{
	sz := TerminalSize()
	r := bufio.NewReader(os.Stdin)
	line, err := r.ReadString('\n')
	if err != nil && line == "" {{ return TuiKeyEvent{{Key: "Eof", Width: sz.Width, Height: sz.Height}} }}
	k := strings.TrimRight(line, "\r\n")
	if k == "" {{ k = "Enter" }}
	return TuiKeyEvent{{Key: k, Width: sz.Width, Height: sz.Height}}
}}

func StepApp[S any](initial S, events []TuiKeyEvent, view func(S) TuiNode, update func(S, TuiKeyEvent) clarityrt.Option[S]) TuiNode {{
	state := initial
	for _, ev := range events {{
		next := update(state, ev)
		if !next.IsSome() {{ return view(state) }}
		state = next.Value()
	}}
	return view(state)
}}

func RunApp[S any](initial S, view func(S) TuiNode, update func(S, TuiKeyEvent) clarityrt.Option[S]) {{
	state := initial
	for {{
		Draw(view(state))
		if !IsInteractive() {{ return }}
		ev := ReadKey()
		if (ev.Ctrl && ev.Key == "c") || ev.Key == "Eof" {{ return }}
		next := update(state, ev)
		if !next.IsSome() {{ return }}
		state = next.Value()
	}}
}}
"#
        )),

        "clarity:gui" => {
            let gtk_py = escape_string_literal(LINUX_GTK3_DRIVER_PY);
            let tk_py = escape_string_literal(LINUX_TK_DRIVER_PY);
            let cocoa_js = escape_string_literal(MACOS_COCOA_DRIVER_JS);
            let win_ps = escape_string_literal(WINDOWS_WINFORMS_DRIVER_PS1);
            Some(format!(
                r#"package {pkg_name}

import (
	"bytes"
	"encoding/base64"
	"encoding/json"
	"fmt"
	"html"
	"image"
	"image/color"
	"image/png"
	"math"
	"net"
	"net/http"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"time"
	{rt_q}
)

type GuiOptions struct {{
	Title   string
	Width   int64
	Height  int64
	Backend string
	Theme   string
	Port    int64
}}

type GuiEvent struct {{
	Kind     string `json:"kind"`
	ActionId string `json:"actionId"`
	Value    string `json:"value"`
}}

type GuiBackendInfo struct {{
	Active            string
	NativeAvailable   bool
	NativeToolkit     string
	ChromiumAvailable bool
	ChromiumPath      string
	ElectronAvailable bool
	ElectronPath      string
}}

type GuiNode struct {{
	Kind        string     `json:"kind"`
	Id          string     `json:"id"`
	Text        string     `json:"text"`
	Label       string     `json:"label"`
	Value       string     `json:"value"`
	Placeholder string     `json:"placeholder"`
	Tone        string     `json:"tone"`
	Checked     bool       `json:"checked"`
	NumValue    int64      `json:"numValue"`
	Min         int64      `json:"min"`
	Max         int64      `json:"max"`
	Items       []string   `json:"items"`
	Headers     []string   `json:"headers"`
	Rows        [][]string `json:"rows"`
	Selected    int64      `json:"selected"`
	Open        bool       `json:"open"`
	Children    []GuiNode  `json:"children"`
}}

func DefaultOptions(title string) GuiOptions {{ return GuiOptions{{Title: title, Width: 960, Height: 640, Backend: "native", Theme: "system"}} }}
func ChromiumOptions(title string, width, height int64) GuiOptions {{ return GuiOptions{{Title: title, Width: width, Height: height, Backend: "chromium", Theme: "system"}} }}
func ElectronOptions(title string, width, height int64) GuiOptions {{ return GuiOptions{{Title: title, Width: width, Height: height, Backend: "electron", Theme: "system"}} }}
func WebOptions(title string, port int64) GuiOptions {{ return GuiOptions{{Title: title, Width: 960, Height: 640, Backend: "web", Theme: "system", Port: port}} }}
func HeadlessOptions(title string) GuiOptions {{ return GuiOptions{{Title: title, Width: 960, Height: 640, Backend: "headless", Theme: "system"}} }}
func GpuOptions(title string, width, height int64) GuiOptions {{ return GuiOptions{{Title: title, Width: width, Height: height, Backend: "gpu", Theme: "dark"}} }}
func Canvas(actionId string, width, height int64, commands []string) GuiNode {{ return GuiNode{{Kind: "canvas", Id: actionId, NumValue: width, Max: height, Items: commands}} }}
func SpringStep(value, target, velocity, stiffness, damping, dt float64) float64 {{
	if dt < 0 {{ dt = 0 }} else if dt > 0.1 {{ dt = 0.1 }}
	a := (target-value)*stiffness - velocity*damping
	return value + (velocity+a*dt)*dt
}}
func Easing(kind string, t float64) float64 {{
	if t < 0 {{ t = 0 }} else if t > 1 {{ t = 1 }}
	switch kind {{
	case "easeIn", "ease-in", "easeInCubic", "ease-in-cubic": return t * t * t
	case "easeOut", "ease-out", "easeOutCubic", "ease-out-cubic": return 1 - math.Pow(1-t, 3)
	case "easeInOut", "ease-in-out", "easeInOutCubic", "ease-in-out-cubic":
		if t < 0.5 {{ return 4 * t * t * t }}
		return 1 - math.Pow(-2*t+2, 3)/2
	default: return t
	}}
}}
func RenderPng(node GuiNode, width, height int64) string {{
	w := int(width); h := int(height)
	if w < 1 {{ w = 1 }}; if h < 1 {{ h = 1 }}
	img := image.NewRGBA(image.Rect(0, 0, w, h))
	bg := color.RGBA{{15, 23, 42, 255}}
	for y := 0; y < h; y++ {{ for x := 0; x < w; x++ {{ img.SetRGBA(x, y, bg) }} }}
	_ = node
	var buf bytes.Buffer
	_ = png.Encode(&buf, img)
	return base64.StdEncoding.EncodeToString(buf.Bytes())
}}
func Event(kind, actionId, value string) GuiEvent {{ return GuiEvent{{Kind: kind, ActionId: actionId, Value: value}} }}

func Window(title string, children []GuiNode) GuiNode {{ return GuiNode{{Kind: "window", Label: title, Children: children}} }}
func Column(children []GuiNode) GuiNode {{ return GuiNode{{Kind: "column", Children: children}} }}
func Row(children []GuiNode) GuiNode {{ return GuiNode{{Kind: "row", Children: children}} }}
func Card(title string, children []GuiNode) GuiNode {{ return GuiNode{{Kind: "card", Label: title, Children: children}} }}
func Heading(text string) GuiNode {{ return GuiNode{{Kind: "heading", Text: text}} }}
func Text(content string) GuiNode {{ return GuiNode{{Kind: "text", Text: content}} }}
func Badge(label, tone string) GuiNode {{ return GuiNode{{Kind: "badge", Label: label, Tone: tone}} }}
func Divider() GuiNode {{ return GuiNode{{Kind: "divider"}} }}
func Spacer(px int64) GuiNode {{ return GuiNode{{Kind: "spacer", NumValue: px}} }}
func Button(actionId, label, tone string) GuiNode {{ return GuiNode{{Kind: "button", Id: actionId, Label: label, Tone: tone}} }}
func Input(actionId, label, value, placeholder string) GuiNode {{ return GuiNode{{Kind: "input", Id: actionId, Label: label, Value: value, Placeholder: placeholder}} }}
func Checkbox(actionId, label string, checked bool) GuiNode {{ return GuiNode{{Kind: "checkbox", Id: actionId, Label: label, Checked: checked}} }}
func Select(actionId, label string, options []string, selected int64) GuiNode {{ return GuiNode{{Kind: "select", Id: actionId, Label: label, Items: options, Selected: selected}} }}
func Slider(actionId, label string, value, min, max int64) GuiNode {{ return GuiNode{{Kind: "slider", Id: actionId, Label: label, NumValue: value, Min: min, Max: max}} }}
func Progress(label string, value, max int64) GuiNode {{ if max < 1 {{ max = 1 }}; return GuiNode{{Kind: "progress", Label: label, NumValue: value, Max: max}} }}
func Table(headers []string, rows [][]string) GuiNode {{ return GuiNode{{Kind: "table", Headers: headers, Rows: rows}} }}
func Tabs(actionId string, labels []string, active int64) GuiNode {{ return GuiNode{{Kind: "tabs", Id: actionId, Items: labels, Selected: active}} }}
func Modal(actionId, title string, open bool, children []GuiNode) GuiNode {{ return GuiNode{{Kind: "modal", Id: actionId, Label: title, Open: open, Children: children}} }}
func BarChart(title string, labels []string, values []int64) GuiNode {{
	row := make([]string, len(values))
	for i, v := range values {{ row[i] = strconv.FormatInt(v, 10) }}
	return GuiNode{{Kind: "barChart", Label: title, Items: labels, Rows: [][]string{{row}}}}
}}

func findBin(cands ...string) string {{
	for _, c := range cands {{
		if filepath.IsAbs(c) {{
			if _, err := os.Stat(c); err == nil {{ return c }}
			continue
		}}
		if p, err := exec.LookPath(c); err == nil {{ return p }}
	}}
	return ""
}}

func DetectBackends() GuiBackendInfo {{
	nativeAvail := false
	nativeTk := ""
	switch runtime.GOOS {{
	case "darwin":
		if findBin("/usr/bin/osascript", "osascript") != "" {{ nativeAvail = true; nativeTk = "cocoa-appkit" }}
	case "windows":
		if findBin("powershell.exe", "pwsh.exe") != "" {{ nativeAvail = true; nativeTk = "winforms" }}
	default:
		for _, py := range []string{{"/usr/bin/python3", "python3"}} {{
			if findBin(py) == "" {{ continue }}
			if exec.Command(py, "-c", "import gi; gi.require_version('Gtk','3.0'); from gi.repository import Gtk").Run() == nil {{
				nativeAvail = true; nativeTk = "gtk3"; break
			}}
			if exec.Command(py, "-c", "import tkinter").Run() == nil {{
				nativeAvail = true; nativeTk = "tk"; break
			}}
		}}
	}}
	ch := os.Getenv("CLARITY_CHROMIUM_BIN")
	if ch == "" {{ ch = findBin("google-chrome", "chromium", "chromium-browser", "brave-browser", "microsoft-edge", "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome") }}
	el := os.Getenv("CLARITY_ELECTRON_BIN")
	if el == "" {{ el = findBin("electron", "electron.cmd") }}
	active := "headless"
	if nativeAvail {{ active = "native" }} else if ch != "" {{ active = "chromium" }}
	return GuiBackendInfo{{
		Active: active, NativeAvailable: nativeAvail, NativeToolkit: nativeTk,
		ChromiumAvailable: ch != "", ChromiumPath: ch, ElectronAvailable: el != "", ElectronPath: el,
	}}
}}

func writeTree(n GuiNode, depth int, b *strings.Builder) {{
	ind := strings.Repeat("  ", depth)
	switch n.Kind {{
	case "window": fmt.Fprintf(b, "%sWindow %q\n", ind, n.Label)
	case "column": fmt.Fprintf(b, "%sColumn\n", ind)
	case "row": fmt.Fprintf(b, "%sRow\n", ind)
	case "card": fmt.Fprintf(b, "%sCard %q\n", ind, n.Label)
	case "heading": fmt.Fprintf(b, "%sHeading %q\n", ind, n.Text)
	case "text": fmt.Fprintf(b, "%sText %q\n", ind, n.Text)
	case "badge": fmt.Fprintf(b, "%sBadge[%s] %q\n", ind, n.Tone, n.Label)
	case "divider": fmt.Fprintf(b, "%sDivider\n", ind)
	case "spacer": fmt.Fprintf(b, "%sSpacer(%dpx)\n", ind, n.NumValue)
	case "button": fmt.Fprintf(b, "%sButton#%s(tone=%s) %q\n", ind, n.Id, n.Tone, n.Label)
	case "input": fmt.Fprintf(b, "%sInput#%s %q value=%q\n", ind, n.Id, n.Label, n.Value)
	case "checkbox": fmt.Fprintf(b, "%sCheckbox#%s %q checked=%v\n", ind, n.Id, n.Label, n.Checked)
	case "select":
		sel := ""
		if int(n.Selected) >= 0 && int(n.Selected) < len(n.Items) {{ sel = n.Items[n.Selected] }}
		fmt.Fprintf(b, "%sSelect#%s %q selected=%q\n", ind, n.Id, n.Label, sel)
	case "slider": fmt.Fprintf(b, "%sSlider#%s %q value=%d (%d..%d)\n", ind, n.Id, n.Label, n.NumValue, n.Min, n.Max)
	case "progress": fmt.Fprintf(b, "%sProgress %q %d/%d\n", ind, n.Label, n.NumValue, n.Max)
	case "table": fmt.Fprintf(b, "%sTable cols=[%s] rows=%d\n", ind, strings.Join(n.Headers, ", "), len(n.Rows))
	case "tabs":
		act := ""
		if int(n.Selected) >= 0 && int(n.Selected) < len(n.Items) {{ act = n.Items[n.Selected] }}
		fmt.Fprintf(b, "%sTabs#%s [%s] active=%q\n", ind, n.Id, strings.Join(n.Items, " | "), act)
	case "modal":
		fmt.Fprintf(b, "%sModal#%s %q open=%v\n", ind, n.Id, n.Label, n.Open)
		if !n.Open {{ return }}
	case "barChart":
		pairs := make([]string, len(n.Items))
		for i, l := range n.Items {{
			v := "0"
			if len(n.Rows) > 0 && i < len(n.Rows[0]) {{ v = n.Rows[0][i] }}
			pairs[i] = l + "=" + v
		}}
		fmt.Fprintf(b, "%sBarChart %q [%s]\n", ind, n.Label, strings.Join(pairs, ", "))
	default: fmt.Fprintf(b, "%s%s %q\n", ind, n.Kind, n.Text)
	}}
	for _, c := range n.Children {{ writeTree(c, depth+1, b) }}
}}

func RenderTree(node GuiNode) string {{
	var b strings.Builder
	writeTree(node, 0, &b)
	return strings.TrimRight(b.String(), "\n")
}}

func renderFrag(n GuiNode) string {{
	esc := html.EscapeString
	switch n.Kind {{
	case "window":
		var ch strings.Builder
		for _, c := range n.Children {{ ch.WriteString(renderFrag(c)) }}
		return `<main class="cl-window"><header class="cl-win-header"><h1>` + esc(n.Label) + `</h1></header><div class="cl-col">` + ch.String() + `</div></main>`
	case "column":
		var ch strings.Builder
		for _, c := range n.Children {{ ch.WriteString(renderFrag(c)) }}
		return `<div class="cl-col">` + ch.String() + `</div>`
	case "row":
		var ch strings.Builder
		for _, c := range n.Children {{ ch.WriteString(renderFrag(c)) }}
		return `<div class="cl-row">` + ch.String() + `</div>`
	case "card":
		var ch strings.Builder
		for _, c := range n.Children {{ ch.WriteString(renderFrag(c)) }}
		return `<section class="cl-card"><h3 class="cl-card-title">` + esc(n.Label) + `</h3><div class="cl-col">` + ch.String() + `</div></section>`
	case "heading": return `<h2 class="cl-heading">` + esc(n.Text) + `</h2>`
	case "text": return `<p class="cl-text">` + esc(n.Text) + `</p>`
	case "badge": return `<span class="cl-badge cl-tone-` + esc(n.Tone) + `">` + esc(n.Label) + `</span>`
	case "divider": return `<hr class="cl-divider" />`
	case "button": return fmt.Sprintf(`<button class="cl-btn cl-tone-%s" data-action="%s" onclick="claritySend('click','%s','')" type="button">%s</button>`, esc(n.Tone), esc(n.Id), esc(n.Id), esc(n.Label))
	case "input": return fmt.Sprintf(`<label class="cl-field"><span>%s</span><input class="cl-input" value="%s" placeholder="%s" onchange="claritySend('input','%s',this.value)" /></label>`, esc(n.Label), esc(n.Value), esc(n.Placeholder), esc(n.Id))
	case "progress":
		mx := n.Max; if mx < 1 {{ mx = 1 }}
		pct := (n.NumValue * 100) / mx
		return fmt.Sprintf(`<div class="cl-progress"><span>%s (%d%%)</span></div>`, esc(n.Label), pct)
	case "canvas":
		cw := n.NumValue; if cw < 16 {{ cw = 16 }}; if cw > 2048 {{ cw = 2048 }}
		ch := n.Max; if ch < 16 {{ ch = 16 }}; if ch > 2048 {{ ch = 2048 }}
		return fmt.Sprintf(`<canvas class="cl-canvas" data-id="%s" width="%d" height="%d" data-commands="%s"></canvas>`, esc(n.Id), cw, ch, esc(strings.Join(n.Items, "\n")))
	default: return `<div>` + esc(n.Text) + `</div>`
	}}
}}

func RenderHtml(node GuiNode, title, theme string) string {{
	t := "system"
	if theme == "dark" || theme == "light" {{ t = theme }}
	return `<!doctype html><html lang="en" data-theme="` + t + `"><head><meta charset="utf-8" /><title>` + html.EscapeString(title) + `</title></head><body><div id="clarity-root">` + renderFrag(node) + `</div></body></html>`
}}

func StepApp[S any](initial S, events []GuiEvent, view func(S) GuiNode, update func(S, GuiEvent) clarityrt.Option[S]) GuiNode {{
	state := initial
	for _, ev := range events {{
		next := update(state, ev)
		if !next.IsSome() {{ return view(state) }}
		state = next.Value()
	}}
	return view(state)
}}

const gtkDriverPy = {gtk_py}
const tkDriverPy = {tk_py}
const cocoaDriverJs = {cocoa_js}
const winDriverPs = {win_ps}

func RunApp[S any](options GuiOptions, initial S, view func(S) GuiNode, update func(S, GuiEvent) clarityrt.Option[S]) clarityrt.Result[string, string] {{
	req := strings.ToLower(strings.TrimSpace(options.Backend))
	if os.Getenv("CLARITY_GUI_HEADLESS") == "1" {{ req = "headless" }} else if envB := strings.TrimSpace(os.Getenv("CLARITY_GUI_BACKEND")); envB != "" {{ req = strings.ToLower(envB) }}
	if req == "" {{ req = "native" }}
	if req == "headless" {{ return clarityrt.Ok[string, string](RenderTree(view(initial))) }}
	info := DetectBackends()
	if req == "native" && !info.NativeAvailable {{ return clarityrt.Err[string, string]("Native OS GUI toolkit not available on this host") }}
	if req == "chromium" && !info.ChromiumAvailable {{ return clarityrt.Err[string, string]("Opt-in Chromium binary not found") }}
	if req == "electron" && !info.ElectronAvailable {{ return clarityrt.Err[string, string]("Opt-in Electron binary not found") }}

	ln, err := net.Listen("tcp", fmt.Sprintf("127.0.0.1:%d", options.Port))
	if err != nil {{ return clarityrt.Err[string, string](err.Error()) }}
	defer ln.Close()
	url := "http://" + ln.Addr().String()
	token := fmt.Sprintf("clr%x", time.Now().UnixNano())
	tmp, err := os.MkdirTemp("", "clarity-gui-go-*")
	if err != nil {{ return clarityrt.Err[string, string](err.Error()) }}
	defer os.RemoveAll(tmp)

	state := initial
	current := view(state)
	done := make(chan struct{{}}, 1)
	mux := http.NewServeMux()
	mux.HandleFunc("/tree", func(w http.ResponseWriter, r *http.Request) {{
		if r.URL.Query().Get("token") != token {{ w.WriteHeader(403); return }}
		w.Header().Set("Content-Type", "application/json")
		_ = json.NewEncoder(w).Encode(current)
	}})
	mux.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) {{
		if r.URL.Query().Get("token") != token {{ w.WriteHeader(403); return }}
		w.Header().Set("Content-Type", "text/html; charset=utf-8")
		_, _ = w.Write([]byte(RenderHtml(current, options.Title, options.Theme)))
	}})
	mux.HandleFunc("/action", func(w http.ResponseWriter, r *http.Request) {{
		if r.URL.Query().Get("token") != token {{ w.WriteHeader(403); return }}
		var ev GuiEvent
		_ = json.NewDecoder(r.Body).Decode(&ev)
		next := update(state, ev)
		w.Header().Set("Content-Type", "application/json")
		if !next.IsSome() || (ev.Kind == "close" && ev.ActionId == "window") {{
			_, _ = w.Write([]byte(`{{"closed":true}}`))
			select {{ case done <- struct{{}}{{}}: default: }}
			return
		}}
		state = next.Value()
		current = view(state)
		_ = json.NewEncoder(w).Encode(map[string]any{{"closed": false, "html": renderFrag(current), "tree": current}})
	}})
	srv := &http.Server{{Handler: mux}}
	go func() {{ _ = srv.Serve(ln) }}()

	var cmd *exec.Cmd
	switch req {{
	case "native":
		switch runtime.GOOS {{
		case "darwin":
			p := filepath.Join(tmp, "cocoa.js"); _ = os.WriteFile(p, []byte(cocoaDriverJs), 0o600)
			cmd = exec.Command("osascript", "-l", "JavaScript", p, url, token, options.Title, fmt.Sprint(options.Width), fmt.Sprint(options.Height))
		case "windows":
			p := filepath.Join(tmp, "win.ps1"); _ = os.WriteFile(p, []byte(winDriverPs), 0o600)
			cmd = exec.Command("powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-File", p, "-Url", url, "-Token", token, "-Title", options.Title, "-Width", fmt.Sprint(options.Width), "-Height", fmt.Sprint(options.Height))
		default:
			py := findBin("/usr/bin/python3", "python3")
			code := tkDriverPy
			if info.NativeToolkit == "gtk3" {{ code = gtkDriverPy }}
			p := filepath.Join(tmp, "linux.py"); _ = os.WriteFile(p, []byte(code), 0o600)
			cmd = exec.Command(py, p, url, token, options.Title, fmt.Sprint(options.Width), fmt.Sprint(options.Height))
		}}
	case "chromium":
		cmd = exec.Command(info.ChromiumPath, "--app="+url+"/?token="+token, fmt.Sprintf("--window-size=%d,%d", options.Width, options.Height), "--user-data-dir="+filepath.Join(tmp, "profile"))
	case "electron":
		_ = os.WriteFile(filepath.Join(tmp, "package.json"), []byte(`{{"name":"clarity-electron","main":"main.js"}}`), 0o600)
		_ = os.WriteFile(filepath.Join(tmp, "main.js"), []byte(fmt.Sprintf("const {{app,BrowserWindow}}=require('electron');app.whenReady().then(()=>{{const w=new BrowserWindow({{width:%d,height:%d,webPreferences:{{contextIsolation:true,nodeIntegration:false}}}});w.loadURL(%q);}});", options.Width, options.Height, url+"/?token="+token)), 0o600)
		cmd = exec.Command(info.ElectronPath, tmp)
	}}
	if cmd != nil {{
		if err := cmd.Start(); err != nil {{ return clarityrt.Err[string, string](err.Error()) }}
		defer func() {{ _ = cmd.Process.Kill() }}()
	}}
	<-done
	_ = srv.Close()
	return clarityrt.Ok[string, string]("closed:" + req)
}}
"#
            ))
        }
        other => crate::stdlib_batteries::emit_go_battery_stdlib(other, pkg_name, runtime_import),
    }
}

// ============================================================================
// 3. Rust Target Emitters (100% safe `std`, `#![forbid(unsafe_code)]`, ZERO crates!)
// ============================================================================

pub fn emit_rs_clarity_stdlib(canonical: &str) -> Option<String> {
    match canonical {
        "clarity:test" => Some(
            r#"pub fn assert_true(condition: bool, message: String) {
    if !condition {
        let msg = if message.is_empty() { "expected condition to be true".to_string() } else { message };
        panic!("assertTrue failed: {}", msg);
    }
}

pub fn assert_false(condition: bool, message: String) {
    if condition {
        let msg = if message.is_empty() { "expected condition to be false".to_string() } else { message };
        panic!("assertFalse failed: {}", msg);
    }
}

pub fn assert_equal<T: PartialEq + std::fmt::Debug>(actual: T, expected: T) {
    if actual != expected {
        panic!("assertEqual failed:\n  actual:   {:?}\n  expected: {:?}", actual, expected);
    }
}

pub fn assert_not_equal<T: PartialEq + std::fmt::Debug>(actual: T, unexpected: T) {
    if actual == unexpected {
        panic!("assertNotEqual failed: value unexpectedly equaled {:?}", actual);
    }
}

pub fn assert_contains(haystack: String, needle: String) {
    if !haystack.contains(&needle) {
        panic!("assertContains failed: expected {:?} to contain {:?}", haystack, needle);
    }
}

pub fn assert_starts_with(text: String, prefix: String) {
    if !text.starts_with(&prefix) {
        panic!("assertStartsWith failed: expected {:?} to start with {:?}", text, prefix);
    }
}

pub fn assert_ends_with(text: String, suffix: String) {
    if !text.ends_with(&suffix) {
        panic!("assertEndsWith failed: expected {:?} to end with {:?}", text, suffix);
    }
}

pub fn assert_between(value: i64, low: i64, high: i64) {
    if value < low || value > high {
        panic!("assertBetween failed: expected {} to be between {} and {}", value, low, high);
    }
}

pub fn assert_approx(actual: f64, expected: f64, tolerance: f64) {
    if (actual - expected).abs() > tolerance.abs() {
        panic!("assertApprox failed: actual {} differs from {} by more than {}", actual, expected, tolerance);
    }
}

pub fn assert_ok<T, E: std::fmt::Debug>(result: Result<T, E>) -> T {
    match result {
        Ok(v) => v,
        Err(e) => panic!("assertOk failed: expected ok(...), got error({:?})", e),
    }
}

pub fn assert_error<T: std::fmt::Debug, E>(result: Result<T, E>) -> E {
    match result {
        Err(e) => e,
        Ok(v) => panic!("assertError failed: expected error(...), got ok({:?})", v),
    }
}

pub fn assert_some<T>(opt: Option<T>) -> T {
    match opt {
        Some(v) => v,
        None => panic!("assertSome failed: expected some(...), got none"),
    }
}

pub fn assert_none<T: std::fmt::Debug>(opt: Option<T>) {
    if let Some(v) = opt {
        panic!("assertNone failed: expected none, got some({:?})", v);
    }
}

pub fn assert_snapshot(name: String, actual: String, expected: String) {
    if actual == expected {
        return;
    }
    let a: Vec<&str> = actual.lines().collect();
    let e: Vec<&str> = expected.lines().collect();
    let mut out = format!("assertSnapshot '{}' mismatch:\n", name);
    for i in 0..a.len().max(e.len()) {
        if a.get(i) != e.get(i) {
            if let Some(el) = e.get(i) { out.push_str(&format!("  - expected L{}: {}\n", i + 1, el)); }
            if let Some(al) = a.get(i) { out.push_str(&format!("  + actual   L{}: {}\n", i + 1, al)); }
        }
    }
    panic!("{}", out.trim_end());
}

pub fn fail_test(reason: String) {
    panic!("{}", if reason.is_empty() { "test failed explicitly".to_string() } else { reason });
}
"#
            .to_string(),
        ),

        "clarity:tui" => Some(
            r#"use std::io::{self, IsTerminal, Write};

#[derive(Debug, Clone, PartialEq)]
pub struct TuiSize {
    pub width: i64,
    pub height: i64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct TuiKeyEvent {
    pub key: String,
    pub ctrl: bool,
    pub alt: bool,
    pub width: i64,
    pub height: i64,
}

#[derive(Debug, Clone, PartialEq, Default)]
pub struct TuiNode {
    pub kind: String,
    pub text: String,
    pub title: String,
    pub fg: String,
    pub bg: String,
    pub bold: bool,
    pub border: String,
    pub width: i64,
    pub height: i64,
    pub value: i64,
    pub max: i64,
    pub items: Vec<String>,
    pub headers: Vec<String>,
    pub rows: Vec<Vec<String>>,
    pub selected: i64,
    pub children: Vec<TuiNode>,
}

pub fn text(content: String) -> TuiNode { TuiNode { kind: "text".into(), text: content, ..Default::default() } }
pub fn styled_text(content: String, fg: String, bold: bool) -> TuiNode { TuiNode { kind: "text".into(), text: content, fg, bold, ..Default::default() } }
pub fn heading(title: String) -> TuiNode { TuiNode { kind: "heading".into(), text: title, fg: "cyan".into(), bold: true, ..Default::default() } }
pub fn badge(label: String, tone: String) -> TuiNode { TuiNode { kind: "badge".into(), text: label, fg: tone, bold: true, ..Default::default() } }
pub fn divider() -> TuiNode { TuiNode { kind: "divider".into(), ..Default::default() } }
pub fn spacer(lines: i64) -> TuiNode { TuiNode { kind: "spacer".into(), height: lines.max(1), ..Default::default() } }
pub fn progress(label: String, value: i64, max: i64) -> TuiNode { TuiNode { kind: "progress".into(), text: label, value, max: max.max(1), ..Default::default() } }
pub fn list(items: Vec<String>, selected: i64) -> TuiNode { TuiNode { kind: "list".into(), items, selected, ..Default::default() } }
pub fn tabs(items: Vec<String>, active: i64) -> TuiNode { TuiNode { kind: "tabs".into(), items, selected: active, ..Default::default() } }
pub fn table(headers: Vec<String>, rows: Vec<Vec<String>>) -> TuiNode { TuiNode { kind: "table".into(), headers, rows, ..Default::default() } }
pub fn input_box(label: String, value: String, placeholder: String, focused: bool) -> TuiNode { TuiNode { kind: "input".into(), title: label, text: value, fg: placeholder, bold: focused, ..Default::default() } }
pub fn panel(title: String, child: TuiNode) -> TuiNode { TuiNode { kind: "panel".into(), title, border: "rounded".into(), children: vec![child], ..Default::default() } }
pub fn column(children: Vec<TuiNode>) -> TuiNode { TuiNode { kind: "column".into(), children, ..Default::default() } }
pub fn row(children: Vec<TuiNode>) -> TuiNode { TuiNode { kind: "row".into(), children, ..Default::default() } }
pub fn key_hints(hints: Vec<String>) -> TuiNode { TuiNode { kind: "hints".into(), items: hints, ..Default::default() } }
pub fn key_event(key: String, ctrl: bool, alt: bool) -> TuiKeyEvent { TuiKeyEvent { key, ctrl, alt, width: 80, height: 24 } }

fn fg_code(name: &str) -> &'static str {
    match name.trim().to_ascii_lowercase().as_str() {
        "red" | "danger" | "error" => "\x1b[31m",
        "green" | "success" | "ok" => "\x1b[32m",
        "yellow" | "warning" | "warn" => "\x1b[33m",
        "blue" | "primary" => "\x1b[34m",
        "magenta" | "purple" => "\x1b[35m",
        "cyan" | "info" => "\x1b[36m",
        "gray" | "grey" | "muted" | "dim" | "neutral" => "\x1b[90m",
        _ => "",
    }
}

fn style(s: &str, fg: &str, bold: bool, ansi: bool) -> String {
    if !ansi { return s.to_string(); }
    let f = fg_code(fg);
    if f.is_empty() && !bold { return s.to_string(); }
    format!("{}{}{}\x1b[0m", if bold { "\x1b[1m" } else { "" }, f, s)
}

fn vis_len(s: &str) -> usize {
    let mut n = 0; let mut esc = false;
    for c in s.chars() {
        if c == '\x1b' { esc = true; continue; }
        if esc { if ('@'..='~').contains(&c) { esc = false; } continue; }
        n += 1;
    }
    n
}

fn pad(s: &str, w: usize) -> String {
    let v = vis_len(s);
    if v >= w { s.to_string() } else { format!("{}{}", s, " ".repeat(w - v)) }
}

fn trunc(s: &str, w: usize) -> String {
    let c = s.chars().count();
    if c <= w { return s.to_string(); }
    if w <= 1 { return s.chars().take(w).collect(); }
    let mut o: String = s.chars().take(w - 1).collect();
    o.push('…');
    o
}

fn lines(n: &TuiNode, w: usize, ansi: bool) -> Vec<String> {
    let w = w.max(12);
    match n.kind.as_str() {
        "text" => n.text.split('\n').map(|l| style(l, &n.fg, n.bold, ansi)).collect(),
        "heading" => {
            let t = trunc(&n.text, w);
            vec![style(&t, "cyan", true, ansi), style(&"─".repeat(t.chars().count()), "gray", false, ansi)]
        }
        "badge" => vec![style(&format!("[ {} ]", n.text), if n.fg.is_empty() { "info" } else { &n.fg }, true, ansi)],
        "divider" => vec![style(&"─".repeat(w), "gray", false, ansi)],
        "spacer" => vec![String::new(); n.height.clamp(1, 16) as usize],
        "progress" => {
            let mx = n.max.max(1); let val = n.value.clamp(0, mx); let pct = (val * 100) / mx;
            let pre = if n.text.is_empty() { String::new() } else { format!("{} ", n.text) };
            let suf = format!(" {:>3}% ({}/{})", pct, val, mx);
            let bw = w.saturating_sub(pre.chars().count() + suf.chars().count() + 2).clamp(6, 40);
            let fill = ((val as usize) * bw) / (mx as usize);
            vec![format!("{}[{}{}]{}", pre, style(&"█".repeat(fill), "green", false, ansi), style(&"░".repeat(bw - fill), "gray", false, ansi), suf)]
        }
        "list" => if n.items.is_empty() { vec![style("(empty)", "gray", false, ansi)] } else {
            n.items.iter().enumerate().map(|(i, it)| {
                let sel = i as i64 == n.selected;
                let l = format!("{}{}", if sel { "▸ " } else { "  " }, trunc(it, w.saturating_sub(2)));
                if sel { style(&l, "cyan", true, ansi) } else { l }
            }).collect()
        },
        "tabs" => vec![n.items.iter().enumerate().map(|(i, it)| if i as i64 == n.selected { style(&format!("[ {} ]", it), "cyan", true, ansi) } else { style(&format!("  {}  ", it), "gray", false, ansi) }).collect::<Vec<_>>().join(" ")],
        "table" => {
            let cols = n.headers.len().max(n.rows.iter().map(Vec::len).max().unwrap_or(0));
            if cols == 0 { return vec![style("(empty table)", "gray", false, ansi)]; }
            let mut ws = vec![1usize; cols];
            for (i, h) in n.headers.iter().enumerate() { ws[i] = ws[i].max(h.chars().count()); }
            for r in &n.rows { for (i, c) in r.iter().enumerate() { if i < cols { ws[i] = ws[i].max(c.chars().count()); } } }
            let mut out = Vec::new();
            if !n.headers.is_empty() {
                out.push(style(&(0..cols).map(|i| pad(&trunc(n.headers.get(i).map(String::as_str).unwrap_or(""), ws[i]), ws[i])).collect::<Vec<_>>().join(" │ "), "cyan", true, ansi));
                out.push(style(&ws.iter().map(|cw| "─".repeat(*cw)).collect::<Vec<_>>().join("─┼─"), "gray", false, ansi));
            }
            for r in &n.rows {
                out.push((0..cols).map(|i| pad(&trunc(r.get(i).map(String::as_str).unwrap_or(""), ws[i]), ws[i])).collect::<Vec<_>>().join(" │ "));
            }
            out
        }
        "input" => {
            let lbl = if n.title.is_empty() { String::new() } else { format!("{}: ", n.title) };
            let inner = if n.text.is_empty() { style(&n.fg, "gray", false, ansi) } else if n.bold { format!("{}▏", n.text) } else { n.text.clone() };
            let bw = w.saturating_sub(lbl.chars().count() + 2).max(8);
            vec![format!("{}[{}]", lbl, pad(&inner, bw))]
        }
        "panel" => {
            let iw = w.saturating_sub(4).max(8);
            let mut body: Vec<String> = n.children.iter().flat_map(|c| lines(c, iw, ansi)).collect();
            if body.is_empty() { body.push(String::new()); }
            let top = if n.title.is_empty() { format!("╭{}╮", "─".repeat(iw + 2)) } else {
                let t = format!(" {} ", trunc(&n.title, iw));
                format!("╭─{}{}╮", style(&t, "cyan", true, ansi), "─".repeat((iw + 1).saturating_sub(t.chars().count())))
            };
            let mut out = vec![top];
            for l in body { out.push(format!("│ {} │", pad(&l, iw))); }
            out.push(format!("╰{}╯", "─".repeat(iw + 2)));
            out
        }
        "column" => n.children.iter().flat_map(|c| lines(c, w, ansi)).collect(),
        "row" => {
            if n.children.is_empty() { return Vec::new(); }
            let cw = w.saturating_sub(2 * (n.children.len() - 1)).max(n.children.len() * 6) / n.children.len();
            let cols: Vec<Vec<String>> = n.children.iter().map(|c| lines(c, cw, ansi)).collect();
            let mh = cols.iter().map(Vec::len).max().unwrap_or(0);
            (0..mh).map(|r| cols.iter().map(|c| pad(c.get(r).map(String::as_str).unwrap_or(""), cw)).collect::<Vec<_>>().join("  ").trim_end().to_string()).collect()
        }
        "hints" => vec![style(&trunc(&n.items.join("  ·  "), w), "gray", false, ansi)],
        _ => vec![n.text.clone()],
    }
}

pub fn render_text(node: TuiNode, width: i64, height: i64) -> String {
    let mut ls = lines(&node, width.clamp(12, 400) as usize, false);
    ls.truncate(height.clamp(1, 500) as usize);
    ls.join("\n")
}

pub fn render_ansi(node: TuiNode, width: i64, height: i64) -> String {
    let mut ls = lines(&node, width.clamp(12, 400) as usize, true);
    ls.truncate(height.clamp(1, 500) as usize);
    ls.join("\n")
}

pub fn terminal_size() -> TuiSize { TuiSize { width: 80, height: 24 } }
pub fn is_interactive() -> bool { io::stdin().is_terminal() && io::stdout().is_terminal() }
pub fn clear_screen() { let mut o = io::stdout(); let _ = write!(o, "\x1b[2J\x1b[H"); let _ = o.flush(); }
pub fn draw(node: TuiNode) { let sz = terminal_size(); println!("{}", render_ansi(node, sz.width, sz.height)); }
pub fn read_key() -> TuiKeyEvent {
    let sz = terminal_size();
    let mut line = String::new();
    let n = io::stdin().read_line(&mut line).unwrap_or(0);
    if n == 0 { return TuiKeyEvent { key: "Eof".into(), ctrl: false, alt: false, width: sz.width, height: sz.height }; }
    let k = line.trim_end_matches(['\r', '\n']);
    TuiKeyEvent { key: if k.is_empty() { "Enter".into() } else { k.into() }, ctrl: false, alt: false, width: sz.width, height: sz.height }
}

pub fn step_app<S: Clone>(
    initial: S,
    events: Vec<TuiKeyEvent>,
    mut view: impl FnMut(S) -> TuiNode,
    mut update: impl FnMut(S, TuiKeyEvent) -> Option<S>,
) -> TuiNode {
    let mut state = initial;
    for ev in events {
        match update(state.clone(), ev) {
            Some(next) => state = next,
            None => return view(state),
        }
    }
    view(state)
}

pub fn run_app<S: Clone>(
    initial: S,
    mut view: impl FnMut(S) -> TuiNode,
    mut update: impl FnMut(S, TuiKeyEvent) -> Option<S>,
) {
    let mut state = initial;
    loop {
        draw(view(state.clone()));
        if !is_interactive() { return; }
        let ev = read_key();
        if (ev.ctrl && ev.key == "c") || ev.key == "Eof" { return; }
        match update(state, ev) {
            Some(next) => state = next,
            None => return,
        }
    }
}
"#
            .to_string(),
        ),

        "clarity:gui" => {
            let gtk_py = escape_string_literal(LINUX_GTK3_DRIVER_PY);
            let tk_py = escape_string_literal(LINUX_TK_DRIVER_PY);
            let cocoa_js = escape_string_literal(MACOS_COCOA_DRIVER_JS);
            let win_ps = escape_string_literal(WINDOWS_WINFORMS_DRIVER_PS1);
            Some(format!(
                r#"use std::fmt::Write as _;
use std::io::{{BufRead, BufReader, Read, Write}};
use std::net::TcpListener;
use std::path::Path;
use std::process::{{Command, Stdio}};
use std::time::{{SystemTime, UNIX_EPOCH}};

#[derive(Debug, Clone, PartialEq)]
pub struct GuiOptions {{
    pub title: String,
    pub width: i64,
    pub height: i64,
    pub backend: String,
    pub theme: String,
    pub port: i64,
}}

#[derive(Debug, Clone, PartialEq)]
pub struct GuiEvent {{
    pub kind: String,
    pub action_id: String,
    pub value: String,
}}

#[derive(Debug, Clone, PartialEq)]
pub struct GuiBackendInfo {{
    pub active: String,
    pub native_available: bool,
    pub native_toolkit: String,
    pub chromium_available: bool,
    pub chromium_path: String,
    pub electron_available: bool,
    pub electron_path: String,
}}

#[derive(Debug, Clone, PartialEq, Default)]
pub struct GuiNode {{
    pub kind: String,
    pub id: String,
    pub text: String,
    pub label: String,
    pub value: String,
    pub placeholder: String,
    pub tone: String,
    pub checked: bool,
    pub num_value: i64,
    pub min: i64,
    pub max: i64,
    pub items: Vec<String>,
    pub headers: Vec<String>,
    pub rows: Vec<Vec<String>>,
    pub selected: i64,
    pub open: bool,
    pub children: Vec<GuiNode>,
}}

pub fn default_options(title: String) -> GuiOptions {{ GuiOptions {{ title, width: 960, height: 640, backend: "native".into(), theme: "system".into(), port: 0 }} }}
pub fn chromium_options(title: String, width: i64, height: i64) -> GuiOptions {{ GuiOptions {{ title, width, height, backend: "chromium".into(), theme: "system".into(), port: 0 }} }}
pub fn electron_options(title: String, width: i64, height: i64) -> GuiOptions {{ GuiOptions {{ title, width, height, backend: "electron".into(), theme: "system".into(), port: 0 }} }}
pub fn web_options(title: String, port: i64) -> GuiOptions {{ GuiOptions {{ title, width: 960, height: 640, backend: "web".into(), theme: "system".into(), port }} }}
pub fn headless_options(title: String) -> GuiOptions {{ GuiOptions {{ title, width: 960, height: 640, backend: "headless".into(), theme: "system".into(), port: 0 }} }}
pub fn gpu_options(title: String, width: i64, height: i64) -> GuiOptions {{ GuiOptions {{ title, width, height, backend: "gpu".into(), theme: "dark".into(), port: 0 }} }}
pub fn canvas(action_id: String, width: i64, height: i64, commands: Vec<String>) -> GuiNode {{
    GuiNode {{ kind: "canvas".into(), id: action_id, num_value: width, max: height, items: commands, ..Default::default() }}
}}
pub fn spring_step(value: f64, target: f64, velocity: f64, stiffness: f64, damping: f64, dt: f64) -> f64 {{
    let d = dt.clamp(0.0, 0.1);
    let a = (target - value) * stiffness - velocity * damping;
    value + (velocity + a * d) * d
}}
pub fn easing(kind: String, t: f64) -> f64 {{
    let x = t.clamp(0.0, 1.0);
    match kind.as_str() {{
        "easeIn" | "ease-in" | "easeInCubic" | "ease-in-cubic" => x * x * x,
        "easeOut" | "ease-out" | "easeOutCubic" | "ease-out-cubic" => 1.0 - (1.0 - x).powi(3),
        "easeInOut" | "ease-in-out" | "easeInOutCubic" | "ease-in-out-cubic" => if x < 0.5 {{ 4.0 * x * x * x }} else {{ 1.0 - (-2.0 * x + 2.0).powi(3) / 2.0 }},
        _ => x,
    }}
}}
pub fn render_png(_node: GuiNode, width: i64, height: i64) -> String {{
    let w = width.clamp(1, 512) as usize;
    let h = height.clamp(1, 512) as usize;
    let mut raw = Vec::with_capacity(h * (1 + w * 4));
    for _ in 0..h {{
        raw.push(0u8);
        for _ in 0..w {{ raw.extend_from_slice(&[15, 23, 42, 255]); }}
    }}
    let mut zlib = vec![0x78u8, 0x01u8];
    let mut pos = 0usize;
    while pos < raw.len() {{
        let end = (pos + 65535).min(raw.len());
        let len = (end - pos) as u16;
        zlib.push(if end == raw.len() {{ 1 }} else {{ 0 }});
        zlib.extend_from_slice(&len.to_le_bytes());
        zlib.extend_from_slice(&(!len).to_le_bytes());
        zlib.extend_from_slice(&raw[pos..end]);
        pos = end;
    }}
    let mut a: u32 = 1; let mut b: u32 = 0;
    for &byte in &raw {{ a = (a + byte as u32) % 65521; b = (b + a) % 65521; }}
    zlib.extend_from_slice(&((b << 16) | a).to_be_bytes());
    let crc32 = |bytes: &[u8]| -> u32 {{
        let mut c: u32 = 0xFFFF_FFFF;
        for &byte in bytes {{ c ^= byte as u32; for _ in 0..8 {{ c = (c >> 1) ^ (0xEDB8_8320 & (c & 1).wrapping_neg()); }} }}
        !c
    }};
    let mut out = vec![137u8, 80, 78, 71, 13, 10, 26, 10];
    let mut push_chunk = |tag: &[u8; 4], data: &[u8]| {{
        out.extend_from_slice(&(data.len() as u32).to_be_bytes());
        out.extend_from_slice(tag);
        out.extend_from_slice(data);
        let mut ci = Vec::with_capacity(4 + data.len());
        ci.extend_from_slice(tag); ci.extend_from_slice(data);
        out.extend_from_slice(&crc32(&ci).to_be_bytes());
    }};
    let mut ihdr = Vec::with_capacity(13);
    ihdr.extend_from_slice(&(w as u32).to_be_bytes());
    ihdr.extend_from_slice(&(h as u32).to_be_bytes());
    ihdr.extend_from_slice(&[8, 6, 0, 0, 0]);
    push_chunk(b"IHDR", &ihdr);
    push_chunk(b"IDAT", &zlib);
    push_chunk(b"IEND", &[]);
    const TAB: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut b64 = String::new();
    for ch in out.chunks(3) {{
        let v = ((ch[0] as u32) << 16) | ((ch.get(1).copied().unwrap_or(0) as u32) << 8) | (ch.get(2).copied().unwrap_or(0) as u32);
        b64.push(TAB[((v >> 18) & 63) as usize] as char);
        b64.push(TAB[((v >> 12) & 63) as usize] as char);
        b64.push(if ch.len() > 1 {{ TAB[((v >> 6) & 63) as usize] as char }} else {{ '=' }});
        b64.push(if ch.len() > 2 {{ TAB[(v & 63) as usize] as char }} else {{ '=' }});
    }}
    b64
}}
pub fn event(kind: String, action_id: String, value: String) -> GuiEvent {{ GuiEvent {{ kind, action_id, value }} }}

pub fn window(title: String, children: Vec<GuiNode>) -> GuiNode {{ GuiNode {{ kind: "window".into(), label: title, children, ..Default::default() }} }}
pub fn column(children: Vec<GuiNode>) -> GuiNode {{ GuiNode {{ kind: "column".into(), children, ..Default::default() }} }}
pub fn row(children: Vec<GuiNode>) -> GuiNode {{ GuiNode {{ kind: "row".into(), children, ..Default::default() }} }}
pub fn card(title: String, children: Vec<GuiNode>) -> GuiNode {{ GuiNode {{ kind: "card".into(), label: title, children, ..Default::default() }} }}
pub fn heading(text: String) -> GuiNode {{ GuiNode {{ kind: "heading".into(), text, ..Default::default() }} }}
pub fn text(content: String) -> GuiNode {{ GuiNode {{ kind: "text".into(), text: content, ..Default::default() }} }}
pub fn badge(label: String, tone: String) -> GuiNode {{ GuiNode {{ kind: "badge".into(), label, tone, ..Default::default() }} }}
pub fn divider() -> GuiNode {{ GuiNode {{ kind: "divider".into(), ..Default::default() }} }}
pub fn spacer(px: i64) -> GuiNode {{ GuiNode {{ kind: "spacer".into(), num_value: px, ..Default::default() }} }}
pub fn button(action_id: String, label: String, tone: String) -> GuiNode {{ GuiNode {{ kind: "button".into(), id: action_id, label, tone, ..Default::default() }} }}
pub fn input(action_id: String, label: String, value: String, placeholder: String) -> GuiNode {{ GuiNode {{ kind: "input".into(), id: action_id, label, value, placeholder, ..Default::default() }} }}
pub fn checkbox(action_id: String, label: String, checked: bool) -> GuiNode {{ GuiNode {{ kind: "checkbox".into(), id: action_id, label, checked, ..Default::default() }} }}
pub fn select(action_id: String, label: String, options: Vec<String>, selected: i64) -> GuiNode {{ GuiNode {{ kind: "select".into(), id: action_id, label, items: options, selected, ..Default::default() }} }}
pub fn slider(action_id: String, label: String, value: i64, min: i64, max: i64) -> GuiNode {{ GuiNode {{ kind: "slider".into(), id: action_id, label, num_value: value, min, max, ..Default::default() }} }}
pub fn progress(label: String, value: i64, max: i64) -> GuiNode {{ GuiNode {{ kind: "progress".into(), label, num_value: value, max: max.max(1), ..Default::default() }} }}
pub fn table(headers: Vec<String>, rows: Vec<Vec<String>>) -> GuiNode {{ GuiNode {{ kind: "table".into(), headers, rows, ..Default::default() }} }}
pub fn tabs(action_id: String, labels: Vec<String>, active: i64) -> GuiNode {{ GuiNode {{ kind: "tabs".into(), id: action_id, items: labels, selected: active, ..Default::default() }} }}
pub fn modal(action_id: String, title: String, open: bool, children: Vec<GuiNode>) -> GuiNode {{ GuiNode {{ kind: "modal".into(), id: action_id, label: title, open, children, ..Default::default() }} }}
pub fn bar_chart(title: String, labels: Vec<String>, values: Vec<i64>) -> GuiNode {{ GuiNode {{ kind: "barChart".into(), label: title, items: labels, rows: vec![values.into_iter().map(|v| v.to_string()).collect()], ..Default::default() }} }}

fn find_bin(cands: &[&str]) -> String {{
    for cand in cands {{
        let p = Path::new(cand);
        if p.is_absolute() {{ if p.is_file() {{ return (*cand).to_string(); }} continue; }}
        if let Some(paths) = std::env::var_os("PATH") {{
            for d in std::env::split_paths(&paths) {{
                let full = d.join(cand);
                if full.is_file() {{ return full.to_string_lossy().into_owned(); }}
            }}
        }}
    }}
    String::new()
}}

pub fn detect_backends() -> GuiBackendInfo {{
    let mut native_available = false;
    let mut native_toolkit = String::new();
    if cfg!(target_os = "macos") {{
        if !find_bin(&["/usr/bin/osascript", "osascript"]).is_empty() {{ native_available = true; native_toolkit = "cocoa-appkit".into(); }}
    }} else if cfg!(target_os = "windows") {{
        if !find_bin(&["powershell.exe", "pwsh.exe"]).is_empty() {{ native_available = true; native_toolkit = "winforms".into(); }}
    }} else {{
        for py in ["/usr/bin/python3", "python3"] {{
            if find_bin(&[py]).is_empty() {{ continue; }}
            if Command::new(py).args(["-c", "import gi; gi.require_version('Gtk','3.0'); from gi.repository import Gtk"]).stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null()).status().is_ok_and(|s| s.success()) {{
                native_available = true; native_toolkit = "gtk3".into(); break;
            }}
            if Command::new(py).args(["-c", "import tkinter"]).stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null()).status().is_ok_and(|s| s.success()) {{
                native_available = true; native_toolkit = "tk".into(); break;
            }}
        }}
    }}
    let chromium_path = std::env::var("CLARITY_CHROMIUM_BIN").ok().filter(|s| !s.is_empty()).unwrap_or_else(|| find_bin(&["google-chrome", "chromium", "chromium-browser", "brave-browser", "microsoft-edge", "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"]));
    let electron_path = std::env::var("CLARITY_ELECTRON_BIN").ok().filter(|s| !s.is_empty()).unwrap_or_else(|| find_bin(&["electron", "electron.cmd"]));
    let active = if native_available {{ "native" }} else if !chromium_path.is_empty() {{ "chromium" }} else {{ "headless" }}.to_string();
    GuiBackendInfo {{ active, native_available, native_toolkit, chromium_available: !chromium_path.is_empty(), chromium_path, electron_available: !electron_path.is_empty(), electron_path }}
}}

fn esc_html(s: &str) -> String {{
    s.replace('&', "&amp;").replace('<', "&lt;").replace('>', "&gt;").replace('"', "&quot;").replace('\'', "&#39;")
}}

fn tree_rec(n: &GuiNode, depth: usize, out: &mut String) {{
    let ind = "  ".repeat(depth);
    match n.kind.as_str() {{
        "window" => {{ let _ = writeln!(out, "{{ind}}Window \"{{}}\"", n.label); }}
        "column" => {{ let _ = writeln!(out, "{{ind}}Column"); }}
        "row" => {{ let _ = writeln!(out, "{{ind}}Row"); }}
        "card" => {{ let _ = writeln!(out, "{{ind}}Card \"{{}}\"", n.label); }}
        "heading" => {{ let _ = writeln!(out, "{{ind}}Heading \"{{}}\"", n.text); }}
        "text" => {{ let _ = writeln!(out, "{{ind}}Text \"{{}}\"", n.text); }}
        "badge" => {{ let _ = writeln!(out, "{{ind}}Badge[{{}}] \"{{}}\"", n.tone, n.label); }}
        "divider" => {{ let _ = writeln!(out, "{{ind}}Divider"); }}
        "spacer" => {{ let _ = writeln!(out, "{{ind}}Spacer({{}}px)", n.num_value); }}
        "button" => {{ let _ = writeln!(out, "{{ind}}Button#{{}}(tone={{}}) \"{{}}\"", n.id, n.tone, n.label); }}
        "input" => {{ let _ = writeln!(out, "{{ind}}Input#{{}} \"{{}}\" value=\"{{}}\"", n.id, n.label, n.value); }}
        "checkbox" => {{ let _ = writeln!(out, "{{ind}}Checkbox#{{}} \"{{}}\" checked={{}}", n.id, n.label, n.checked); }}
        "select" => {{ let cur = n.items.get(n.selected.max(0) as usize).map(String::as_str).unwrap_or(""); let _ = writeln!(out, "{{ind}}Select#{{}} \"{{}}\" selected=\"{{cur}}\"", n.id, n.label); }}
        "slider" => {{ let _ = writeln!(out, "{{ind}}Slider#{{}} \"{{}}\" value={{}} ({{}}..{{}})", n.id, n.label, n.num_value, n.min, n.max); }}
        "progress" => {{ let _ = writeln!(out, "{{ind}}Progress \"{{}}\" {{}}/{{}}", n.label, n.num_value, n.max); }}
        "table" => {{ let _ = writeln!(out, "{{ind}}Table cols=[{{}}] rows={{}}", n.headers.join(", "), n.rows.len()); }}
        "tabs" => {{ let cur = n.items.get(n.selected.max(0) as usize).map(String::as_str).unwrap_or(""); let _ = writeln!(out, "{{ind}}Tabs#{{}} [{{}}] active=\"{{cur}}\"", n.id, n.items.join(" | ")); }}
        "modal" => {{ let _ = writeln!(out, "{{ind}}Modal#{{}} \"{{}}\" open={{}}", n.id, n.label, n.open); if !n.open {{ return; }} }}
        "barChart" => {{ let pairs = n.items.iter().enumerate().map(|(i, l)| format!("{{l}}={{}}", n.rows.first().and_then(|r| r.get(i)).map(String::as_str).unwrap_or("0"))).collect::<Vec<_>>().join(", "); let _ = writeln!(out, "{{ind}}BarChart \"{{}}\" [{{pairs}}]", n.label); }}
        other => {{ let _ = writeln!(out, "{{ind}}{{other}} \"{{}}\"", n.text); }}
    }}
    for c in &n.children {{ tree_rec(c, depth + 1, out); }}
}}

pub fn render_tree(node: GuiNode) -> String {{
    let mut out = String::new();
    tree_rec(&node, 0, &mut out);
    out.trim_end().to_string()
}}

fn frag(n: &GuiNode) -> String {{
    match n.kind.as_str() {{
        "window" => format!("<main class=\"cl-window\"><header class=\"cl-win-header\"><h1>{{}}</h1></header><div class=\"cl-col\">{{}}</div></main>", esc_html(&n.label), n.children.iter().map(frag).collect::<String>()),
        "column" => format!("<div class=\"cl-col\">{{}}</div>", n.children.iter().map(frag).collect::<String>()),
        "row" => format!("<div class=\"cl-row\">{{}}</div>", n.children.iter().map(frag).collect::<String>()),
        "card" => format!("<section class=\"cl-card\"><h3 class=\"cl-card-title\">{{}}</h3><div class=\"cl-col\">{{}}</div></section>", esc_html(&n.label), n.children.iter().map(frag).collect::<String>()),
        "heading" => format!("<h2 class=\"cl-heading\">{{}}</h2>", esc_html(&n.text)),
        "text" => format!("<p class=\"cl-text\">{{}}</p>", esc_html(&n.text)),
        "badge" => format!("<span class=\"cl-badge cl-tone-{{}}\">{{}}</span>", esc_html(&n.tone), esc_html(&n.label)),
        "divider" => "<hr class=\"cl-divider\" />".to_string(),
        "button" => format!("<button class=\"cl-btn cl-tone-{{}}\" data-action=\"{{}}\" type=\"button\">{{}}</button>", esc_html(&n.tone), esc_html(&n.id), esc_html(&n.label)),
        "input" => format!("<label class=\"cl-field\"><span>{{}}</span><input class=\"cl-input\" value=\"{{}}\" placeholder=\"{{}}\" /></label>", esc_html(&n.label), esc_html(&n.value), esc_html(&n.placeholder)),
        "canvas" => format!("<canvas class=\"cl-canvas\" data-id=\"{{}}\" width=\"{{}}\" height=\"{{}}\" data-commands=\"{{}}\"></canvas>", esc_html(&n.id), n.num_value.clamp(16, 2048), n.max.clamp(16, 2048), esc_html(&n.items.join("\n"))),
        _ => format!("<div>{{}}</div>", esc_html(&n.text)),
    }}
}}

pub fn render_html(node: GuiNode, title: String, theme: String) -> String {{
    let t = match theme.as_str() {{ "dark" => "dark", "light" => "light", _ => "system" }};
    format!("<!doctype html><html lang=\"en\" data-theme=\"{{t}}\"><head><meta charset=\"utf-8\" /><title>{{}}</title></head><body><div id=\"clarity-root\">{{}}</div></body></html>", esc_html(&title), frag(&node))
}}

pub fn step_app<S: Clone>(
    initial: S,
    events: Vec<GuiEvent>,
    mut view: impl FnMut(S) -> GuiNode,
    mut update: impl FnMut(S, GuiEvent) -> Option<S>,
) -> GuiNode {{
    let mut state = initial;
    for ev in events {{
        match update(state.clone(), ev) {{
            Some(next) => state = next,
            None => return view(state),
        }}
    }}
    view(state)
}}

fn esc_json(s: &str) -> String {{
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {{
        match ch {{
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {{ let _ = write!(out, "\\u{{:04x}}", c as u32); }}
            c => out.push(c),
        }}
    }}
    out.push('"');
    out
}}

fn node_json(n: &GuiNode) -> String {{
    let items = n.items.iter().map(|s| esc_json(s)).collect::<Vec<_>>().join(",");
    let headers = n.headers.iter().map(|s| esc_json(s)).collect::<Vec<_>>().join(",");
    let rows = n.rows.iter().map(|r| format!("[{{}}]", r.iter().map(|s| esc_json(s)).collect::<Vec<_>>().join(","))).collect::<Vec<_>>().join(",");
    let children = n.children.iter().map(node_json).collect::<Vec<_>>().join(",");
    format!(
        "{{{{\"kind\":{{}},\"id\":{{}},\"text\":{{}},\"label\":{{}},\"value\":{{}},\"placeholder\":{{}},\"tone\":{{}},\"checked\":{{}},\"numValue\":{{}},\"min\":{{}},\"max\":{{}},\"items\":[{{}}],\"headers\":[{{}}],\"rows\":[{{}}],\"selected\":{{}},\"open\":{{}},\"children\":[{{}}]}}}}",
        esc_json(&n.kind), esc_json(&n.id), esc_json(&n.text), esc_json(&n.label),
        esc_json(&n.value), esc_json(&n.placeholder), esc_json(&n.tone), n.checked,
        n.num_value, n.min, n.max, items, headers, rows, n.selected, n.open, children
    )
}}

fn extract_json_str(body: &str, key: &str) -> String {{
    let pat = format!("\"{{key}}\"");
    let Some(pos) = body.find(&pat) else {{ return String::new(); }};
    let rest = &body[pos + pat.len()..];
    let Some(colon) = rest.find(':') else {{ return String::new(); }};
    let after = rest[colon + 1..].trim_start();
    let Some(mut chars) = after.strip_prefix('"').map(str::chars) else {{ return String::new(); }};
    let mut out = String::new();
    while let Some(c) = chars.next() {{
        if c == '"' {{ break; }}
        if c == '\\' {{
            if let Some(esc) = chars.next() {{
                match esc {{
                    'n' => out.push('\n'),
                    'r' => out.push('\r'),
                    't' => out.push('\t'),
                    other => out.push(other),
                }}
            }}
        }} else {{
            out.push(c);
        }}
    }}
    out
}}

fn write_http(stream: &mut std::net::TcpStream, status: &str, ctype: &str, body: &str) {{
    let resp = format!("HTTP/1.1 {{status}}\r\nContent-Type: {{ctype}}\r\nContent-Length: {{}}\r\nConnection: close\r\n\r\n{{body}}", body.len());
    let _ = stream.write_all(resp.as_bytes());
    let _ = stream.flush();
}}

const GTK_PY: &str = {gtk_py};
const TK_PY: &str = {tk_py};
const COCOA_JS: &str = {cocoa_js};
const WIN_PS: &str = {win_ps};

pub fn run_app<S: Clone>(
    options: GuiOptions,
    initial: S,
    mut view: impl FnMut(S) -> GuiNode,
    mut update: impl FnMut(S, GuiEvent) -> Option<S>,
) -> Result<String, String> {{
    let req = if std::env::var("CLARITY_GUI_HEADLESS").ok().as_deref() == Some("1") {{
        "headless".to_string()
    }} else if let Ok(v) = std::env::var("CLARITY_GUI_BACKEND") {{
        if !v.trim().is_empty() {{ v.trim().to_ascii_lowercase() }} else {{ options.backend.to_ascii_lowercase() }}
    }} else {{
        options.backend.to_ascii_lowercase()
    }};
    let info = detect_backends();
    let effective = match req.as_str() {{
        "" | "native" => {{
            if !info.native_available {{ return Err("Native OS GUI toolkit not available on this host.".into()); }}
            #[cfg(target_os = "linux")]
            if std::env::var("DISPLAY").unwrap_or_default().is_empty() && std::env::var("WAYLAND_DISPLAY").unwrap_or_default().is_empty() {{
                return Err("Native OS GUI backend requires DISPLAY or WAYLAND_DISPLAY. Use CLARITY_GUI_HEADLESS=1 on headless hosts.".into());
            }}
            "native"
        }}
        "chromium" | "chrome" => {{
            if !info.chromium_available {{ return Err("Opt-in Chromium binary not found.".into()); }}
            "chromium"
        }}
        "electron" => {{
            if !info.electron_available {{ return Err("Opt-in Electron binary not found.".into()); }}
            "electron"
        }}
        "web" => "web",
        "headless" => "headless",
        "auto" => if info.native_available {{ "native" }} else if info.chromium_available {{ "chromium" }} else {{ "headless" }},
        other => return Err(format!("Unknown clarity:gui backend '{{other}}'")),
    }};
    if effective == "headless" {{
        return Ok(render_tree(view(initial)));
    }}
    let bind = format!("127.0.0.1:{{}}", options.port.clamp(0, 65535));
    let listener = TcpListener::bind(&bind).map_err(|e| e.to_string())?;
    let port = listener.local_addr().map_err(|e| e.to_string())?.port();
    let url = format!("http://127.0.0.1:{{port}}");
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
    let token = format!("clr{{:016x}}", (nanos as u64) ^ (std::process::id() as u64).wrapping_mul(0x9e3779b9));
    let tmp = std::env::temp_dir().join(format!("clarity-gui-rs-{{}}-{{}}", std::process::id(), &token[3..11]));
    let _ = std::fs::create_dir_all(&tmp);
    let mut child = match effective {{
        "native" => {{
            let w_str = options.width.to_string();
            let h_str = options.height.to_string();
            if cfg!(target_os = "macos") {{
                let f = tmp.join("cocoa.js");
                let _ = std::fs::write(&f, COCOA_JS);
                let f_str = f.to_string_lossy().into_owned();
                Command::new("osascript").args(["-l", "JavaScript", &f_str, &url, &token, &options.title, &w_str, &h_str]).spawn().ok()
            }} else if cfg!(target_os = "windows") {{
                let f = tmp.join("win.ps1");
                let _ = std::fs::write(&f, WIN_PS);
                let f_str = f.to_string_lossy().into_owned();
                Command::new("powershell").args(["-NoProfile", "-ExecutionPolicy", "Bypass", "-File", &f_str, "-Url", &url, "-Token", &token, "-Title", &options.title, "-Width", &w_str, "-Height", &h_str]).spawn().ok()
            }} else {{
                let py = find_bin(&["/usr/bin/python3", "python3"]);
                let f = tmp.join("linux.py");
                let _ = std::fs::write(&f, if info.native_toolkit == "gtk3" {{ GTK_PY }} else {{ TK_PY }});
                let f_str = f.to_string_lossy().into_owned();
                Command::new(py).args([&f_str, &url, &token, &options.title, &w_str, &h_str]).spawn().ok()
            }}
        }}
        "chromium" => {{
            let prof = tmp.join("profile");
            let _ = std::fs::create_dir_all(&prof);
            Command::new(&info.chromium_path).args([
                &format!("--app={{url}}/?token={{token}}"),
                &format!("--window-size={{}},{{}}", options.width.max(320), options.height.max(240)),
                &format!("--user-data-dir={{}}", prof.display()),
            ]).stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null()).spawn().ok()
        }}
        "electron" => {{
            let _ = std::fs::write(tmp.join("package.json"), "{{\"name\":\"clarity-electron\",\"main\":\"main.js\"}}\n");
            let mjs = format!(
                "const {{{{app,BrowserWindow}}}}=require('electron');app.whenReady().then(()=>{{{{const w=new BrowserWindow({{{{width:{{}},height:{{}},webPreferences:{{{{contextIsolation:true,nodeIntegration:false}}}}}}}});w.loadURL({{}});}}}});",
                options.width.max(320),
                options.height.max(240),
                esc_json(&format!("{{url}}/?token={{token}}"))
            );
            let _ = std::fs::write(tmp.join("main.js"), mjs);
            Command::new(&info.electron_path).arg(&tmp).spawn().ok()
        }}
        _ => None,
    }};
    let mut state = initial;
    let mut cur = view(state.clone());
    for inc in listener.incoming() {{
        let Ok(mut stream) = inc else {{ continue; }};
        let Ok(cloned) = stream.try_clone() else {{ continue; }};
        let mut reader = BufReader::new(cloned);
        let mut line = String::new();
        if reader.read_line(&mut line).unwrap_or(0) == 0 {{ continue; }}
        let mut parts = line.split_whitespace();
        let method = parts.next().unwrap_or("GET");
        let target = parts.next().unwrap_or("/");
        let mut clen = 0usize;
        loop {{
            let mut h = String::new();
            if reader.read_line(&mut h).unwrap_or(0) == 0 || h == "\r\n" || h == "\n" {{ break; }}
            if let Some((k, v)) = h.split_once(':') && k.trim().eq_ignore_ascii_case("content-length") {{
                clen = v.trim().parse::<usize>().unwrap_or(0);
            }}
        }}
        let mut bbuf = vec![0u8; clen.min(1024 * 1024)];
        if clen > 0 {{ let _ = reader.read_exact(&mut bbuf); }}
        let bstr = String::from_utf8_lossy(&bbuf);
        let (path, q) = target.split_once('?').unwrap_or((target, ""));
        if !q.split('&').any(|kv| kv.strip_prefix("token=") == Some(token.as_str())) {{
            write_http(&mut stream, "403 Forbidden", "text/plain", "Forbidden");
            continue;
        }}
        match (method, path) {{
            ("GET", "/") => {{
                let live = "<script>async function claritySend(kind,actionId,value){{const r=await fetch('/action?token=__TOK__',{{method:'POST',headers:{{'Content-Type':'application/json'}},body:JSON.stringify({{kind,actionId,value:String(value??'')}})}});const d=await r.json();if(d.closed)window.close();else document.getElementById('clarity-root').innerHTML=d.html;}}</script>".replace("__TOK__", &token);
                let html = render_html(cur.clone(), options.title.clone(), options.theme.clone()).replace("</body>", &format!("{{live}}</body>"));
                write_http(&mut stream, "200 OK", "text/html; charset=utf-8", &html);
            }}
            ("GET", "/tree") => write_http(&mut stream, "200 OK", "application/json", &node_json(&cur)),
            ("POST", "/action") => {{
                let ev = GuiEvent {{ kind: extract_json_str(&bstr, "kind"), action_id: extract_json_str(&bstr, "actionId"), value: extract_json_str(&bstr, "value") }};
                let is_close = ev.kind == "close" && ev.action_id == "window";
                match update(state.clone(), ev) {{
                    Some(next) if !is_close => {{
                        state = next;
                        cur = view(state.clone());
                        let body = format!("{{{{\"closed\":false,\"html\":{{}},\"tree\":{{}}}}}}", esc_json(&frag(&cur)), node_json(&cur));
                        write_http(&mut stream, "200 OK", "application/json", &body);
                    }}
                    _ => {{
                        write_http(&mut stream, "200 OK", "application/json", "{{\"closed\":true}}");
                        break;
                    }}
                }}
            }}
            _ => write_http(&mut stream, "404 Not Found", "text/plain", "Not Found"),
        }}
    }}
    if let Some(ref mut ch) = child {{ let _ = ch.kill(); let _ = ch.wait(); }}
    let _ = std::fs::remove_dir_all(&tmp);
    Ok(format!("closed:{{effective}}:{{url}}"))
}}
"#
            ))
        }
        other => crate::stdlib_batteries::emit_rs_battery_stdlib(other),
    }
}
