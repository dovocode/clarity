use crate::codegen::{escape_string_literal, to_pascal_case, to_snake_case};
use crate::types::Type;

#[derive(Debug, Clone)]
pub struct NodeBuiltinRecord {
    pub name: String,
    pub fields: Vec<(String, Type)>,
}

#[derive(Debug, Clone)]
pub struct NodeBuiltinFunc {
    pub name: String,
    pub type_params: Vec<String>,
    pub params: Vec<(String, Type)>,
    pub return_type: Type,
}

#[derive(Debug, Clone)]
pub struct NodeBuiltinSpec {
    pub canonical_spec: &'static str,
    pub module_name: &'static str,
    pub records: Vec<NodeBuiltinRecord>,
    pub functions: Vec<NodeBuiltinFunc>,
}

/// Maps any virtual built-in specifier (`"clarity:test"`, `"clarity:tui"`, `"clarity:gui"`,
/// `"node:fs"`, `"fs"`, `"node:path"`, `"node:crypto"`, `"http"`, etc.) to its canonical Clarity
/// virtual module name.
pub fn canonical_node_builtin(spec: &str) -> Option<&'static str> {
    if let Some(c) = crate::stdlib::canonical_clarity_stdlib(spec) {
        return Some(c);
    }
    let trimmed = spec.trim();
    let stripped = trimmed.strip_prefix("node:").unwrap_or(trimmed);
    match stripped {
        "path" | "path/posix" | "path/win32" => Some("node:path"),
        "fs" | "fs/promises" => Some("node:fs"),
        "os" => Some("node:os"),
        "process" => Some("node:process"),
        "crypto" => Some("node:crypto"),
        "url" => Some("node:url"),
        "querystring" => Some("node:querystring"),
        "buffer" => Some("node:buffer"),
        "child_process" => Some("node:child_process"),
        "http" | "https" => Some("node:http"),
        "net" => Some("node:net"),
        "dns" | "dns/promises" => Some("node:dns"),
        "timers" | "timers/promises" => Some("node:timers"),
        "util" => Some("node:util"),
        "assert" | "assert/strict" => Some("node:assert"),
        _ => None,
    }
}

pub fn node_builtin_module_name(canonical: &str) -> Option<&'static str> {
    if let Some(name) = crate::stdlib::clarity_stdlib_module_name(canonical) {
        return Some(name);
    }
    match canonical {
        "node:path" => Some("clarity_node_path"),
        "node:fs" => Some("clarity_node_fs"),
        "node:os" => Some("clarity_node_os"),
        "node:process" => Some("clarity_node_process"),
        "node:crypto" => Some("clarity_node_crypto"),
        "node:url" => Some("clarity_node_url"),
        "node:querystring" => Some("clarity_node_querystring"),
        "node:buffer" => Some("clarity_node_buffer"),
        "node:child_process" => Some("clarity_node_child_process"),
        "node:http" => Some("clarity_node_http"),
        "node:net" => Some("clarity_node_net"),
        "node:dns" => Some("clarity_node_dns"),
        "node:timers" => Some("clarity_node_timers"),
        "node:util" => Some("clarity_node_util"),
        "node:assert" => Some("clarity_node_assert"),
        _ => None,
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

/// Returns the typed Clarity module signature (records + functions) for a canonical `node:*` builtin.
/// `module_id` is embedded in any returned `Type::Record` references so Clarity type-checking and
/// codegen resolve cross-module record types natively across TS, Go, and Rust.
pub fn node_builtin_spec(canonical: &str, module_id: usize) -> Option<NodeBuiltinSpec> {
    if let Some(spec) = crate::stdlib::clarity_stdlib_spec(canonical, module_id) {
        return Some(spec);
    }
    let module_name = node_builtin_module_name(canonical)?;
    let (records, functions) = match canonical {
        "node:path" => (
            vec![],
            vec![
                f("join", &[("a", Type::Text), ("b", Type::Text)], Type::Text),
                f("resolve", &[("a", Type::Text), ("b", Type::Text)], Type::Text),
                f("basename", &[("p", Type::Text)], Type::Text),
                f("dirname", &[("p", Type::Text)], Type::Text),
                f("extname", &[("p", Type::Text)], Type::Text),
                f("normalize", &[("p", Type::Text)], Type::Text),
                f("isAbsolute", &[("p", Type::Text)], Type::Flag),
                f("relative", &[("from", Type::Text), ("to", Type::Text)], Type::Text),
                f("sep", &[], Type::Text),
                f("delimiter", &[], Type::Text),
            ],
        ),
        "node:fs" => {
            let stat_ty = Type::Record {
                module_id,
                name: "FileStat".to_string(),
                type_args: vec![],
            };
            (
                vec![NodeBuiltinRecord {
                    name: "FileStat".to_string(),
                    fields: vec![
                        ("size".to_string(), Type::Whole),
                        ("isFile".to_string(), Type::Flag),
                        ("isDirectory".to_string(), Type::Flag),
                    ],
                }],
                vec![
                    f("readFileSync", &[("path", Type::Text)], Type::Text),
                    f("readFile", &[("path", Type::Text)], Type::Text),
                    f(
                        "readFileResult",
                        &[("path", Type::Text)],
                        Type::Result(Box::new(Type::Text), Box::new(Type::Text)),
                    ),
                    f(
                        "writeFileSync",
                        &[("path", Type::Text), ("content", Type::Text)],
                        Type::Nothing,
                    ),
                    f(
                        "writeFile",
                        &[("path", Type::Text), ("content", Type::Text)],
                        Type::Nothing,
                    ),
                    f(
                        "appendFileSync",
                        &[("path", Type::Text), ("content", Type::Text)],
                        Type::Nothing,
                    ),
                    f(
                        "appendFile",
                        &[("path", Type::Text), ("content", Type::Text)],
                        Type::Nothing,
                    ),
                    f("existsSync", &[("path", Type::Text)], Type::Flag),
                    f("exists", &[("path", Type::Text)], Type::Flag),
                    f("mkdirSync", &[("path", Type::Text)], Type::Nothing),
                    f("mkdir", &[("path", Type::Text)], Type::Nothing),
                    f("rmSync", &[("path", Type::Text)], Type::Nothing),
                    f("rm", &[("path", Type::Text)], Type::Nothing),
                    f("unlinkSync", &[("path", Type::Text)], Type::Nothing),
                    f("unlink", &[("path", Type::Text)], Type::Nothing),
                    f(
                        "readdirSync",
                        &[("path", Type::Text)],
                        Type::List(Box::new(Type::Text)),
                    ),
                    f(
                        "readdir",
                        &[("path", Type::Text)],
                        Type::List(Box::new(Type::Text)),
                    ),
                    f(
                        "copyFileSync",
                        &[("src", Type::Text), ("dst", Type::Text)],
                        Type::Nothing,
                    ),
                    f(
                        "copyFile",
                        &[("src", Type::Text), ("dst", Type::Text)],
                        Type::Nothing,
                    ),
                    f(
                        "renameSync",
                        &[("oldPath", Type::Text), ("newPath", Type::Text)],
                        Type::Nothing,
                    ),
                    f(
                        "rename",
                        &[("oldPath", Type::Text), ("newPath", Type::Text)],
                        Type::Nothing,
                    ),
                    f("realpathSync", &[("path", Type::Text)], Type::Text),
                    f("realpath", &[("path", Type::Text)], Type::Text),
                    f("statSync", &[("path", Type::Text)], stat_ty.clone()),
                    f("stat", &[("path", Type::Text)], stat_ty),
                    f("isFile", &[("path", Type::Text)], Type::Flag),
                    f("isDirectory", &[("path", Type::Text)], Type::Flag),
                    f("fileSize", &[("path", Type::Text)], Type::Whole),
                ],
            )
        }
        "node:os" => (
            vec![],
            vec![
                f("platform", &[], Type::Text),
                f("arch", &[], Type::Text),
                f("hostname", &[], Type::Text),
                f("homedir", &[], Type::Text),
                f("tmpdir", &[], Type::Text),
                f("cpuCount", &[], Type::Whole),
                f("eol", &[], Type::Text),
                f("endianness", &[], Type::Text),
            ],
        ),
        "node:process" => (
            vec![],
            vec![
                f("cwd", &[], Type::Text),
                f("getEnv", &[("key", Type::Text)], Type::Optional(Box::new(Type::Text))),
                f(
                    "setEnv",
                    &[("key", Type::Text), ("value", Type::Text)],
                    Type::Nothing,
                ),
                f("argv", &[], Type::List(Box::new(Type::Text))),
                f("pid", &[], Type::Whole),
                f("exit", &[("code", Type::Whole)], Type::Nothing),
                f("platform", &[], Type::Text),
                f("arch", &[], Type::Text),
            ],
        ),
        "node:crypto" => (
            vec![],
            vec![
                f(
                    "hashDigest",
                    &[
                        ("algorithm", Type::Text),
                        ("data", Type::Text),
                        ("encoding", Type::Text),
                    ],
                    Type::Text,
                ),
                f(
                    "hmacDigest",
                    &[
                        ("algorithm", Type::Text),
                        ("key", Type::Text),
                        ("data", Type::Text),
                        ("encoding", Type::Text),
                    ],
                    Type::Text,
                ),
                f("sha256Hex", &[("data", Type::Text)], Type::Text),
                f("sha512Hex", &[("data", Type::Text)], Type::Text),
                f("md5Hex", &[("data", Type::Text)], Type::Text),
                f("randomUUID", &[], Type::Text),
                f("randomBytesHex", &[("size", Type::Whole)], Type::Text),
                f(
                    "randomInt",
                    &[("min", Type::Whole), ("max", Type::Whole)],
                    Type::Whole,
                ),
                f(
                    "timingSafeEqual",
                    &[("a", Type::Text), ("b", Type::Text)],
                    Type::Flag,
                ),
            ],
        ),
        "node:url" => {
            let url_ty = Type::Record {
                module_id,
                name: "ParsedUrl".to_string(),
                type_args: vec![],
            };
            (
                vec![NodeBuiltinRecord {
                    name: "ParsedUrl".to_string(),
                    fields: vec![
                        ("href".to_string(), Type::Text),
                        ("protocol".to_string(), Type::Text),
                        ("host".to_string(), Type::Text),
                        ("hostname".to_string(), Type::Text),
                        ("port".to_string(), Type::Text),
                        ("pathname".to_string(), Type::Text),
                        ("search".to_string(), Type::Text),
                        ("hash".to_string(), Type::Text),
                    ],
                }],
                vec![
                    f("parseUrl", &[("raw", Type::Text)], url_ty),
                    f(
                        "queryGet",
                        &[("raw", Type::Text), ("key", Type::Text)],
                        Type::Optional(Box::new(Type::Text)),
                    ),
                    f("fileURLToPath", &[("url", Type::Text)], Type::Text),
                    f("pathToFileURL", &[("path", Type::Text)], Type::Text),
                    f("encodeURIComponent", &[("s", Type::Text)], Type::Text),
                    f("decodeURIComponent", &[("s", Type::Text)], Type::Text),
                ],
            )
        }
        "node:querystring" => (
            vec![],
            vec![
                f(
                    "parse",
                    &[("qs", Type::Text)],
                    Type::Map(Box::new(Type::Text), Box::new(Type::Text)),
                ),
                f(
                    "stringify",
                    &[(
                        "params",
                        Type::Map(Box::new(Type::Text), Box::new(Type::Text)),
                    )],
                    Type::Text,
                ),
                f("escape", &[("s", Type::Text)], Type::Text),
                f("unescape", &[("s", Type::Text)], Type::Text),
            ],
        ),
        "node:buffer" => (
            vec![],
            vec![
                f("toBase64", &[("s", Type::Text)], Type::Text),
                f("fromBase64", &[("b64", Type::Text)], Type::Text),
                f("toHex", &[("s", Type::Text)], Type::Text),
                f("fromHex", &[("hex", Type::Text)], Type::Text),
                f("byteLength", &[("s", Type::Text)], Type::Whole),
            ],
        ),
        "node:child_process" => (
            vec![],
            vec![
                f("execSync", &[("command", Type::Text)], Type::Text),
                f(
                    "execFileSync",
                    &[
                        ("file", Type::Text),
                        ("args", Type::List(Box::new(Type::Text))),
                    ],
                    Type::Text,
                ),
                f(
                    "spawnSyncStatus",
                    &[
                        ("file", Type::Text),
                        ("args", Type::List(Box::new(Type::Text))),
                    ],
                    Type::Whole,
                ),
            ],
        ),
        "node:http" => {
            let resp_ty = Type::Record {
                module_id,
                name: "HttpResponse".to_string(),
                type_args: vec![],
            };
            (
                vec![NodeBuiltinRecord {
                    name: "HttpResponse".to_string(),
                    fields: vec![
                        ("status".to_string(), Type::Whole),
                        ("ok".to_string(), Type::Flag),
                        ("body".to_string(), Type::Text),
                    ],
                }],
                vec![
                    f("httpGet", &[("url", Type::Text)], resp_ty.clone()),
                    f(
                        "httpPost",
                        &[
                            ("url", Type::Text),
                            ("body", Type::Text),
                            ("contentType", Type::Text),
                        ],
                        resp_ty.clone(),
                    ),
                    f(
                        "httpRequest",
                        &[
                            ("method", Type::Text),
                            ("url", Type::Text),
                            (
                                "headers",
                                Type::Map(Box::new(Type::Text), Box::new(Type::Text)),
                            ),
                            ("body", Type::Text),
                        ],
                        resp_ty,
                    ),
                    f(
                        "httpGetText",
                        &[("url", Type::Text)],
                        Type::Result(Box::new(Type::Text), Box::new(Type::Text)),
                    ),
                ],
            )
        }
        "node:net" => (
            vec![],
            vec![
                f(
                    "tcpSendReceive",
                    &[
                        ("host", Type::Text),
                        ("port", Type::Whole),
                        ("payload", Type::Text),
                    ],
                    Type::Result(Box::new(Type::Text), Box::new(Type::Text)),
                ),
                f(
                    "tcpCheckOpen",
                    &[("host", Type::Text), ("port", Type::Whole)],
                    Type::Flag,
                ),
                f("isIP", &[("input", Type::Text)], Type::Whole),
                f("isIPv4", &[("input", Type::Text)], Type::Flag),
                f("isIPv6", &[("input", Type::Text)], Type::Flag),
            ],
        ),
        "node:dns" => (
            vec![],
            vec![
                f(
                    "lookupHost",
                    &[("hostname", Type::Text)],
                    Type::Result(Box::new(Type::Text), Box::new(Type::Text)),
                ),
                f(
                    "resolveAll",
                    &[("hostname", Type::Text)],
                    Type::Result(
                        Box::new(Type::List(Box::new(Type::Text))),
                        Box::new(Type::Text),
                    ),
                ),
            ],
        ),
        "node:timers" => (
            vec![],
            vec![
                f("sleepMs", &[("ms", Type::Whole)], Type::Nothing),
                f("nowMs", &[], Type::Whole),
            ],
        ),
        "node:util" => (
            vec![],
            vec![
                f("stripVTControlCharacters", &[("s", Type::Text)], Type::Text),
                f("formatText", &[("template", Type::Text), ("arg", Type::Text)], Type::Text),
            ],
        ),
        "node:assert" => (
            vec![],
            vec![
                f(
                    "assertOk",
                    &[("condition", Type::Flag), ("message", Type::Text)],
                    Type::Nothing,
                ),
                f(
                    "assertFail",
                    &[("message", Type::Text)],
                    Type::Nothing,
                ),
                f(
                    "strictEqualText",
                    &[("actual", Type::Text), ("expected", Type::Text)],
                    Type::Nothing,
                ),
                f(
                    "strictEqualWhole",
                    &[("actual", Type::Whole), ("expected", Type::Whole)],
                    Type::Nothing,
                ),
                f(
                    "strictEqualFlag",
                    &[("actual", Type::Flag), ("expected", Type::Flag)],
                    Type::Nothing,
                ),
            ],
        ),
        _ => return None,
    };

    Some(NodeBuiltinSpec {
        canonical_spec: match canonical {
            "node:path" => "node:path",
            "node:fs" => "node:fs",
            "node:os" => "node:os",
            "node:process" => "node:process",
            "node:crypto" => "node:crypto",
            "node:url" => "node:url",
            "node:querystring" => "node:querystring",
            "node:buffer" => "node:buffer",
            "node:child_process" => "node:child_process",
            "node:http" => "node:http",
            "node:net" => "node:net",
            "node:dns" => "node:dns",
            "node:timers" => "node:timers",
            "node:util" => "node:util",
            "node:assert" => "node:assert",
            _ => return None,
        },
        module_name,
        records,
        functions,
    })
}

// ===========================================================================
// 1. TypeScript Target Emitters (backed directly by real `node:*` built-ins!)
// ===========================================================================

pub fn emit_ts_node_builtin(canonical: &str, in_place: bool) -> String {
    if let Some(code) = crate::stdlib::emit_ts_clarity_stdlib(canonical, in_place) {
        return code;
    }
    let rt = if in_place {
        "clarity:runtime"
    } else {
        "./_clarity_runtime.js"
    };
    let rt_import = format!(
        "import {{ ok, err, type Result, type ClarityOption, claritySome, clarityNone }} from {};\n",
        escape_string_literal(rt)
    );
    match canonical {
        "node:path" => r#"import * as __path from "node:path";

export function join(a: string, b: string): string { return __path.join(a, b); }
export function resolve(a: string, b: string): string { return __path.resolve(a, b); }
export function basename(p: string): string { return __path.basename(p); }
export function dirname(p: string): string { return __path.dirname(p); }
export function extname(p: string): string { return __path.extname(p); }
export function normalize(p: string): string { return __path.normalize(p); }
export function isAbsolute(p: string): boolean { return __path.isAbsolute(p); }
export function relative(from: string, to: string): string { return __path.relative(from, to); }
export function sep(): string { return __path.sep; }
export function delimiter(): string { return __path.delimiter; }
"#
        .to_string(),

        "node:fs" => format!(
            r#"import * as __fs from "node:fs";
{rt_import}
export interface FileStat {{
  size: number;
  isFile: boolean;
  isDirectory: boolean;
}}

export function readFileSync(path: string): string {{ return __fs.readFileSync(path, "utf8"); }}
export function readFile(path: string): string {{ return readFileSync(path); }}
export function readFileResult(path: string): Result<string, string> {{
  try {{ return ok(__fs.readFileSync(path, "utf8")); }} catch (e) {{ return err(e instanceof Error ? e.message : String(e)); }}
}}
export function writeFileSync(path: string, content: string): void {{ __fs.writeFileSync(path, content, "utf8"); }}
export function writeFile(path: string, content: string): void {{ writeFileSync(path, content); }}
export function appendFileSync(path: string, content: string): void {{ __fs.appendFileSync(path, content, "utf8"); }}
export function appendFile(path: string, content: string): void {{ appendFileSync(path, content); }}
export function existsSync(path: string): boolean {{ return __fs.existsSync(path); }}
export function exists(path: string): boolean {{ return existsSync(path); }}
export function mkdirSync(path: string): void {{ __fs.mkdirSync(path, {{ recursive: true }}); }}
export function mkdir(path: string): void {{ mkdirSync(path); }}
export function rmSync(path: string): void {{ __fs.rmSync(path, {{ recursive: true, force: true }}); }}
export function rm(path: string): void {{ rmSync(path); }}
export function unlinkSync(path: string): void {{ rmSync(path); }}
export function unlink(path: string): void {{ rmSync(path); }}
export function readdirSync(path: string): string[] {{ return __fs.readdirSync(path).sort(); }}
export function readdir(path: string): string[] {{ return readdirSync(path); }}
export function copyFileSync(src: string, dst: string): void {{ __fs.copyFileSync(src, dst); }}
export function copyFile(src: string, dst: string): void {{ copyFileSync(src, dst); }}
export function renameSync(oldPath: string, newPath: string): void {{ __fs.renameSync(oldPath, newPath); }}
export function rename(oldPath: string, newPath: string): void {{ renameSync(oldPath, newPath); }}
export function realpathSync(path: string): string {{ return __fs.realpathSync(path); }}
export function realpath(path: string): string {{ return realpathSync(path); }}
export function statSync(path: string): FileStat {{
  const st = __fs.statSync(path);
  return {{ size: Number(st.size), isFile: st.isFile(), isDirectory: st.isDirectory() }};
}}
export function stat(path: string): FileStat {{ return statSync(path); }}
export function isFile(path: string): boolean {{ return __fs.existsSync(path) && __fs.statSync(path).isFile(); }}
export function isDirectory(path: string): boolean {{ return __fs.existsSync(path) && __fs.statSync(path).isDirectory(); }}
export function fileSize(path: string): number {{ return Number(__fs.statSync(path).size); }}
"#
        ),

        "node:os" => r#"import * as __os from "node:os";

export function platform(): string { return __os.platform(); }
export function arch(): string { return __os.arch(); }
export function hostname(): string { return __os.hostname(); }
export function homedir(): string { return __os.homedir(); }
export function tmpdir(): string { return __os.tmpdir(); }
export function cpuCount(): number { return __os.cpus().length; }
export function eol(): string { return __os.EOL; }
export function endianness(): string { return __os.endianness(); }
"#
        .to_string(),

        "node:process" => format!(
            r#"import __process from "node:process";
{rt_import}
export function cwd(): string {{ return __process.cwd(); }}
export function getEnv(key: string): ClarityOption<string> {{
  const v = __process.env[key];
  return v === undefined ? clarityNone() : claritySome(v);
}}
export function setEnv(key: string, value: string): void {{ __process.env[key] = value; }}
export function argv(): string[] {{ return [...__process.argv]; }}
export function pid(): number {{ return __process.pid; }}
export function exit(code: number): void {{ __process.exit(code); }}
export function platform(): string {{ return __process.platform; }}
export function arch(): string {{ return __process.arch; }}
"#
        ),

        "node:crypto" => r#"import * as __crypto from "node:crypto";

export function hashDigest(algorithm: string, data: string, encoding: string): string {
  const enc = encoding === "base64" ? "base64" : "hex";
  return __crypto.createHash(algorithm).update(data, "utf8").digest(enc);
}
export function hmacDigest(algorithm: string, key: string, data: string, encoding: string): string {
  const enc = encoding === "base64" ? "base64" : "hex";
  return __crypto.createHmac(algorithm, key).update(data, "utf8").digest(enc);
}
export function sha256Hex(data: string): string { return hashDigest("sha256", data, "hex"); }
export function sha512Hex(data: string): string { return hashDigest("sha512", data, "hex"); }
export function md5Hex(data: string): string { return hashDigest("md5", data, "hex"); }
export function randomUUID(): string { return __crypto.randomUUID(); }
export function randomBytesHex(size: number): string { return __crypto.randomBytes(Math.max(0, Math.trunc(size))).toString("hex"); }
export function randomInt(min: number, max: number): number { return __crypto.randomInt(Math.trunc(min), Math.trunc(max)); }
export function timingSafeEqual(a: string, b: string): boolean {
  const ba = Buffer.from(a, "utf8");
  const bb = Buffer.from(b, "utf8");
  return ba.length === bb.length && __crypto.timingSafeEqual(ba, bb);
}
"#
        .to_string(),

        "node:url" => format!(
            r#"import * as __url from "node:url";
{rt_import}
export interface ParsedUrl {{
  href: string;
  protocol: string;
  host: string;
  hostname: string;
  port: string;
  pathname: string;
  search: string;
  hash: string;
}}

export function parseUrl(raw: string): ParsedUrl {{
  const u = new URL(raw);
  return {{
    href: u.href,
    protocol: u.protocol,
    host: u.host,
    hostname: u.hostname,
    port: u.port,
    pathname: u.pathname,
    search: u.search,
    hash: u.hash,
  }};
}}
export function queryGet(raw: string, key: string): ClarityOption<string> {{
  const q = raw.includes("://") ? new URL(raw).searchParams : new URLSearchParams(raw.startsWith("?") ? raw.slice(1) : raw);
  const v = q.get(key);
  return v === null ? clarityNone() : claritySome(v);
}}
export function fileURLToPath(u: string): string {{ return __url.fileURLToPath(u); }}
export function pathToFileURL(p: string): string {{ return __url.pathToFileURL(p).href; }}
export function encodeURIComponent(s: string): string {{ return globalThis.encodeURIComponent(s); }}
export function decodeURIComponent(s: string): string {{ return globalThis.decodeURIComponent(s); }}
"#
        ),

        "node:querystring" => r#"import * as __qs from "node:querystring";

export function parse(qs: string): Map<string, string> {
  const raw = __qs.parse(qs.startsWith("?") ? qs.slice(1) : qs);
  const out = new Map<string, string>();
  for (const [k, v] of Object.entries(raw)) {
    if (Array.isArray(v)) out.set(k, v[0] ?? "");
    else if (typeof v === "string") out.set(k, v);
  }
  return out;
}
export function stringify(params: Map<string, string>): string {
  const keys = [...params.keys()].sort();
  return keys.map((k) => `${encodeURIComponent(k)}=${encodeURIComponent(params.get(k) ?? "")}`).join("&");
}
export function escape(s: string): string { return __qs.escape(s); }
export function unescape(s: string): string { return __qs.unescape(s); }
"#
        .to_string(),

        "node:buffer" => r#"export function toBase64(s: string): string { return Buffer.from(s, "utf8").toString("base64"); }
export function fromBase64(b64: string): string { return Buffer.from(b64, "base64").toString("utf8"); }
export function toHex(s: string): string { return Buffer.from(s, "utf8").toString("hex"); }
export function fromHex(hex: string): string { return Buffer.from(hex, "hex").toString("utf8"); }
export function byteLength(s: string): number { return Buffer.byteLength(s, "utf8"); }
"#
        .to_string(),

        "node:child_process" => r#"import * as __cp from "node:child_process";

export function execSync(command: string): string {
  return String(__cp.execSync(command, { encoding: "utf8" }));
}
export function execFileSync(file: string, args: string[]): string {
  return String(__cp.execFileSync(file, args, { encoding: "utf8" }));
}
export function spawnSyncStatus(file: string, args: string[]): number {
  const res = __cp.spawnSync(file, args, { stdio: "ignore" });
  return res.status ?? -1;
}
"#
        .to_string(),

        "node:http" => format!(
            r#"import {{ Worker as __Worker }} from "node:worker_threads";
{rt_import}
export interface HttpResponse {{
  status: number;
  ok: boolean;
  body: string;
}}

const __HTTP_WORKER = `
const {{ parentPort, workerData }} = require("node:worker_threads");
const ctrl = new Int32Array(workerData.sab, 0, 2);
const dataBuf = new Uint8Array(workerData.sab, 8);
(async () => {{
  let reply;
  try {{
    const opts = {{ method: workerData.method, headers: workerData.headers }};
    if (workerData.body && workerData.method !== "GET" && workerData.method !== "HEAD") {{
      opts.body = workerData.body;
    }}
    const resp = await fetch(workerData.url, opts);
    const text = await resp.text();
    reply = JSON.stringify({{ status: resp.status, ok: resp.ok, body: text }});
  }} catch (e) {{
    reply = JSON.stringify({{ err: e instanceof Error ? e.message : String(e) }});
  }}
  const enc = Buffer.from(reply, "utf8");
  const len = Math.min(enc.length, dataBuf.length);
  dataBuf.set(enc.subarray(0, len), 0);
  Atomics.store(ctrl, 1, len);
  Atomics.store(ctrl, 0, 1);
  Atomics.notify(ctrl, 0, 1);
}})();
`;

function __syncHttp(method: string, url: string, headers: Record<string, string>, body: string): {{ status?: number; ok?: boolean; body?: string; err?: string }} {{
  const sab = new SharedArrayBuffer(8 + 4 * 1024 * 1024);
  const ctrl = new Int32Array(sab, 0, 2);
  const dataBuf = new Uint8Array(sab, 8);
  const w = new __Worker(__HTTP_WORKER, {{
    eval: true,
    execArgv: [],
    workerData: {{ sab, method, url, headers, body }},
  }});
  Atomics.wait(ctrl, 0, 0);
  const len = Atomics.load(ctrl, 1);
  const cp = new Uint8Array(len);
  cp.set(dataBuf.subarray(0, len));
  void w.terminate();
  return JSON.parse(Buffer.from(cp).toString("utf8"));
}}

export function httpRequest(method: string, url: string, headers: Map<string, string>, body: string): HttpResponse {{
  const hdrObj: Record<string, string> = {{}};
  for (const [k, v] of headers.entries()) hdrObj[k] = v;
  const r = __syncHttp(method, url, hdrObj, body);
  if (r.err) throw new Error(r.err);
  return {{ status: r.status ?? 0, ok: Boolean(r.ok), body: r.body ?? "" }};
}}
export function httpGet(url: string): HttpResponse {{ return httpRequest("GET", url, new Map(), ""); }}
export function httpPost(url: string, body: string, contentType: string): HttpResponse {{
  const h = new Map<string, string>();
  if (contentType) h.set("content-type", contentType);
  return httpRequest("POST", url, h, body);
}}
export function httpGetText(url: string): Result<string, string> {{
  const r = __syncHttp("GET", url, {{}}, "");
  if (r.err) return err(r.err);
  if (!r.ok) return err(`HTTP ${{r.status}}`);
  return ok(r.body ?? "");
}}
"#
        ),

        "node:net" => format!(
            r#"import * as __net from "node:net";
import {{ Worker as __Worker }} from "node:worker_threads";
{rt_import}
const __TCP_WORKER = `
const {{ workerData }} = require("node:worker_threads");
const net = require("node:net");
const ctrl = new Int32Array(workerData.sab, 0, 2);
const dataBuf = new Uint8Array(workerData.sab, 8);
function done(obj) {{
  const enc = Buffer.from(JSON.stringify(obj), "utf8");
  const len = Math.min(enc.length, dataBuf.length);
  dataBuf.set(enc.subarray(0, len), 0);
  Atomics.store(ctrl, 1, len);
  Atomics.store(ctrl, 0, 1);
  Atomics.notify(ctrl, 0, 1);
}}
const sock = net.createConnection({{ host: workerData.host, port: workerData.port }}, () => {{
  if (workerData.checkOnly) {{
    sock.destroy();
    done({{ ok: true }});
    return;
  }}
  if (workerData.payload) sock.write(workerData.payload);
  sock.end();
}});
const chunks = [];
sock.on("data", (c) => chunks.push(c));
sock.on("end", () => {{ if (!workerData.checkOnly) done({{ ok: Buffer.concat(chunks).toString("utf8") }}); }});
sock.on("error", (e) => done({{ err: e.message }}));
`;

function __syncTcp(host: string, port: number, payload: string, checkOnly: boolean): {{ ok?: any; err?: string }} {{
  const sab = new SharedArrayBuffer(8 + 2 * 1024 * 1024);
  const ctrl = new Int32Array(sab, 0, 2);
  const dataBuf = new Uint8Array(sab, 8);
  const w = new __Worker(__TCP_WORKER, {{
    eval: true,
    execArgv: [],
    workerData: {{ sab, host, port: Math.trunc(port), payload, checkOnly }},
  }});
  Atomics.wait(ctrl, 0, 0);
  const len = Atomics.load(ctrl, 1);
  const cp = new Uint8Array(len);
  cp.set(dataBuf.subarray(0, len));
  void w.terminate();
  return JSON.parse(Buffer.from(cp).toString("utf8"));
}}

export function tcpSendReceive(host: string, port: number, payload: string): Result<string, string> {{
  const r = __syncTcp(host, port, payload, false);
  return r.err ? err(r.err) : ok(String(r.ok ?? ""));
}}
export function tcpCheckOpen(host: string, port: number): boolean {{
  const r = __syncTcp(host, port, "", true);
  return !r.err && Boolean(r.ok);
}}
export function isIP(input: string): number {{ return __net.isIP(input); }}
export function isIPv4(input: string): boolean {{ return __net.isIPv4(input); }}
export function isIPv6(input: string): boolean {{ return __net.isIPv6(input); }}
"#
        ),

        "node:dns" => format!(
            r#"import {{ Worker as __Worker }} from "node:worker_threads";
{rt_import}
const __DNS_WORKER = `
const {{ workerData }} = require("node:worker_threads");
const dns = require("node:dns").promises;
const ctrl = new Int32Array(workerData.sab, 0, 2);
const dataBuf = new Uint8Array(workerData.sab, 8);
(async () => {{
  let reply;
  try {{
    const addrs = await dns.lookup(workerData.hostname, {{ all: true }});
    reply = JSON.stringify({{ ok: addrs.map((a) => a.address) }});
  }} catch (e) {{
    reply = JSON.stringify({{ err: e instanceof Error ? e.message : String(e) }});
  }}
  const enc = Buffer.from(reply, "utf8");
  const len = Math.min(enc.length, dataBuf.length);
  dataBuf.set(enc.subarray(0, len), 0);
  Atomics.store(ctrl, 1, len);
  Atomics.store(ctrl, 0, 1);
  Atomics.notify(ctrl, 0, 1);
}})();
`;

function __syncLookup(hostname: string): {{ ok?: string[]; err?: string }} {{
  const sab = new SharedArrayBuffer(8 + 256 * 1024);
  const ctrl = new Int32Array(sab, 0, 2);
  const dataBuf = new Uint8Array(sab, 8);
  const w = new __Worker(__DNS_WORKER, {{
    eval: true,
    execArgv: [],
    workerData: {{ sab, hostname }},
  }});
  Atomics.wait(ctrl, 0, 0);
  const len = Atomics.load(ctrl, 1);
  const cp = new Uint8Array(len);
  cp.set(dataBuf.subarray(0, len));
  void w.terminate();
  return JSON.parse(Buffer.from(cp).toString("utf8"));
}}

export function lookupHost(hostname: string): Result<string, string> {{
  const r = __syncLookup(hostname);
  if (r.err) return err(r.err);
  if (!r.ok || r.ok.length === 0) return err("no address found");
  return ok(r.ok[0]);
}}
export function resolveAll(hostname: string): Result<string[], string> {{
  const r = __syncLookup(hostname);
  return r.err ? err(r.err) : ok(r.ok ?? []);
}}
"#
        ),

        "node:timers" => r#"export function sleepMs(ms: number): void {
  const n = Math.max(0, Math.trunc(ms));
  if (n > 0) Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, n);
}
export function nowMs(): number { return Date.now(); }
"#
        .to_string(),

        "node:util" => r#"import * as __util from "node:util";

export function stripVTControlCharacters(s: string): string {
  return typeof __util.stripVTControlCharacters === "function"
    ? __util.stripVTControlCharacters(s)
    : s.replace(/\x1b\[[0-9;]*[A-Za-z]/g, "");
}
export function formatText(template: string, arg: string): string { return __util.format(template, arg); }
"#
        .to_string(),

        "node:assert" => r#"import __assert from "node:assert/strict";

export function assertOk(condition: boolean, message: string): void { __assert.ok(condition, message); }
export function assertFail(message: string): void { __assert.fail(message); }
export function strictEqualText(actual: string, expected: string): void { __assert.strictEqual(actual, expected); }
export function strictEqualWhole(actual: number, expected: number): void { __assert.strictEqual(actual, expected); }
export function strictEqualFlag(actual: boolean, expected: boolean): void { __assert.strictEqual(actual, expected); }
"#
        .to_string(),

        _ => String::new(),
    }
}

// ===========================================================================
// 2. Go Target Emitters (100% Go stdlib — ZERO external Go modules!)
// ===========================================================================

pub fn emit_go_node_builtin(canonical: &str, pkg_name: &str, runtime_import: &str) -> String {
    if let Some(code) = crate::stdlib::emit_go_clarity_stdlib(canonical, pkg_name, runtime_import) {
        return code;
    }
    let rt_q = escape_string_literal(runtime_import);
    match canonical {
        "node:path" => format!(
            r#"package {pkg_name}

import (
	"os"
	"path/filepath"
)

func Join(a, b string) string {{ return filepath.Join(a, b) }}
func Resolve(a, b string) string {{
	p := b
	if !filepath.IsAbs(p) {{
		p = filepath.Join(a, b)
	}}
	if !filepath.IsAbs(p) {{
		if cwd, err := os.Getwd(); err == nil {{
			p = filepath.Join(cwd, p)
		}}
	}}
	abs, err := filepath.Abs(p)
	if err != nil {{
		return filepath.Clean(p)
	}}
	return abs
}}
func Basename(p string) string {{ return filepath.Base(p) }}
func Dirname(p string) string {{ return filepath.Dir(p) }}
func Extname(p string) string {{ return filepath.Ext(p) }}
func Normalize(p string) string {{ return filepath.Clean(p) }}
func IsAbsolute(p string) bool {{ return filepath.IsAbs(p) }}
func Relative(from, to string) string {{
	rel, err := filepath.Rel(from, to)
	if err != nil {{
		return to
	}}
	return rel
}}
func Sep() string {{ return string(filepath.Separator) }}
func Delimiter() string {{ return string(filepath.ListSeparator) }}
"#
        ),

        "node:fs" => format!(
            r#"package {pkg_name}

import (
	"io"
	"os"
	"path/filepath"
	"sort"
	{rt_q}
)

type FileStat struct {{
	Size        int64
	IsFile      bool
	IsDirectory bool
}}

func ReadFileSync(path string) string {{
	b, err := os.ReadFile(path)
	if err != nil {{
		panic(err)
	}}
	return string(b)
}}
func ReadFile(path string) string {{ return ReadFileSync(path) }}
func ReadFileResult(path string) clarityrt.Result[string, string] {{
	b, err := os.ReadFile(path)
	if err != nil {{
		return clarityrt.Err[string, string](err.Error())
	}}
	return clarityrt.Ok[string, string](string(b))
}}
func WriteFileSync(path, content string) {{
	if err := os.WriteFile(path, []byte(content), 0o644); err != nil {{
		panic(err)
	}}
}}
func WriteFile(path, content string) {{ WriteFileSync(path, content) }}
func AppendFileSync(path, content string) {{
	f, err := os.OpenFile(path, os.O_APPEND|os.O_CREATE|os.O_WRONLY, 0o644)
	if err != nil {{
		panic(err)
	}}
	defer f.Close()
	if _, err := f.WriteString(content); err != nil {{
		panic(err)
	}}
}}
func AppendFile(path, content string) {{ AppendFileSync(path, content) }}
func ExistsSync(path string) bool {{
	_, err := os.Stat(path)
	return err == nil
}}
func Exists(path string) bool {{ return ExistsSync(path) }}
func MkdirSync(path string) {{
	if err := os.MkdirAll(path, 0o755); err != nil {{
		panic(err)
	}}
}}
func Mkdir(path string) {{ MkdirSync(path) }}
func RmSync(path string) {{
	if err := os.RemoveAll(path); err != nil {{
		panic(err)
	}}
}}
func Rm(path string) {{ RmSync(path) }}
func UnlinkSync(path string) {{ RmSync(path) }}
func Unlink(path string) {{ RmSync(path) }}
func ReaddirSync(path string) []string {{
	entries, err := os.ReadDir(path)
	if err != nil {{
		panic(err)
	}}
	out := make([]string, 0, len(entries))
	for _, e := range entries {{
		out = append(out, e.Name())
	}}
	sort.Strings(out)
	return out
}}
func Readdir(path string) []string {{ return ReaddirSync(path) }}
func CopyFileSync(src, dst string) {{
	in, err := os.Open(src)
	if err != nil {{
		panic(err)
	}}
	defer in.Close()
	out, err := os.Create(dst)
	if err != nil {{
		panic(err)
	}}
	defer out.Close()
	if _, err := io.Copy(out, in); err != nil {{
		panic(err)
	}}
}}
func CopyFile(src, dst string) {{ CopyFileSync(src, dst) }}
func RenameSync(oldPath, newPath string) {{
	if err := os.Rename(oldPath, newPath); err != nil {{
		panic(err)
	}}
}}
func Rename(oldPath, newPath string) {{ RenameSync(oldPath, newPath) }}
func RealpathSync(path string) string {{
	p, err := filepath.EvalSymlinks(path)
	if err != nil {{
		panic(err)
	}}
	abs, err := filepath.Abs(p)
	if err != nil {{
		return p
	}}
	return abs
}}
func Realpath(path string) string {{ return RealpathSync(path) }}
func StatSync(path string) FileStat {{
	info, err := os.Stat(path)
	if err != nil {{
		panic(err)
	}}
	return FileStat{{Size: info.Size(), IsFile: !info.IsDir(), IsDirectory: info.IsDir()}}
}}
func Stat(path string) FileStat {{ return StatSync(path) }}
func IsFile(path string) bool {{
	info, err := os.Stat(path)
	return err == nil && !info.IsDir()
}}
func IsDirectory(path string) bool {{
	info, err := os.Stat(path)
	return err == nil && info.IsDir()
}}
func FileSize(path string) int64 {{
	info, err := os.Stat(path)
	if err != nil {{
		panic(err)
	}}
	return info.Size()
}}
"#
        ),

        "node:os" => format!(
            r#"package {pkg_name}

import (
	"os"
	"runtime"
)

func Platform() string {{
	if runtime.GOOS == "windows" {{
		return "win32"
	}}
	return runtime.GOOS
}}
func Arch() string {{
	switch runtime.GOARCH {{
	case "amd64":
		return "x64"
	case "386":
		return "ia32"
	default:
		return runtime.GOARCH
	}}
}}
func Hostname() string {{
	h, err := os.Hostname()
	if err != nil {{
		return ""
	}}
	return h
}}
func Homedir() string {{
	h, err := os.UserHomeDir()
	if err != nil {{
		return ""
	}}
	return h
}}
func Tmpdir() string {{ return os.TempDir() }}
func CpuCount() int64 {{ return int64(runtime.NumCPU()) }}
func Eol() string {{
	if runtime.GOOS == "windows" {{
		return "\r\n"
	}}
	return "\n"
}}
func Endianness() string {{ return "LE" }}
"#
        ),

        "node:process" => format!(
            r#"package {pkg_name}

import (
	"os"
	"runtime"
	{rt_q}
)

func Cwd() string {{
	d, err := os.Getwd()
	if err != nil {{
		panic(err)
	}}
	return d
}}
func GetEnv(key string) clarityrt.Option[string] {{
	v, ok := os.LookupEnv(key)
	if !ok {{
		return clarityrt.None[string]()
	}}
	return clarityrt.Some(v)
}}
func SetEnv(key, value string) {{ _ = os.Setenv(key, value) }}
func Argv() []string {{
	out := make([]string, len(os.Args))
	copy(out, os.Args)
	return out
}}
func Pid() int64 {{ return int64(os.Getpid()) }}
func Exit(code int64) {{ os.Exit(int(code)) }}
func Platform() string {{
	if runtime.GOOS == "windows" {{
		return "win32"
	}}
	return runtime.GOOS
}}
func Arch() string {{
	if runtime.GOARCH == "amd64" {{
		return "x64"
	}}
	return runtime.GOARCH
}}
"#
        ),

        "node:crypto" => format!(
            r#"package {pkg_name}

import (
	"crypto/hmac"
	"crypto/md5"
	"crypto/rand"
	"crypto/sha256"
	"crypto/sha512"
	"crypto/subtle"
	"encoding/base64"
	"encoding/hex"
	"fmt"
	"hash"
	"math/big"
	"strings"
)

func newHasher(alg string) func() hash.Hash {{
	switch strings.ToLower(strings.ReplaceAll(alg, "-", "")) {{
	case "sha512":
		return sha512.New
	case "md5":
		return md5.New
	default:
		return sha256.New
	}}
}}

func encodeDigest(b []byte, encoding string) string {{
	if strings.ToLower(encoding) == "base64" {{
		return base64.StdEncoding.EncodeToString(b)
	}}
	return hex.EncodeToString(b)
}}

func HashDigest(algorithm, data, encoding string) string {{
	h := newHasher(algorithm)()
	_, _ = h.Write([]byte(data))
	return encodeDigest(h.Sum(nil), encoding)
}}
func HmacDigest(algorithm, key, data, encoding string) string {{
	mac := hmac.New(newHasher(algorithm), []byte(key))
	_, _ = mac.Write([]byte(data))
	return encodeDigest(mac.Sum(nil), encoding)
}}
func Sha256Hex(data string) string {{ return HashDigest("sha256", data, "hex") }}
func Sha512Hex(data string) string {{ return HashDigest("sha512", data, "hex") }}
func Md5Hex(data string) string {{ return HashDigest("md5", data, "hex") }}
func RandomUUID() string {{
	var b [16]byte
	_, _ = rand.Read(b[:])
	b[6] = (b[6] & 0x0f) | 0x40
	b[8] = (b[8] & 0x3f) | 0x80
	return fmt.Sprintf("%08x-%04x-%04x-%04x-%012x", b[0:4], b[4:6], b[6:8], b[8:10], b[10:16])
}}
func RandomBytesHex(size int64) string {{
	if size <= 0 {{
		return ""
	}}
	b := make([]byte, size)
	_, _ = rand.Read(b)
	return hex.EncodeToString(b)
}}
func RandomInt(minVal, maxVal int64) int64 {{
	if maxVal <= minVal {{
		return minVal
	}}
	n, err := rand.Int(rand.Reader, big.NewInt(maxVal-minVal))
	if err != nil {{
		return minVal
	}}
	return minVal + n.Int64()
}}
func TimingSafeEqual(a, b string) bool {{
	if len(a) != len(b) {{
		return false
	}}
	return subtle.ConstantTimeCompare([]byte(a), []byte(b)) == 1
}}
"#
        ),

        "node:url" => format!(
            r##"package {pkg_name}

import (
	"net/url"
	"path/filepath"
	"strings"
	{rt_q}
)

type ParsedUrl struct {{
	Href     string
	Protocol string
	Host     string
	Hostname string
	Port     string
	Pathname string
	Search   string
	Hash     string
}}

func ParseUrl(raw string) ParsedUrl {{
	u, err := url.Parse(raw)
	if err != nil {{
		panic(err)
	}}
	proto := u.Scheme
	if proto != "" {{
		proto = proto + ":"
	}}
	pathname := u.Path
	if pathname == "" {{
		pathname = "/"
	}}
	search := ""
	if u.RawQuery != "" {{
		search = "?" + u.RawQuery
	}}
	hash := ""
	if u.Fragment != "" {{
		hash = "#" + u.Fragment
	}}
	return ParsedUrl{{
		Href:     u.String(),
		Protocol: proto,
		Host:     u.Host,
		Hostname: u.Hostname(),
		Port:     u.Port(),
		Pathname: pathname,
		Search:   search,
		Hash:     hash,
	}}
}}
func QueryGet(raw, key string) clarityrt.Option[string] {{
	qstr := strings.TrimPrefix(raw, "?")
	if strings.Contains(raw, "://") {{
		if u, err := url.Parse(raw); err == nil {{
			qstr = u.RawQuery
		}}
	}}
	vals, err := url.ParseQuery(qstr)
	if err != nil {{
		return clarityrt.None[string]()
	}}
	v, ok := vals[key]
	if !ok || len(v) == 0 {{
		return clarityrt.None[string]()
	}}
	return clarityrt.Some(v[0])
}}
func FileURLToPath(u string) string {{
	parsed, err := url.Parse(u)
	if err != nil {{
		return strings.TrimPrefix(u, "file://")
	}}
	return filepath.FromSlash(parsed.Path)
}}
func PathToFileURL(p string) string {{
	abs, err := filepath.Abs(p)
	if err != nil {{
		abs = p
	}}
	return (&url.URL{{Scheme: "file", Path: filepath.ToSlash(abs)}}).String()
}}
func EncodeURIComponent(s string) string {{
	return strings.ReplaceAll(url.QueryEscape(s), "+", "%20")
}}
func DecodeURIComponent(s string) string {{
	v, err := url.PathUnescape(s)
	if err != nil {{
		return s
	}}
	return v
}}
"##
        ),

        "node:querystring" => format!(
            r#"package {pkg_name}

import (
	"net/url"
	"sort"
	"strings"
)

func Parse(qs string) map[string]string {{
	vals, err := url.ParseQuery(strings.TrimPrefix(qs, "?"))
	out := make(map[string]string)
	if err != nil {{
		return out
	}}
	for k, v := range vals {{
		if len(v) > 0 {{
			out[k] = v[0]
		}} else {{
			out[k] = ""
		}}
	}}
	return out
}}
func Stringify(params map[string]string) string {{
	keys := make([]string, 0, len(params))
	for k := range params {{
		keys = append(keys, k)
	}}
	sort.Strings(keys)
	parts := make([]string, 0, len(keys))
	for _, k := range keys {{
		parts = append(parts, Escape(k)+"="+Escape(params[k]))
	}}
	return strings.Join(parts, "&")
}}
func Escape(s string) string {{ return strings.ReplaceAll(url.QueryEscape(s), "+", "%20") }}
func Unescape(s string) string {{
	v, err := url.QueryUnescape(s)
	if err != nil {{
		return s
	}}
	return v
}}
"#
        ),

        "node:buffer" => format!(
            r#"package {pkg_name}

import (
	"encoding/base64"
	"encoding/hex"
)

func ToBase64(s string) string {{ return base64.StdEncoding.EncodeToString([]byte(s)) }}
func FromBase64(b64 string) string {{
	b, err := base64.StdEncoding.DecodeString(b64)
	if err != nil {{
		panic(err)
	}}
	return string(b)
}}
func ToHex(s string) string {{ return hex.EncodeToString([]byte(s)) }}
func FromHex(h string) string {{
	b, err := hex.DecodeString(h)
	if err != nil {{
		panic(err)
	}}
	return string(b)
}}
func ByteLength(s string) int64 {{ return int64(len(s)) }}
"#
        ),

        "node:child_process" => format!(
            r#"package {pkg_name}

import (
	"os/exec"
	"runtime"
)

func ExecSync(command string) string {{
	var cmd *exec.Cmd
	if runtime.GOOS == "windows" {{
		cmd = exec.Command("cmd", "/C", command)
	}} else {{
		cmd = exec.Command("sh", "-c", command)
	}}
	out, err := cmd.Output()
	if err != nil {{
		panic(err)
	}}
	return string(out)
}}
func ExecFileSync(file string, args []string) string {{
	out, err := exec.Command(file, args...).Output()
	if err != nil {{
		panic(err)
	}}
	return string(out)
}}
func SpawnSyncStatus(file string, args []string) int64 {{
	err := exec.Command(file, args...).Run()
	if err == nil {{
		return 0
	}}
	if exitErr, ok := err.(*exec.ExitError); ok {{
		return int64(exitErr.ExitCode())
	}}
	return -1
}}
"#
        ),

        "node:http" => format!(
            r#"package {pkg_name}

import (
	"fmt"
	"io"
	"net/http"
	"strings"
	{rt_q}
)

type HttpResponse struct {{
	Status int64
	Ok     bool
	Body   string
}}

func HttpRequest(method, rawUrl string, headers map[string]string, body string) HttpResponse {{
	var reader io.Reader
	if body != "" && method != "GET" && method != "HEAD" {{
		reader = strings.NewReader(body)
	}}
	req, err := http.NewRequest(method, rawUrl, reader)
	if err != nil {{
		panic(err)
	}}
	for k, v := range headers {{
		req.Header.Set(k, v)
	}}
	resp, err := http.DefaultClient.Do(req)
	if err != nil {{
		panic(err)
	}}
	defer resp.Body.Close()
	b, err := io.ReadAll(resp.Body)
	if err != nil {{
		panic(err)
	}}
	return HttpResponse{{
		Status: int64(resp.StatusCode),
		Ok:     resp.StatusCode >= 200 && resp.StatusCode < 300,
		Body:   string(b),
	}}
}}
func HttpGet(rawUrl string) HttpResponse {{ return HttpRequest("GET", rawUrl, map[string]string{{}}, "") }}
func HttpPost(rawUrl, body, contentType string) HttpResponse {{
	hdrs := map[string]string{{}}
	if contentType != "" {{
		hdrs["Content-Type"] = contentType
	}}
	return HttpRequest("POST", rawUrl, hdrs, body)
}}
func HttpGetText(rawUrl string) clarityrt.Result[string, string] {{
	resp, err := http.Get(rawUrl)
	if err != nil {{
		return clarityrt.Err[string, string](err.Error())
	}}
	defer resp.Body.Close()
	b, err := io.ReadAll(resp.Body)
	if err != nil {{
		return clarityrt.Err[string, string](err.Error())
	}}
	if resp.StatusCode < 200 || resp.StatusCode >= 300 {{
		return clarityrt.Err[string, string](fmt.Sprintf("HTTP %d", resp.StatusCode))
	}}
	return clarityrt.Ok[string, string](string(b))
}}
"#
        ),

        "node:net" => format!(
            r#"package {pkg_name}

import (
	"fmt"
	"io"
	"net"
	"time"
	{rt_q}
)

func TcpSendReceive(host string, port int64, payload string) clarityrt.Result[string, string] {{
	addr := net.JoinHostPort(host, fmt.Sprintf("%d", port))
	conn, err := net.DialTimeout("tcp", addr, 5*time.Second)
	if err != nil {{
		return clarityrt.Err[string, string](err.Error())
	}}
	defer conn.Close()
	if payload != "" {{
		if _, err := conn.Write([]byte(payload)); err != nil {{
			return clarityrt.Err[string, string](err.Error())
		}}
	}}
	if tc, ok := conn.(*net.TCPConn); ok {{
		_ = tc.CloseWrite()
	}}
	b, err := io.ReadAll(conn)
	if err != nil {{
		return clarityrt.Err[string, string](err.Error())
	}}
	return clarityrt.Ok[string, string](string(b))
}}
func TcpCheckOpen(host string, port int64) bool {{
	addr := net.JoinHostPort(host, fmt.Sprintf("%d", port))
	conn, err := net.DialTimeout("tcp", addr, 2*time.Second)
	if err != nil {{
		return false
	}}
	_ = conn.Close()
	return true
}}
func IsIP(input string) int64 {{
	ip := net.ParseIP(input)
	if ip == nil {{
		return 0
	}}
	if ip.To4() != nil {{
		return 4
	}}
	return 6
}}
func IsIPv4(input string) bool {{ return IsIP(input) == 4 }}
func IsIPv6(input string) bool {{ return IsIP(input) == 6 }}
"#
        ),

        "node:dns" => format!(
            r#"package {pkg_name}

import (
	"net"
	{rt_q}
)

func LookupHost(hostname string) clarityrt.Result[string, string] {{
	addrs, err := net.LookupHost(hostname)
	if err != nil {{
		return clarityrt.Err[string, string](err.Error())
	}}
	if len(addrs) == 0 {{
		return clarityrt.Err[string, string]("no address found")
	}}
	return clarityrt.Ok[string, string](addrs[0])
}}
func ResolveAll(hostname string) clarityrt.Result[[]string, string] {{
	addrs, err := net.LookupHost(hostname)
	if err != nil {{
		return clarityrt.Err[[]string, string](err.Error())
	}}
	return clarityrt.Ok[[]string, string](addrs)
}}
"#
        ),

        "node:timers" => format!(
            r#"package {pkg_name}

import "time"

func SleepMs(ms int64) {{
	if ms > 0 {{
		time.Sleep(time.Duration(ms) * time.Millisecond)
	}}
}}
func NowMs() int64 {{ return time.Now().UnixMilli() }}
"#
        ),

        "node:util" => format!(
            r#"package {pkg_name}

import (
	"fmt"
	"regexp"
)

var ansiRe = regexp.MustCompile("\x1b\\[[0-9;]*[A-Za-z]")

func StripVTControlCharacters(s string) string {{ return ansiRe.ReplaceAllString(s, "") }}
func FormatText(template, arg string) string {{ return fmt.Sprintf(template, arg) }}
"#
        ),

        "node:assert" => format!(
            r#"package {pkg_name}

import "fmt"

func AssertOk(condition bool, message string) {{
	if !condition {{
		panic(fmt.Sprintf("assertion failed: %s", message))
	}}
}}
func AssertFail(message string) {{
	panic(fmt.Sprintf("assertion failed: %s", message))
}}
func StrictEqualText(actual, expected string) {{
	if actual != expected {{
		panic(fmt.Sprintf("assertion failed: %q != %q", actual, expected))
	}}
}}
func StrictEqualWhole(actual, expected int64) {{
	if actual != expected {{
		panic(fmt.Sprintf("assertion failed: %d != %d", actual, expected))
	}}
}}
func StrictEqualFlag(actual, expected bool) {{
	if actual != expected {{
		panic(fmt.Sprintf("assertion failed: %v != %v", actual, expected))
	}}
}}
"#
        ),

        _ => format!("package {}\n", pkg_name),
    }
}

// ===========================================================================
// 3. Rust Target Emitters (100% `std`, `#![forbid(unsafe_code)]`, ZERO external crates!)
// ===========================================================================

pub fn emit_rs_node_builtin(canonical: &str) -> String {
    if let Some(code) = crate::stdlib::emit_rs_clarity_stdlib(canonical) {
        return code;
    }
    match canonical {
        "node:path" => r#"use std::path::{Component, Path, PathBuf};

fn clean_path(p: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in p.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                if !out.pop() {
                    out.push("..");
                }
            }
            other => out.push(other.as_os_str()),
        }
    }
    if out.as_os_str().is_empty() {
        PathBuf::from(".")
    } else {
        out
    }
}

pub fn join(a: String, b: String) -> String {
    clean_path(&Path::new(&a).join(&b)).to_string_lossy().into_owned()
}
pub fn resolve(a: String, b: String) -> String {
    let pb = Path::new(&b);
    let combined = if pb.is_absolute() {
        pb.to_path_buf()
    } else {
        let pa = Path::new(&a);
        if pa.is_absolute() {
            pa.join(pb)
        } else {
            std::env::current_dir().unwrap_or_default().join(pa).join(pb)
        }
    };
    clean_path(&combined).to_string_lossy().into_owned()
}
pub fn basename(p: String) -> String {
    Path::new(&p)
        .file_name()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_default()
}
pub fn dirname(p: String) -> String {
    match Path::new(&p).parent() {
        Some(par) if !par.as_os_str().is_empty() => par.to_string_lossy().into_owned(),
        _ => ".".to_string(),
    }
}
pub fn extname(p: String) -> String {
    Path::new(&p)
        .extension()
        .map(|e| format!(".{}", e.to_string_lossy()))
        .unwrap_or_default()
}
pub fn normalize(p: String) -> String {
    clean_path(Path::new(&p)).to_string_lossy().into_owned()
}
pub fn is_absolute(p: String) -> bool {
    Path::new(&p).is_absolute()
}
pub fn relative(from: String, to: String) -> String {
    let f_clean = clean_path(Path::new(&from));
    let t_clean = clean_path(Path::new(&to));
    let f_comps: Vec<_> = f_clean.components().collect();
    let t_comps: Vec<_> = t_clean.components().collect();
    let mut common = 0usize;
    while common < f_comps.len() && common < t_comps.len() && f_comps[common] == t_comps[common] {
        common += 1;
    }
    let mut out = PathBuf::new();
    for _ in common..f_comps.len() {
        out.push("..");
    }
    for c in &t_comps[common..] {
        out.push(c.as_os_str());
    }
    out.to_string_lossy().into_owned()
}
pub fn sep() -> String {
    std::path::MAIN_SEPARATOR.to_string()
}
pub fn delimiter() -> String {
    if cfg!(windows) { ";".to_string() } else { ":".to_string() }
}
"#
        .to_string(),

        "node:fs" => r#"use std::fs;
use std::io::Write;
use std::path::Path;

#[derive(Debug, Clone, PartialEq)]
pub struct FileStat {
    pub size: i64,
    pub is_file: bool,
    pub is_directory: bool,
}

pub fn read_file_sync(path: String) -> String {
    fs::read_to_string(&path).unwrap_or_else(|e| panic!("readFileSync('{}') failed: {}", path, e))
}
pub fn read_file(path: String) -> String { read_file_sync(path) }
pub fn read_file_result(path: String) -> Result<String, String> {
    fs::read_to_string(&path).map_err(|e| e.to_string())
}
pub fn write_file_sync(path: String, content: String) {
    fs::write(&path, content).unwrap_or_else(|e| panic!("writeFileSync('{}') failed: {}", path, e));
}
pub fn write_file(path: String, content: String) { write_file_sync(path, content); }
pub fn append_file_sync(path: String, content: String) {
    let mut f = fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(&path)
        .unwrap_or_else(|e| panic!("appendFileSync('{}') failed: {}", path, e));
    f.write_all(content.as_bytes())
        .unwrap_or_else(|e| panic!("appendFileSync('{}') write failed: {}", path, e));
}
pub fn append_file(path: String, content: String) { append_file_sync(path, content); }
pub fn exists_sync(path: String) -> bool { Path::new(&path).exists() }
pub fn exists(path: String) -> bool { exists_sync(path) }
pub fn mkdir_sync(path: String) {
    fs::create_dir_all(&path).unwrap_or_else(|e| panic!("mkdirSync('{}') failed: {}", path, e));
}
pub fn mkdir(path: String) { mkdir_sync(path); }
pub fn rm_sync(path: String) {
    let p = Path::new(&path);
    if !p.exists() {
        return;
    }
    if p.is_dir() {
        let _ = fs::remove_dir_all(p);
    } else {
        let _ = fs::remove_file(p);
    }
}
pub fn rm(path: String) { rm_sync(path); }
pub fn unlink_sync(path: String) { rm_sync(path); }
pub fn unlink(path: String) { rm_sync(path); }
pub fn readdir_sync(path: String) -> Vec<String> {
    let mut out: Vec<String> = fs::read_dir(&path)
        .unwrap_or_else(|e| panic!("readdirSync('{}') failed: {}", path, e))
        .flatten()
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .collect();
    out.sort();
    out
}
pub fn readdir(path: String) -> Vec<String> { readdir_sync(path) }
pub fn copy_file_sync(src: String, dst: String) {
    fs::copy(&src, &dst).unwrap_or_else(|e| panic!("copyFileSync failed: {}", e));
}
pub fn copy_file(src: String, dst: String) { copy_file_sync(src, dst); }
pub fn rename_sync(old_path: String, new_path: String) {
    fs::rename(&old_path, &new_path).unwrap_or_else(|e| panic!("renameSync failed: {}", e));
}
pub fn rename(old_path: String, new_path: String) { rename_sync(old_path, new_path); }
pub fn realpath_sync(path: String) -> String {
    fs::canonicalize(&path)
        .unwrap_or_else(|e| panic!("realpathSync('{}') failed: {}", path, e))
        .to_string_lossy()
        .into_owned()
}
pub fn realpath(path: String) -> String { realpath_sync(path) }
pub fn stat_sync(path: String) -> FileStat {
    let meta = fs::metadata(&path).unwrap_or_else(|e| panic!("statSync('{}') failed: {}", path, e));
    FileStat {
        size: meta.len() as i64,
        is_file: meta.is_file(),
        is_directory: meta.is_dir(),
    }
}
pub fn stat(path: String) -> FileStat { stat_sync(path) }
pub fn is_file(path: String) -> bool { Path::new(&path).is_file() }
pub fn is_directory(path: String) -> bool { Path::new(&path).is_dir() }
pub fn file_size(path: String) -> i64 {
    fs::metadata(&path).map(|m| m.len() as i64).unwrap_or(0)
}
"#
        .to_string(),

        "node:os" => r#"pub fn platform() -> String {
    match std::env::consts::OS {
        "windows" => "win32".to_string(),
        "macos" => "darwin".to_string(),
        other => other.to_string(),
    }
}
pub fn arch() -> String {
    match std::env::consts::ARCH {
        "x86_64" => "x64".to_string(),
        "aarch64" => "arm64".to_string(),
        "x86" => "ia32".to_string(),
        other => other.to_string(),
    }
}
pub fn hostname() -> String {
    if let Ok(h) = std::fs::read_to_string("/etc/hostname") {
        let t = h.trim();
        if !t.is_empty() {
            return t.to_string();
        }
    }
    std::env::var("HOSTNAME")
        .or_else(|_| std::env::var("COMPUTERNAME"))
        .unwrap_or_default()
}
pub fn homedir() -> String {
    std::env::var("HOME")
        .or_else(|_| std::env::var("USERPROFILE"))
        .unwrap_or_default()
}
pub fn tmpdir() -> String {
    std::env::temp_dir().to_string_lossy().into_owned()
}
pub fn cpu_count() -> i64 {
    std::thread::available_parallelism()
        .map(|n| n.get() as i64)
        .unwrap_or(1)
}
pub fn eol() -> String {
    if cfg!(windows) { "\r\n".to_string() } else { "\n".to_string() }
}
pub fn endianness() -> String {
    if cfg!(target_endian = "big") { "BE".to_string() } else { "LE".to_string() }
}
"#
        .to_string(),

        "node:process" => r#"use std::collections::BTreeMap;
use std::sync::{Mutex, OnceLock};

fn env_overrides() -> &'static Mutex<BTreeMap<String, String>> {
    static MAP: OnceLock<Mutex<BTreeMap<String, String>>> = OnceLock::new();
    MAP.get_or_init(|| Mutex::new(BTreeMap::new()))
}

pub fn cwd() -> String {
    std::env::current_dir()
        .unwrap_or_default()
        .to_string_lossy()
        .into_owned()
}
pub fn get_env(key: String) -> Option<String> {
    if let Ok(guard) = env_overrides().lock()
        && let Some(val) = guard.get(&key)
    {
        return Some(val.clone());
    }
    std::env::var(&key).ok()
}
pub fn set_env(key: String, value: String) {
    if let Ok(mut guard) = env_overrides().lock() {
        guard.insert(key, value);
    }
}
pub fn argv() -> Vec<String> {
    std::env::args().collect()
}
pub fn pid() -> i64 {
    std::process::id() as i64
}
pub fn exit(code: i64) {
    std::process::exit(code as i32);
}
pub fn platform() -> String {
    match std::env::consts::OS {
        "windows" => "win32".to_string(),
        "macos" => "darwin".to_string(),
        other => other.to_string(),
    }
}
pub fn arch() -> String {
    match std::env::consts::ARCH {
        "x86_64" => "x64".to_string(),
        "aarch64" => "arm64".to_string(),
        other => other.to_string(),
    }
}
"#
        .to_string(),

        "node:crypto" => RUST_NODE_CRYPTO.to_string(),
        "node:url" => RUST_NODE_URL.to_string(),
        "node:querystring" => RUST_NODE_QUERYSTRING.to_string(),
        "node:buffer" => RUST_NODE_BUFFER.to_string(),

        "node:child_process" => r#"use std::process::Command;

pub fn exec_sync(command: String) -> String {
    let out = if cfg!(windows) {
        Command::new("cmd").args(["/C", &command]).output()
    } else {
        Command::new("sh").args(["-c", &command]).output()
    };
    let out = out.unwrap_or_else(|e| panic!("execSync failed: {}", e));
    String::from_utf8_lossy(&out.stdout).into_owned()
}
pub fn exec_file_sync(file: String, args: Vec<String>) -> String {
    let out = Command::new(&file)
        .args(&args)
        .output()
        .unwrap_or_else(|e| panic!("execFileSync('{}') failed: {}", file, e));
    String::from_utf8_lossy(&out.stdout).into_owned()
}
pub fn spawn_sync_status(file: String, args: Vec<String>) -> i64 {
    Command::new(&file)
        .args(&args)
        .status()
        .ok()
        .and_then(|s| s.code())
        .map(|c| c as i64)
        .unwrap_or(-1)
}
"#
        .to_string(),

        "node:http" => RUST_NODE_HTTP.to_string(),

        "node:net" => format!(
            r#"use std::io::{{Read, Write}};
use std::net::{{IpAddr, Shutdown, TcpStream, ToSocketAddrs}};
use std::time::Duration;

pub fn tcp_send_receive(host: String, port: i64, payload: String) -> Result<String, String> {{
    let addr = format!("{{}}:{{}}", host, port);
    let mut stream = TcpStream::connect(&addr).map_err(|e| e.to_string())?;
    let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
    if !payload.is_empty() {{
        stream.write_all(payload.as_bytes()).map_err(|e| e.to_string())?;
    }}
    let _ = stream.shutdown(Shutdown::Write);
    let mut buf = Vec::new();
    stream.read_to_end(&mut buf).map_err(|e| e.to_string())?;
    Ok(String::from_utf8_lossy(&buf).into_owned())
}}
pub fn tcp_check_open(host: String, port: i64) -> bool {{
    let addr = format!("{{}}:{{}}", host, port);
    let Ok(mut addrs) = addr.to_socket_addrs() else {{ return false; }};
    let Some(sa) = addrs.next() else {{ return false; }};
    TcpStream::connect_timeout(&sa, Duration::from_secs(2)).is_ok()
}}
pub fn {is_ip}(input: String) -> i64 {{
    match input.parse::<IpAddr>() {{
        Ok(IpAddr::V4(_)) => 4,
        Ok(IpAddr::V6(_)) => 6,
        Err(_) => 0,
    }}
}}
pub fn {is_ipv4}(input: String) -> bool {{ {is_ip}(input) == 4 }}
pub fn {is_ipv6}(input: String) -> bool {{ {is_ip}(input) == 6 }}
"#,
            is_ip = to_snake_case("isIP"),
            is_ipv4 = to_snake_case("isIPv4"),
            is_ipv6 = to_snake_case("isIPv6"),
        ),

        "node:dns" => r#"use std::net::ToSocketAddrs;

pub fn lookup_host(hostname: String) -> Result<String, String> {
    let addrs = resolve_all(hostname)?;
    addrs.into_iter().next().ok_or_else(|| "no address found".to_string())
}
pub fn resolve_all(hostname: String) -> Result<Vec<String>, String> {
    let iter = format!("{}:0", hostname)
        .to_socket_addrs()
        .map_err(|e| e.to_string())?;
    let mut out = Vec::new();
    for sa in iter {
        let s = sa.ip().to_string();
        if !out.contains(&s) {
            out.push(s);
        }
    }
    Ok(out)
}
"#
        .to_string(),

        "node:timers" => r#"use std::time::{Duration, SystemTime, UNIX_EPOCH};

pub fn sleep_ms(ms: i64) {
    if ms > 0 {
        std::thread::sleep(Duration::from_millis(ms as u64));
    }
}
pub fn now_ms() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_millis() as i64)
        .unwrap_or(0)
}
"#
        .to_string(),

        "node:util" => format!(
            r#"pub fn {strip}(s: String) -> String {{
    let bytes = s.as_bytes();
    let mut out = String::with_capacity(s.len());
    let mut i = 0usize;
    while i < bytes.len() {{
        if bytes[i] == 0x1b && bytes.get(i + 1) == Some(&b'[') {{
            i += 2;
            while i < bytes.len() && !(bytes[i].is_ascii_alphabetic()) {{
                i += 1;
            }}
            if i < bytes.len() {{ i += 1; }}
            continue;
        }}
        let ch = s[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }}
    out
}}
pub fn format_text(template: String, arg: String) -> String {{
    if template.contains("%s") {{
        template.replacen("%s", &arg, 1)
    }} else {{
        format!("{{}} {{}}", template, arg)
    }}
}}
"#,
            strip = to_snake_case("stripVTControlCharacters"),
        ),

        "node:assert" => r#"pub fn assert_ok(condition: bool, message: String) {
    assert!(condition, "assertion failed: {}", message);
}
pub fn assert_fail(message: String) {
    panic!("assertion failed: {}", message);
}
pub fn strict_equal_text(actual: String, expected: String) {
    assert_eq!(actual, expected);
}
pub fn strict_equal_whole(actual: i64, expected: i64) {
    assert_eq!(actual, expected);
}
pub fn strict_equal_flag(actual: bool, expected: bool) {
    assert_eq!(actual, expected);
}
"#
        .to_string(),

        _ => String::new(),
    }
}

/// Ensures emitted Go symbol names match Clarity's `to_pascal_case` convention.
pub fn go_builtin_ident(name: &str) -> String {
    to_pascal_case(name)
}

const RUST_NODE_CRYPTO: &str = r#"use std::fs::File;
use std::io::Read;

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

fn sha256_bytes(msg: &[u8]) -> [u8; 32] {
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let bit_len = (msg.len() as u64) * 8;
    let mut data = msg.to_vec();
    data.push(0x80);
    while data.len() % 64 != 56 { data.push(0); }
    data.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in data.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([chunk[4*i], chunk[4*i+1], chunk[4*i+2], chunk[4*i+3]]);
        }
        for i in 16..64 {
            let s0 = w[i-15].rotate_right(7) ^ w[i-15].rotate_right(18) ^ (w[i-15] >> 3);
            let s1 = w[i-2].rotate_right(17) ^ w[i-2].rotate_right(19) ^ (w[i-2] >> 10);
            w[i] = w[i-16].wrapping_add(s0).wrapping_add(w[i-7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(SHA256_K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g; g = f; f = e; e = d.wrapping_add(t1);
            d = c; c = b; b = a; a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a); h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c); h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e); h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g); h[7] = h[7].wrapping_add(hh);
    }
    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[4*i..4*i+4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

const SHA512_K: [u64; 80] = [
    0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
    0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
    0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
    0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
    0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
    0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
    0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
    0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
    0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
    0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
    0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
    0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
    0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
    0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
    0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
    0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
    0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
    0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
    0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817,
];

fn sha512_bytes(msg: &[u8]) -> [u8; 64] {
    let mut h: [u64; 8] = [
        0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
        0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179,
    ];
    let bit_len = (msg.len() as u128) * 8;
    let mut data = msg.to_vec();
    data.push(0x80);
    while data.len() % 128 != 112 { data.push(0); }
    data.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in data.chunks_exact(128) {
        let mut w = [0u64; 80];
        for i in 0..16 {
            w[i] = u64::from_be_bytes([
                chunk[8*i], chunk[8*i+1], chunk[8*i+2], chunk[8*i+3],
                chunk[8*i+4], chunk[8*i+5], chunk[8*i+6], chunk[8*i+7],
            ]);
        }
        for i in 16..80 {
            let s0 = w[i-15].rotate_right(1) ^ w[i-15].rotate_right(8) ^ (w[i-15] >> 7);
            let s1 = w[i-2].rotate_right(19) ^ w[i-2].rotate_right(61) ^ (w[i-2] >> 6);
            w[i] = w[i-16].wrapping_add(s0).wrapping_add(w[i-7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..80 {
            let s1 = e.rotate_right(14) ^ e.rotate_right(18) ^ e.rotate_right(41);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(SHA512_K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(28) ^ a.rotate_right(34) ^ a.rotate_right(39);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g; g = f; f = e; e = d.wrapping_add(t1);
            d = c; c = b; b = a; a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a); h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c); h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e); h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g); h[7] = h[7].wrapping_add(hh);
    }
    let mut out = [0u8; 64];
    for (i, word) in h.iter().enumerate() {
        out[8*i..8*i+8].copy_from_slice(&word.to_be_bytes());
    }
    out
}

fn md5_bytes(msg: &[u8]) -> [u8; 16] {
    const S: [u32; 64] = [
        7,12,17,22,7,12,17,22,7,12,17,22,7,12,17,22,
        5,9,14,20,5,9,14,20,5,9,14,20,5,9,14,20,
        4,11,16,23,4,11,16,23,4,11,16,23,4,11,16,23,
        6,10,15,21,6,10,15,21,6,10,15,21,6,10,15,21,
    ];
    const K: [u32; 64] = [
        0xd76aa478,0xe8c7b756,0x242070db,0xc1bdceee,0xf57c0faf,0x4787c62a,0xa8304613,0xfd469501,
        0x698098d8,0x8b44f7af,0xffff5bb1,0x895cd7be,0x6b901122,0xfd987193,0xa679438e,0x49b40821,
        0xf61e2562,0xc040b340,0x265e5a51,0xe9b6c7aa,0xd62f105d,0x02441453,0xd8a1e681,0xe7d3fbc8,
        0x21e1cde6,0xc33707d6,0xf4d50d87,0x455a14ed,0xa9e3e905,0xfcefa3f8,0x676f02d9,0x8d2a4c8a,
        0xfffa3942,0x8771f681,0x6d9d6122,0xfde5380c,0xa4beea44,0x4bdecfa9,0xf6bb4b60,0xbebfbc70,
        0x289b7ec6,0xeaa127fa,0xd4ef3085,0x04881d05,0xd9d4d039,0xe6db99e5,0x1fa27cf8,0xc4ac5665,
        0xf4292244,0x432aff97,0xab9423a7,0xfc93a039,0x655b59c3,0x8f0ccc92,0xffeff47d,0x85845dd1,
        0x6fa87e4f,0xfe2ce6e0,0xa3014314,0x4e0811a1,0xf7537e82,0xbd3af235,0x2ad7d2bb,0xeb86d391,
    ];
    let mut a0: u32 = 0x67452301;
    let mut b0: u32 = 0xefcdab89;
    let mut c0: u32 = 0x98badcfe;
    let mut d0: u32 = 0x10325476;
    let bit_len = (msg.len() as u64).wrapping_mul(8);
    let mut data = msg.to_vec();
    data.push(0x80);
    while data.len() % 64 != 56 { data.push(0); }
    data.extend_from_slice(&bit_len.to_le_bytes());
    for chunk in data.chunks_exact(64) {
        let mut m = [0u32; 16];
        for i in 0..16 {
            m[i] = u32::from_le_bytes([chunk[4*i], chunk[4*i+1], chunk[4*i+2], chunk[4*i+3]]);
        }
        let (mut a, mut b, mut c, mut d) = (a0, b0, c0, d0);
        for i in 0..64 {
            let (f, g) = match i {
                0..=15 => ((b & c) | ((!b) & d), i),
                16..=31 => ((d & b) | ((!d) & c), (5 * i + 1) % 16),
                32..=47 => (b ^ c ^ d, (3 * i + 5) % 16),
                _ => (c ^ (b | (!d)), (7 * i) % 16),
            };
            let f = f.wrapping_add(a).wrapping_add(K[i]).wrapping_add(m[g]);
            a = d; d = c; c = b;
            b = b.wrapping_add(f.rotate_left(S[i]));
        }
        a0 = a0.wrapping_add(a); b0 = b0.wrapping_add(b);
        c0 = c0.wrapping_add(c); d0 = d0.wrapping_add(d);
    }
    let mut out = [0u8; 16];
    out[0..4].copy_from_slice(&a0.to_le_bytes());
    out[4..8].copy_from_slice(&b0.to_le_bytes());
    out[8..12].copy_from_slice(&c0.to_le_bytes());
    out[12..16].copy_from_slice(&d0.to_le_bytes());
    out
}

fn digest_bytes(alg: &str, data: &[u8]) -> Vec<u8> {
    match alg.to_ascii_lowercase().replace('-', "").as_str() {
        "sha512" => sha512_bytes(data).to_vec(),
        "md5" => md5_bytes(data).to_vec(),
        _ => sha256_bytes(data).to_vec(),
    }
}

fn hmac_bytes(alg: &str, key: &[u8], data: &[u8]) -> Vec<u8> {
    let block_size = if alg.to_ascii_lowercase().replace('-', "") == "sha512" { 128 } else { 64 };
    let mut k = if key.len() > block_size { digest_bytes(alg, key) } else { key.to_vec() };
    k.resize(block_size, 0);
    let mut o_pad = vec![0x5cu8; block_size];
    let mut i_pad = vec![0x36u8; block_size];
    for i in 0..block_size {
        o_pad[i] ^= k[i];
        i_pad[i] ^= k[i];
    }
    i_pad.extend_from_slice(data);
    let inner = digest_bytes(alg, &i_pad);
    o_pad.extend_from_slice(&inner);
    digest_bytes(alg, &o_pad)
}

fn encode_hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes { out.push_str(&format!("{:02x}", b)); }
    out
}

fn encode_b64(bytes: &[u8]) -> String {
    const TBL: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity(bytes.len().div_ceil(3) * 4);
    for chunk in bytes.chunks(3) {
        let b0 = chunk[0] as u32;
        let b1 = if chunk.len() > 1 { chunk[1] as u32 } else { 0 };
        let b2 = if chunk.len() > 2 { chunk[2] as u32 } else { 0 };
        let triple = (b0 << 16) | (b1 << 8) | b2;
        out.push(TBL[((triple >> 18) & 63) as usize] as char);
        out.push(TBL[((triple >> 12) & 63) as usize] as char);
        out.push(if chunk.len() > 1 { TBL[((triple >> 6) & 63) as usize] as char } else { '=' });
        out.push(if chunk.len() > 2 { TBL[(triple & 63) as usize] as char } else { '=' });
    }
    out
}

fn fill_random(buf: &mut [u8]) {
    if let Ok(mut f) = File::open("/dev/urandom")
        && f.read_exact(buf).is_ok()
    {
        return;
    }
    let mut state = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos() as u64)
        .unwrap_or(0x9e37_79b9_7f4a_7c15)
        ^ ((std::process::id() as u64) << 32);
    for b in buf.iter_mut() {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        *b = (state >> 56) as u8;
    }
}

pub fn hash_digest(algorithm: String, data: String, encoding: String) -> String {
    let raw = digest_bytes(&algorithm, data.as_bytes());
    if encoding.eq_ignore_ascii_case("base64") { encode_b64(&raw) } else { encode_hex(&raw) }
}
pub fn hmac_digest(algorithm: String, key: String, data: String, encoding: String) -> String {
    let raw = hmac_bytes(&algorithm, key.as_bytes(), data.as_bytes());
    if encoding.eq_ignore_ascii_case("base64") { encode_b64(&raw) } else { encode_hex(&raw) }
}
pub fn sha256_hex(data: String) -> String { encode_hex(&sha256_bytes(data.as_bytes())) }
pub fn sha512_hex(data: String) -> String { encode_hex(&sha512_bytes(data.as_bytes())) }
pub fn md5_hex(data: String) -> String { encode_hex(&md5_bytes(data.as_bytes())) }
pub fn random_uuid() -> String {
    let mut b = [0u8; 16];
    fill_random(&mut b);
    b[6] = (b[6] & 0x0f) | 0x40;
    b[8] = (b[8] & 0x3f) | 0x80;
    format!(
        "{:02x}{:02x}{:02x}{:02x}-{:02x}{:02x}-{:02x}{:02x}-{:02x}{:02x}-{:02x}{:02x}{:02x}{:02x}{:02x}{:02x}",
        b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7], b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]
    )
}
pub fn random_bytes_hex(size: i64) -> String {
    if size <= 0 { return String::new(); }
    let mut buf = vec![0u8; size as usize];
    fill_random(&mut buf);
    encode_hex(&buf)
}
pub fn random_int(min: i64, max: i64) -> i64 {
    if max <= min { return min; }
    let mut b = [0u8; 8];
    fill_random(&mut b);
    let span = (max - min) as u64;
    min + (u64::from_le_bytes(b) % span) as i64
}
pub fn timing_safe_equal(a: String, b: String) -> bool {
    let (ba, bb) = (a.as_bytes(), b.as_bytes());
    if ba.len() != bb.len() { return false; }
    let mut diff = 0u8;
    for (&x, &y) in ba.iter().zip(bb.iter()) { diff |= x ^ y; }
    diff == 0
}
"#;

const RUST_NODE_URL: &str = r#"#[derive(Debug, Clone, PartialEq)]
pub struct ParsedUrl {
    pub href: String,
    pub protocol: String,
    pub host: String,
    pub hostname: String,
    pub port: String,
    pub pathname: String,
    pub search: String,
    pub hash: String,
}

pub fn parse_url(raw: String) -> ParsedUrl {
    let (before_hash, hash) = match raw.find('#') {
        Some(i) => (&raw[..i], raw[i..].to_string()),
        None => (raw.as_str(), String::new()),
    };
    let (before_query, search) = match before_hash.find('?') {
        Some(i) => (&before_hash[..i], before_hash[i..].to_string()),
        None => (before_hash, String::new()),
    };
    let (protocol, rest) = match before_query.find("://") {
        Some(i) => (format!("{}:", &before_query[..i]), &before_query[i + 3..]),
        None => (String::new(), before_query),
    };
    let (host_raw, pathname) = match rest.find('/') {
        Some(i) => (&rest[..i], rest[i..].to_string()),
        None => (rest, "/".to_string()),
    };
    let (hostname, port) = if host_raw.starts_with('[') {
        if let Some(rb) = host_raw.find(']') {
            let p = host_raw[rb + 1..].strip_prefix(':').unwrap_or("");
            (host_raw[..=rb].to_string(), p.to_string())
        } else {
            (host_raw.to_string(), String::new())
        }
    } else if let Some((h, p)) = host_raw.rsplit_once(':') {
        (h.to_string(), p.to_string())
    } else {
        (host_raw.to_string(), String::new())
    };
    let host = host_raw.to_string();
    ParsedUrl {
        href: raw,
        protocol,
        host,
        hostname,
        port,
        pathname,
        search,
        hash,
    }
}

pub fn query_get(raw: String, key: String) -> Option<String> {
    let q = if raw.contains("://") {
        parse_url(raw).search
    } else {
        raw
    };
    let q = q.trim_start_matches('?');
    for pair in q.split('&') {
        if pair.is_empty() { continue; }
        let (k, v) = pair.split_once('=').unwrap_or((pair, ""));
        if decode_uri_component(k.replace('+', " ")) == key {
            return Some(decode_uri_component(v.replace('+', " ")));
        }
    }
    None
}

pub fn file_url_to_path(url: String) -> String {
    decode_uri_component(url.trim_start_matches("file://").to_string())
}

pub fn path_to_file_url(path: String) -> String {
    let abs = std::fs::canonicalize(&path)
        .map(|p| p.to_string_lossy().into_owned())
        .unwrap_or(path);
    format!("file://{}", abs.replace('\\', "/"))
}

pub fn encode_uri_component(s: String) -> String {
    let mut out = String::with_capacity(s.len());
    for b in s.bytes() {
        if b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'!' | b'~' | b'*' | b'\'' | b'(' | b')') {
            out.push(b as char);
        } else {
            out.push_str(&format!("%{:02X}", b));
        }
    }
    out
}

pub fn decode_uri_component(s: String) -> String {
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'%'
            && i + 2 < bytes.len()
            && let Ok(hex) = std::str::from_utf8(&bytes[i + 1..i + 3])
            && let Ok(val) = u8::from_str_radix(hex, 16)
        {
            out.push(val);
            i += 3;
            continue;
        }
        out.push(bytes[i]);
        i += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}
"#;

const RUST_NODE_QUERYSTRING: &str = r#"use std::collections::BTreeMap;

pub fn escape(s: String) -> String {
    let mut out = String::with_capacity(s.len());
    for b in s.bytes() {
        if b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'!' | b'~' | b'*' | b'\'' | b'(' | b')') {
            out.push(b as char);
        } else {
            out.push_str(&format!("%{:02X}", b));
        }
    }
    out
}

pub fn unescape(s: String) -> String {
    let s = s.replace('+', " ");
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'%'
            && i + 2 < bytes.len()
            && let Ok(hex) = std::str::from_utf8(&bytes[i + 1..i + 3])
            && let Ok(val) = u8::from_str_radix(hex, 16)
        {
            out.push(val);
            i += 3;
            continue;
        }
        out.push(bytes[i]);
        i += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}

pub fn parse(qs: String) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for pair in qs.trim_start_matches('?').split('&') {
        if pair.is_empty() { continue; }
        let (k, v) = pair.split_once('=').unwrap_or((pair, ""));
        out.insert(unescape(k.to_string()), unescape(v.to_string()));
    }
    out
}

pub fn stringify(params: BTreeMap<String, String>) -> String {
    params
        .into_iter()
        .map(|(k, v)| format!("{}={}", escape(k), escape(v)))
        .collect::<Vec<_>>()
        .join("&")
}
"#;

const RUST_NODE_BUFFER: &str = r#"pub fn to_base64(s: String) -> String {
    const TBL: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let bytes = s.as_bytes();
    let mut out = String::with_capacity(bytes.len().div_ceil(3) * 4);
    for chunk in bytes.chunks(3) {
        let b0 = chunk[0] as u32;
        let b1 = if chunk.len() > 1 { chunk[1] as u32 } else { 0 };
        let b2 = if chunk.len() > 2 { chunk[2] as u32 } else { 0 };
        let t = (b0 << 16) | (b1 << 8) | b2;
        out.push(TBL[((t >> 18) & 63) as usize] as char);
        out.push(TBL[((t >> 12) & 63) as usize] as char);
        out.push(if chunk.len() > 1 { TBL[((t >> 6) & 63) as usize] as char } else { '=' });
        out.push(if chunk.len() > 2 { TBL[(t & 63) as usize] as char } else { '=' });
    }
    out
}

pub fn from_base64(b64: String) -> String {
    let val = |c: u8| -> Option<u8> {
        match c {
            b'A'..=b'Z' => Some(c - b'A'),
            b'a'..=b'z' => Some(c - b'a' + 26),
            b'0'..=b'9' => Some(c - b'0' + 52),
            b'+' => Some(62),
            b'/' => Some(63),
            _ => None,
        }
    };
    let clean: Vec<u8> = b64.bytes().filter(|b| !b.is_ascii_whitespace()).collect();
    let mut out = Vec::with_capacity(clean.len() * 3 / 4);
    for chunk in clean.chunks(4) {
        if chunk.len() < 2 { break; }
        let c0 = val(chunk[0]).unwrap_or(0) as u32;
        let c1 = val(chunk[1]).unwrap_or(0) as u32;
        let c2 = if chunk.len() > 2 && chunk[2] != b'=' { val(chunk[2]).unwrap_or(0) as u32 } else { 0 };
        let c3 = if chunk.len() > 3 && chunk[3] != b'=' { val(chunk[3]).unwrap_or(0) as u32 } else { 0 };
        let t = (c0 << 18) | (c1 << 12) | (c2 << 6) | c3;
        out.push(((t >> 16) & 0xff) as u8);
        if chunk.len() > 2 && chunk[2] != b'=' { out.push(((t >> 8) & 0xff) as u8); }
        if chunk.len() > 3 && chunk[3] != b'=' { out.push((t & 0xff) as u8); }
    }
    String::from_utf8_lossy(&out).into_owned()
}

pub fn to_hex(s: String) -> String {
    let mut out = String::with_capacity(s.len() * 2);
    for b in s.bytes() { out.push_str(&format!("{:02x}", b)); }
    out
}

pub fn from_hex(hex: String) -> String {
    let bytes = hex.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    let mut i = 0usize;
    while i + 1 < bytes.len() {
        if let Ok(pair) = std::str::from_utf8(&bytes[i..i + 2])
            && let Ok(v) = u8::from_str_radix(pair, 16)
        {
            out.push(v);
        }
        i += 2;
    }
    String::from_utf8_lossy(&out).into_owned()
}

pub fn byte_length(s: String) -> i64 {
    s.len() as i64
}
"#;

const RUST_NODE_HTTP: &str = r#"use std::collections::BTreeMap;
use std::io::{Read, Write};
use std::net::TcpStream;
use std::process::Command;

#[derive(Debug, Clone, PartialEq)]
pub struct HttpResponse {
    pub status: i64,
    pub ok: bool,
    pub body: String,
}

fn decode_chunked(raw: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut i = 0usize;
    while i < raw.len() {
        let Some(rel_end) = raw[i..].windows(2).position(|w| w == b"\r\n") else { break };
        let size_str = std::str::from_utf8(&raw[i..i + rel_end]).unwrap_or("0").split(';').next().unwrap_or("0").trim();
        let Ok(sz) = usize::from_str_radix(size_str, 16) else { break };
        i += rel_end + 2;
        if sz == 0 || i + sz > raw.len() { break; }
        out.extend_from_slice(&raw[i..i + sz]);
        i += sz + 2;
    }
    out
}

fn http_request_plain(method: &str, url: &str, headers: &BTreeMap<String, String>, body: &str) -> Result<HttpResponse, String> {
    if url.starts_with("https://") {
        let mut cmd = Command::new("curl");
        cmd.args(["-sS", "-X", method, "-w", "\n%{http_code}"]);
        for (k, v) in headers {
            cmd.arg("-H").arg(format!("{}: {}", k, v));
        }
        if !body.is_empty() && method != "GET" && method != "HEAD" {
            cmd.args(["--data-raw", body]);
        }
        cmd.arg(url);
        let out = cmd.output().map_err(|e| format!("HTTPS request via curl failed: {}", e))?;
        let text = String::from_utf8_lossy(&out.stdout);
        let (body_part, code_part) = text.rsplit_once('\n').unwrap_or((&text, "0"));
        let status = code_part.trim().parse::<i64>().unwrap_or(0);
        return Ok(HttpResponse { status, ok: (200..300).contains(&status), body: body_part.to_string() });
    }
    let rest = url.strip_prefix("http://").ok_or_else(|| format!("Unsupported URL scheme: {}", url))?;
    let (host_port, path) = match rest.find('/') {
        Some(i) => (&rest[..i], &rest[i..]),
        None => (rest, "/"),
    };
    let dial = if host_port.contains(':') { host_port.to_string() } else { format!("{}:80", host_port) };
    let mut stream = TcpStream::connect(&dial).map_err(|e| e.to_string())?;
    let mut req = format!("{} {} HTTP/1.1\r\nHost: {}\r\nConnection: close\r\n", method, path, host_port);
    for (k, v) in headers {
        req.push_str(&format!("{}: {}\r\n", k, v));
    }
    if !body.is_empty() && method != "GET" && method != "HEAD" {
        req.push_str(&format!("Content-Length: {}\r\n", body.len()));
    }
    req.push_str("\r\n");
    stream.write_all(req.as_bytes()).map_err(|e| e.to_string())?;
    if !body.is_empty() && method != "GET" && method != "HEAD" {
        stream.write_all(body.as_bytes()).map_err(|e| e.to_string())?;
    }
    let mut raw = Vec::new();
    stream.read_to_end(&mut raw).map_err(|e| e.to_string())?;
    let split = raw.windows(4).position(|w| w == b"\r\n\r\n").unwrap_or(raw.len());
    let head_str = String::from_utf8_lossy(&raw[..split]);
    let status = head_str
        .lines()
        .next()
        .and_then(|l| l.split_whitespace().nth(1))
        .and_then(|c| c.parse::<i64>().ok())
        .unwrap_or(0);
    let body_raw = if split + 4 <= raw.len() { &raw[split + 4..] } else { &[] };
    let is_chunked = head_str.to_ascii_lowercase().contains("transfer-encoding: chunked");
    let body_bytes = if is_chunked { decode_chunked(body_raw) } else { body_raw.to_vec() };
    Ok(HttpResponse {
        status,
        ok: (200..300).contains(&status),
        body: String::from_utf8_lossy(&body_bytes).into_owned(),
    })
}

pub fn http_request(method: String, url: String, headers: BTreeMap<String, String>, body: String) -> HttpResponse {
    http_request_plain(&method, &url, &headers, &body)
        .unwrap_or_else(|e| panic!("httpRequest('{}') failed: {}", url, e))
}
pub fn http_get(url: String) -> HttpResponse {
    http_request("GET".to_string(), url, BTreeMap::new(), String::new())
}
pub fn http_post(url: String, body: String, content_type: String) -> HttpResponse {
    let mut headers = BTreeMap::new();
    if !content_type.is_empty() {
        headers.insert("Content-Type".to_string(), content_type);
    }
    http_request("POST".to_string(), url, headers, body)
}
pub fn http_get_text(url: String) -> Result<String, String> {
    let r = http_request_plain("GET", &url, &BTreeMap::new(), "")?;
    if !r.ok {
        return Err(format!("HTTP {}", r.status));
    }
    Ok(r.body)
}
"#;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::codegen::{to_camel_case, to_pascal_case, to_snake_case};

    #[test]
    fn all_node_builtins_align_across_spec_ts_go_and_rust() {
        let builtins = [
            "node:path",
            "node:fs",
            "node:os",
            "node:process",
            "node:crypto",
            "node:url",
            "node:querystring",
            "node:buffer",
            "node:child_process",
            "node:http",
            "node:net",
            "node:dns",
            "node:timers",
            "node:util",
            "node:assert",
        ];

        for canonical in builtins {
            assert_eq!(canonical_node_builtin(canonical), Some(canonical));
            let short = canonical.strip_prefix("node:").unwrap();
            assert_eq!(canonical_node_builtin(short), Some(canonical));

            let spec = node_builtin_spec(canonical, 0)
                .unwrap_or_else(|| panic!("missing spec for {}", canonical));
            let ts = emit_ts_node_builtin(canonical, false);
            let go = emit_go_node_builtin(canonical, spec.module_name, "example.com/app/clarityrt");
            let rs = emit_rs_node_builtin(canonical);

            for rec in &spec.records {
                assert!(
                    ts.contains(&format!("export interface {} {{", rec.name)),
                    "TS {} missing interface {}",
                    canonical,
                    rec.name
                );
                assert!(
                    go.contains(&format!("type {} struct {{", rec.name)),
                    "Go {} missing struct {}",
                    canonical,
                    rec.name
                );
                assert!(
                    rs.contains(&format!("pub struct {} {{", rec.name)),
                    "Rust {} missing struct {}",
                    canonical,
                    rec.name
                );
                for (field, _) in &rec.fields {
                    let ts_f = to_camel_case(field);
                    let go_f = to_pascal_case(field);
                    let rs_f = to_snake_case(field);
                    assert!(
                        ts.contains(&format!("{}:", ts_f)),
                        "TS {} record {} missing field {}",
                        canonical,
                        rec.name,
                        ts_f
                    );
                    assert!(
                        go.contains(&go_f),
                        "Go {} record {} missing field {}",
                        canonical,
                        rec.name,
                        go_f
                    );
                    assert!(
                        rs.contains(&format!("pub {}:", rs_f)),
                        "Rust {} record {} missing field {}",
                        canonical,
                        rec.name,
                        rs_f
                    );
                }
            }

            for func in &spec.functions {
                let ts_fn = to_camel_case(&func.name);
                let go_fn = to_pascal_case(&func.name);
                let rs_fn = to_snake_case(&func.name);
                assert!(
                    ts.contains(&format!("export function {}(", ts_fn)),
                    "TS {} missing function {}",
                    canonical,
                    ts_fn
                );
                assert!(
                    go.contains(&format!("func {}(", go_fn)),
                    "Go {} missing function {}",
                    canonical,
                    go_fn
                );
                assert!(
                    rs.contains(&format!("pub fn {}(", rs_fn)),
                    "Rust {} missing function {}",
                    canonical,
                    rs_fn
                );
            }
        }
    }
}
