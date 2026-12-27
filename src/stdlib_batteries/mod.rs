//! Batteries-included zero-dependency Clarity standard library modules:
//! `clarity:json`, `clarity:sql`, `clarity:http`, `clarity:tls`, `clarity:async`, `clarity:compress`,
//! `clarity:regex`, `clarity:data`, `clarity:kv`, `clarity:media`, `clarity:telemetry`,
//! `clarity:pg`, `clarity:redis`, and `clarity:grpc`.
//!
//! Supported across Clarity's native runtime (`clarity run` / `clarity test` / `clarity compile`)
//! as well as TypeScript (`ts.rs`), Go (`go.rs`), and pure-Rust (`emit_rs_battery_stdlib`).

pub mod go;
pub mod ts;

use std::collections::BTreeMap;

use crate::node_compat::{NodeBuiltinFunc, NodeBuiltinSpec};
use crate::runtime::Value;
use crate::std_pkgs::{
    self, async_rt, compress, data, http, http2, json as std_json, media, protocols,
    regex as std_regex, sql, tls,
};
use crate::types::Type;

pub use go::emit_go_battery_stdlib;
pub use ts::emit_ts_battery_stdlib;

pub fn canonical_battery_stdlib(spec: &str) -> Option<&'static str> {
    match spec.trim() {
        "clarity:json" | "clarity/json" => Some("clarity:json"),
        "clarity:sql" | "clarity/sql" => Some("clarity:sql"),
        "clarity:http" | "clarity/http" => Some("clarity:http"),
        "clarity:tls" | "clarity/tls" => Some("clarity:tls"),
        "clarity:async" | "clarity/async" => Some("clarity:async"),
        "clarity:compress" | "clarity/compress" => Some("clarity:compress"),
        "clarity:regex" | "clarity/regex" => Some("clarity:regex"),
        "clarity:data" | "clarity/data" => Some("clarity:data"),
        "clarity:kv" | "clarity/kv" => Some("clarity:kv"),
        "clarity:media" | "clarity/media" => Some("clarity:media"),
        "clarity:telemetry" | "clarity/telemetry" => Some("clarity:telemetry"),
        "clarity:pg" | "clarity/pg" => Some("clarity:pg"),
        "clarity:redis" | "clarity/redis" => Some("clarity:redis"),
        "clarity:grpc" | "clarity/grpc" => Some("clarity:grpc"),
        _ => None,
    }
}

pub fn battery_stdlib_module_name(canonical: &str) -> Option<&'static str> {
    match canonical {
        "clarity:json" => Some("clarity_std_json"),
        "clarity:sql" => Some("clarity_std_sql"),
        "clarity:http" => Some("clarity_std_http"),
        "clarity:tls" => Some("clarity_std_tls"),
        "clarity:async" => Some("clarity_std_async"),
        "clarity:compress" => Some("clarity_std_compress"),
        "clarity:regex" => Some("clarity_std_regex"),
        "clarity:data" => Some("clarity_std_data"),
        "clarity:kv" => Some("clarity_std_kv"),
        "clarity:media" => Some("clarity_std_media"),
        "clarity:telemetry" => Some("clarity_std_telemetry"),
        "clarity:pg" => Some("clarity_std_pg"),
        "clarity:redis" => Some("clarity_std_redis"),
        "clarity:grpc" => Some("clarity_std_grpc"),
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

fn res(ok: Type) -> Type {
    Type::Result(Box::new(ok), Box::new(Type::Text))
}

fn list(t: Type) -> Type {
    Type::List(Box::new(t))
}

pub fn battery_stdlib_spec(canonical: &str) -> Option<NodeBuiltinSpec> {
    let module_name = battery_stdlib_module_name(canonical)?;
    let canonical_spec = canonical_battery_stdlib(canonical)?;
    let functions = match canonical_spec {
        "clarity:json" => vec![
            f("isValid", &[("raw", Type::Text)], Type::Flag),
            f("compact", &[("raw", Type::Text)], res(Type::Text)),
            f(
                "pretty",
                &[("raw", Type::Text), ("indent", Type::Whole)],
                res(Type::Text),
            ),
            f(
                "getText",
                &[("raw", Type::Text), ("path", Type::Text)],
                res(Type::Text),
            ),
            f(
                "getInt",
                &[("raw", Type::Text), ("path", Type::Text)],
                res(Type::Whole),
            ),
            f(
                "getFloat",
                &[("raw", Type::Text), ("path", Type::Text)],
                res(Type::Decimal),
            ),
            f(
                "getBool",
                &[("raw", Type::Text), ("path", Type::Text)],
                res(Type::Flag),
            ),
            f(
                "getRaw",
                &[("raw", Type::Text), ("path", Type::Text)],
                res(Type::Text),
            ),
            f("keys", &[("raw", Type::Text)], res(list(Type::Text))),
            f("arrayLen", &[("raw", Type::Text)], res(Type::Whole)),
            f(
                "arrayGet",
                &[("raw", Type::Text), ("index", Type::Whole)],
                res(Type::Text),
            ),
            f(
                "objectSet",
                &[
                    ("raw", Type::Text),
                    ("key", Type::Text),
                    ("valueJson", Type::Text),
                ],
                res(Type::Text),
            ),
            f(
                "merge",
                &[("left", Type::Text), ("right", Type::Text)],
                res(Type::Text),
            ),
            f("escapeString", &[("text", Type::Text)], Type::Text),
        ],
        "clarity:sql" => vec![
            f("openMemory", &[], Type::Whole),
            f("openFile", &[("path", Type::Text)], res(Type::Whole)),
            f("close", &[("handle", Type::Whole)], Type::Flag),
            f(
                "exec",
                &[("handle", Type::Whole), ("sql", Type::Text)],
                res(Type::Whole),
            ),
            f(
                "execParams",
                &[
                    ("handle", Type::Whole),
                    ("sql", Type::Text),
                    ("params", list(Type::Text)),
                ],
                res(Type::Whole),
            ),
            f(
                "execScript",
                &[("handle", Type::Whole), ("script", Type::Text)],
                res(Type::Whole),
            ),
            f(
                "queryJson",
                &[("handle", Type::Whole), ("sql", Type::Text)],
                res(Type::Text),
            ),
            f(
                "queryParamsJson",
                &[
                    ("handle", Type::Whole),
                    ("sql", Type::Text),
                    ("params", list(Type::Text)),
                ],
                res(Type::Text),
            ),
            f(
                "queryScalar",
                &[
                    ("handle", Type::Whole),
                    ("sql", Type::Text),
                    ("params", list(Type::Text)),
                ],
                res(Type::Text),
            ),
            f("begin", &[("handle", Type::Whole)], res(Type::Flag)),
            f("commit", &[("handle", Type::Whole)], res(Type::Flag)),
            f("rollback", &[("handle", Type::Whole)], res(Type::Flag)),
            f("checkpoint", &[("handle", Type::Whole)], res(Type::Flag)),
            f(
                "tables",
                &[("handle", Type::Whole)],
                res(list(Type::Text)),
            ),
        ],
        "clarity:http" => vec![
            f("routerNew", &[], Type::Whole),
            f(
                "routerAdd",
                &[
                    ("router", Type::Whole),
                    ("method", Type::Text),
                    ("pattern", Type::Text),
                    ("status", Type::Whole),
                    ("contentType", Type::Text),
                    ("bodyTemplate", Type::Text),
                ],
                Type::Flag,
            ),
            f(
                "routerDispatch",
                &[
                    ("router", Type::Whole),
                    ("method", Type::Text),
                    ("url", Type::Text),
                    ("body", Type::Text),
                ],
                Type::Text,
            ),
            f("routerClose", &[("router", Type::Whole)], Type::Flag),
            f(
                "matchRoute",
                &[("pattern", Type::Text), ("url", Type::Text)],
                Type::Text,
            ),
            f("parseQuery", &[("url", Type::Text)], Type::Text),
            f(
                "serverStart",
                &[
                    ("router", Type::Whole),
                    ("addr", Type::Text),
                    ("maxRequests", Type::Whole),
                ],
                res(Type::Text),
            ),
            f(
                "httpsServerStart",
                &[
                    ("router", Type::Whole),
                    ("addr", Type::Text),
                    ("maxRequests", Type::Whole),
                ],
                res(Type::Text),
            ),
            f(
                "h2ServerStart",
                &[
                    ("router", Type::Whole),
                    ("addr", Type::Text),
                    ("maxStreams", Type::Whole),
                ],
                res(Type::Text),
            ),
            f(
                "h2Request",
                &[
                    ("addr", Type::Text),
                    ("method", Type::Text),
                    ("path", Type::Text),
                    ("headersJson", Type::Text),
                    ("body", Type::Text),
                ],
                res(Type::Text),
            ),
            f(
                "h2sServerStart",
                &[
                    ("router", Type::Whole),
                    ("addr", Type::Text),
                    ("maxStreams", Type::Whole),
                ],
                res(Type::Text),
            ),
            f(
                "h2sRequest",
                &[
                    ("addr", Type::Text),
                    ("method", Type::Text),
                    ("path", Type::Text),
                    ("headersJson", Type::Text),
                    ("body", Type::Text),
                ],
                res(Type::Text),
            ),
            f(
                "h2sRequestVerified",
                &[
                    ("addr", Type::Text),
                    ("method", Type::Text),
                    ("path", Type::Text),
                    ("headersJson", Type::Text),
                    ("body", Type::Text),
                    ("caPem", Type::Text),
                ],
                res(Type::Text),
            ),
            f(
                "h2FrameEncode",
                &[
                    ("frameType", Type::Whole),
                    ("flags", Type::Whole),
                    ("streamId", Type::Whole),
                    ("payloadB64", Type::Text),
                ],
                res(Type::Text),
            ),
            f("h2FrameDecode", &[("frameB64", Type::Text)], res(Type::Text)),
            f("hpackEncode", &[("headersJson", Type::Text)], res(Type::Text)),
            f("hpackDecode", &[("blockB64", Type::Text)], res(Type::Text)),
            f(
                "fetch",
                &[
                    ("method", Type::Text),
                    ("url", Type::Text),
                    ("body", Type::Text),
                    ("headersJson", Type::Text),
                ],
                res(Type::Text),
            ),
            f("get", &[("url", Type::Text)], res(Type::Text)),
            f(
                "postJson",
                &[("url", Type::Text), ("bodyJson", Type::Text)],
                res(Type::Text),
            ),
            f(
                "jsonRpcRequest",
                &[
                    ("id", Type::Whole),
                    ("method", Type::Text),
                    ("paramsJson", Type::Text),
                ],
                Type::Text,
            ),
            f(
                "jsonRpcOk",
                &[("id", Type::Whole), ("resultJson", Type::Text)],
                Type::Text,
            ),
            f(
                "jsonRpcError",
                &[
                    ("id", Type::Whole),
                    ("code", Type::Whole),
                    ("message", Type::Text),
                ],
                Type::Text,
            ),
        ],
        "clarity:tls" => vec![
            f(
                "connect",
                &[("host", Type::Text), ("port", Type::Whole), ("alpn", Type::Text)],
                res(Type::Whole),
            ),
            f(
                "connectVerified",
                &[
                    ("host", Type::Text),
                    ("port", Type::Whole),
                    ("alpn", Type::Text),
                    ("caPem", Type::Text),
                ],
                res(Type::Whole),
            ),
            f(
                "httpsFetchVerified",
                &[
                    ("method", Type::Text),
                    ("url", Type::Text),
                    ("body", Type::Text),
                    ("headersJson", Type::Text),
                    ("caPem", Type::Text),
                ],
                res(Type::Text),
            ),
            f(
                "verifyCertChain",
                &[
                    ("chainPem", Type::Text),
                    ("caPem", Type::Text),
                    ("hostname", Type::Text),
                ],
                res(Type::Text),
            ),
            f(
                "aes128GcmSeal",
                &[
                    ("keyHex", Type::Text),
                    ("nonceHex", Type::Text),
                    ("aad", Type::Text),
                    ("plaintext", Type::Text),
                ],
                res(Type::Text),
            ),
            f(
                "aes128GcmOpen",
                &[
                    ("keyHex", Type::Text),
                    ("nonceHex", Type::Text),
                    ("aad", Type::Text),
                    ("ciphertextB64", Type::Text),
                ],
                res(Type::Text),
            ),
            f(
                "aes256GcmSeal",
                &[
                    ("keyHex", Type::Text),
                    ("nonceHex", Type::Text),
                    ("aad", Type::Text),
                    ("plaintext", Type::Text),
                ],
                res(Type::Text),
            ),
            f(
                "aes256GcmOpen",
                &[
                    ("keyHex", Type::Text),
                    ("nonceHex", Type::Text),
                    ("aad", Type::Text),
                    ("ciphertextB64", Type::Text),
                ],
                res(Type::Text),
            ),
            f(
                "connectMtls",
                &[
                    ("host", Type::Text),
                    ("port", Type::Whole),
                    ("alpn", Type::Text),
                    ("caPem", Type::Text),
                    ("clientCertPem", Type::Text),
                    ("clientKeyPem", Type::Text),
                ],
                res(Type::Whole),
            ),
            f(
                "httpsFetchMtls",
                &[
                    ("method", Type::Text),
                    ("url", Type::Text),
                    ("body", Type::Text),
                    ("headersJson", Type::Text),
                    ("caPem", Type::Text),
                    ("clientCertPem", Type::Text),
                    ("clientKeyPem", Type::Text),
                ],
                res(Type::Text),
            ),
            f(
                "checkRevocation",
                &[
                    ("leafPem", Type::Text),
                    ("issuerPem", Type::Text),
                    ("source", Type::Text),
                ],
                res(Type::Text),
            ),
            f(
                "send",
                &[("handle", Type::Whole), ("text", Type::Text)],
                res(Type::Whole),
            ),
            f("recv", &[("handle", Type::Whole)], res(Type::Text)),
            f("close", &[("handle", Type::Whole)], Type::Flag),
            f(
                "mockServerStart",
                &[
                    ("addr", Type::Text),
                    ("responsePrefix", Type::Text),
                    ("maxConns", Type::Whole),
                ],
                res(Type::Text),
            ),
            f(
                "httpsServerStart",
                &[
                    ("router", Type::Whole),
                    ("addr", Type::Text),
                    ("maxRequests", Type::Whole),
                ],
                res(Type::Text),
            ),
            f(
                "httpsFetch",
                &[
                    ("method", Type::Text),
                    ("url", Type::Text),
                    ("body", Type::Text),
                    ("headersJson", Type::Text),
                ],
                res(Type::Text),
            ),
            f("x25519Keypair", &[], Type::Text),
            f(
                "x25519Shared",
                &[("secretHex", Type::Text), ("peerPublicHex", Type::Text)],
                res(Type::Text),
            ),
            f(
                "chacha20Seal",
                &[
                    ("keyHex", Type::Text),
                    ("nonceHex", Type::Text),
                    ("aad", Type::Text),
                    ("plaintext", Type::Text),
                ],
                res(Type::Text),
            ),
            f(
                "chacha20Open",
                &[
                    ("keyHex", Type::Text),
                    ("nonceHex", Type::Text),
                    ("aad", Type::Text),
                    ("ciphertextB64", Type::Text),
                ],
                res(Type::Text),
            ),
        ],
        "clarity:async" => vec![
            f("setDeterministic", &[("enabled", Type::Flag)], Type::Flag),
            f("isDeterministic", &[], Type::Flag),
            f("nowMs", &[], Type::Whole),
            f("advanceClock", &[("ms", Type::Whole)], Type::Whole),
            f("sleep", &[("ms", Type::Whole)], Type::Whole),
            f(
                "raceTwo",
                &[
                    ("labelA", Type::Text),
                    ("delayA", Type::Whole),
                    ("labelB", Type::Text),
                    ("delayB", Type::Whole),
                ],
                Type::Text,
            ),
            f(
                "raceWithTimeout",
                &[
                    ("labels", list(Type::Text)),
                    ("delays", list(Type::Whole)),
                    ("timeoutMs", Type::Whole),
                ],
                res(Type::Text),
            ),
            f(
                "parallelAll",
                &[
                    ("labels", list(Type::Text)),
                    ("delays", list(Type::Whole)),
                ],
                list(Type::Text),
            ),
        ],
        "clarity:compress" => vec![
            f("gzipText", &[("text", Type::Text)], Type::Text),
            f("gunzipText", &[("b64", Type::Text)], res(Type::Text)),
            f("zlibText", &[("text", Type::Text)], Type::Text),
            f("unzlibText", &[("b64", Type::Text)], res(Type::Text)),
            f("lz4Text", &[("text", Type::Text)], Type::Text),
            f("unlz4Text", &[("b64", Type::Text)], res(Type::Text)),
            f("zstdText", &[("text", Type::Text)], Type::Text),
            f("unzstdText", &[("b64", Type::Text)], res(Type::Text)),
            f("snappyText", &[("text", Type::Text)], Type::Text),
            f("unsnappyText", &[("b64", Type::Text)], res(Type::Text)),
            f(
                "tarPack",
                &[
                    ("names", list(Type::Text)),
                    ("contents", list(Type::Text)),
                ],
                Type::Text,
            ),
            f("tarList", &[("b64", Type::Text)], res(list(Type::Text))),
            f(
                "tarRead",
                &[("b64", Type::Text), ("name", Type::Text)],
                res(Type::Text),
            ),
            f(
                "zipPack",
                &[
                    ("names", list(Type::Text)),
                    ("contents", list(Type::Text)),
                ],
                Type::Text,
            ),
            f("zipList", &[("b64", Type::Text)], res(list(Type::Text))),
            f(
                "zipRead",
                &[("b64", Type::Text), ("name", Type::Text)],
                res(Type::Text),
            ),
        ],
        "clarity:regex" => vec![
            f(
                "isMatch",
                &[("pattern", Type::Text), ("text", Type::Text)],
                res(Type::Flag),
            ),
            f(
                "find",
                &[("pattern", Type::Text), ("text", Type::Text)],
                res(Type::Optional(Box::new(Type::Text))),
            ),
            f(
                "findAll",
                &[("pattern", Type::Text), ("text", Type::Text)],
                res(list(Type::Text)),
            ),
            f(
                "captures",
                &[("pattern", Type::Text), ("text", Type::Text)],
                res(list(Type::Text)),
            ),
            f(
                "replaceAll",
                &[
                    ("pattern", Type::Text),
                    ("text", Type::Text),
                    ("replacement", Type::Text),
                ],
                res(Type::Text),
            ),
            f(
                "split",
                &[("pattern", Type::Text), ("text", Type::Text)],
                res(list(Type::Text)),
            ),
        ],
        "clarity:data" => vec![
            f("tomlParse", &[("input", Type::Text)], res(Type::Text)),
            f("tomlStringify", &[("json", Type::Text)], res(Type::Text)),
            f("yamlParse", &[("input", Type::Text)], res(Type::Text)),
            f("yamlStringify", &[("json", Type::Text)], res(Type::Text)),
            f("csvParse", &[("input", Type::Text)], Type::Text),
            f("csvStringify", &[("json", Type::Text)], res(Type::Text)),
            f("base64Encode", &[("text", Type::Text)], Type::Text),
            f("base64Decode", &[("b64", Type::Text)], res(Type::Text)),
            f("hexEncode", &[("text", Type::Text)], Type::Text),
            f("hexDecode", &[("hex", Type::Text)], res(Type::Text)),
            f("sha256", &[("text", Type::Text)], Type::Text),
            f(
                "hmacSha256",
                &[("key", Type::Text), ("message", Type::Text)],
                Type::Text,
            ),
            f("blake3", &[("text", Type::Text)], Type::Text),
            f("crc32", &[("text", Type::Text)], Type::Whole),
            f(
                "diffLines",
                &[("left", Type::Text), ("right", Type::Text)],
                Type::Text,
            ),
            f(
                "fuzzyScore",
                &[("query", Type::Text), ("candidate", Type::Text)],
                Type::Whole,
            ),
            f(
                "fuzzyFilter",
                &[("query", Type::Text), ("candidates", list(Type::Text))],
                list(Type::Text),
            ),
            f("cborEncode", &[("json", Type::Text)], res(Type::Text)),
            f("cborDecode", &[("b64", Type::Text)], res(Type::Text)),
            f("msgpackEncode", &[("json", Type::Text)], res(Type::Text)),
            f("msgpackDecode", &[("b64", Type::Text)], res(Type::Text)),
            f("markdownToHtml", &[("input", Type::Text)], Type::Text),
            f(
                "highlightCode",
                &[("lang", Type::Text), ("code", Type::Text)],
                Type::Text,
            ),
        ],
        "clarity:kv" => vec![
            f("openMemory", &[], Type::Whole),
            f("openFile", &[("path", Type::Text)], res(Type::Whole)),
            f(
                "set",
                &[
                    ("handle", Type::Whole),
                    ("key", Type::Text),
                    ("value", Type::Text),
                ],
                Type::Flag,
            ),
            f(
                "put",
                &[
                    ("handle", Type::Whole),
                    ("key", Type::Text),
                    ("value", Type::Text),
                ],
                Type::Flag,
            ),
            f(
                "setEx",
                &[
                    ("handle", Type::Whole),
                    ("key", Type::Text),
                    ("value", Type::Text),
                    ("ttlMs", Type::Whole),
                ],
                Type::Flag,
            ),
            f(
                "get",
                &[("handle", Type::Whole), ("key", Type::Text)],
                Type::Optional(Box::new(Type::Text)),
            ),
            f(
                "delete",
                &[("handle", Type::Whole), ("key", Type::Text)],
                Type::Flag,
            ),
            f(
                "incr",
                &[
                    ("handle", Type::Whole),
                    ("key", Type::Text),
                    ("delta", Type::Whole),
                ],
                Type::Whole,
            ),
            f(
                "prefixScan",
                &[("handle", Type::Whole), ("prefix", Type::Text)],
                list(Type::Text),
            ),
            f("close", &[("handle", Type::Whole)], Type::Flag),
        ],
        "clarity:media" => vec![
            f(
                "imageCreate",
                &[
                    ("width", Type::Whole),
                    ("height", Type::Whole),
                    ("bgHex", Type::Text),
                ],
                Type::Whole,
            ),
            f(
                "imageFillRect",
                &[
                    ("handle", Type::Whole),
                    ("x", Type::Whole),
                    ("y", Type::Whole),
                    ("w", Type::Whole),
                    ("h", Type::Whole),
                    ("hex", Type::Text),
                ],
                Type::Flag,
            ),
            f(
                "imageDrawLine",
                &[
                    ("handle", Type::Whole),
                    ("x0", Type::Whole),
                    ("y0", Type::Whole),
                    ("x1", Type::Whole),
                    ("y1", Type::Whole),
                    ("hex", Type::Text),
                ],
                Type::Flag,
            ),
            f(
                "imageFillCircle",
                &[
                    ("handle", Type::Whole),
                    ("cx", Type::Whole),
                    ("cy", Type::Whole),
                    ("r", Type::Whole),
                    ("hex", Type::Text),
                ],
                Type::Flag,
            ),
            f(
                "imageDrawText",
                &[
                    ("handle", Type::Whole),
                    ("x", Type::Whole),
                    ("y", Type::Whole),
                    ("text", Type::Text),
                    ("hex", Type::Text),
                    ("scale", Type::Whole),
                ],
                Type::Flag,
            ),
            f("imageEncodePng", &[("handle", Type::Whole)], res(Type::Text)),
            f("imageEncodeSvg", &[("handle", Type::Whole)], res(Type::Text)),
            f("imageClose", &[("handle", Type::Whole)], Type::Flag),
            f(
                "audioSineWav",
                &[
                    ("freqHz", Type::Decimal),
                    ("durationMs", Type::Whole),
                    ("sampleRate", Type::Whole),
                ],
                Type::Text,
            ),
            f(
                "audioSquareWav",
                &[
                    ("freqHz", Type::Decimal),
                    ("durationMs", Type::Whole),
                    ("sampleRate", Type::Whole),
                ],
                Type::Text,
            ),
            f(
                "rgbToHex",
                &[("r", Type::Whole), ("g", Type::Whole), ("b", Type::Whole)],
                Type::Text,
            ),
            f("hexToRgb", &[("hex", Type::Text)], Type::Text),
            f(
                "hslToHex",
                &[
                    ("h", Type::Decimal),
                    ("s", Type::Decimal),
                    ("l", Type::Decimal),
                ],
                Type::Text,
            ),
            f(
                "blendHex",
                &[("a", Type::Text), ("b", Type::Text), ("t", Type::Decimal)],
                Type::Text,
            ),
            f(
                "contrastRatio",
                &[("a", Type::Text), ("b", Type::Text)],
                Type::Decimal,
            ),
            f("sin", &[("x", Type::Decimal)], Type::Decimal),
            f("cos", &[("x", Type::Decimal)], Type::Decimal),
            f("tan", &[("x", Type::Decimal)], Type::Decimal),
            f("sqrt", &[("x", Type::Decimal)], Type::Decimal),
            f(
                "pow",
                &[("x", Type::Decimal), ("y", Type::Decimal)],
                Type::Decimal,
            ),
            f("ln", &[("x", Type::Decimal)], Type::Decimal),
            f("exp", &[("x", Type::Decimal)], Type::Decimal),
        ],
        "clarity:telemetry" => vec![
            f(
                "spanStart",
                &[
                    ("name", Type::Text),
                    ("parentId", Type::Whole),
                    ("attrsJson", Type::Text),
                ],
                Type::Whole,
            ),
            f(
                "spanEnd",
                &[("spanId", Type::Whole), ("status", Type::Text)],
                Type::Flag,
            ),
            f("spansExportJson", &[], Type::Text),
            f(
                "counterInc",
                &[("name", Type::Text), ("delta", Type::Decimal)],
                Type::Decimal,
            ),
            f(
                "gaugeSet",
                &[("name", Type::Text), ("value", Type::Decimal)],
                Type::Decimal,
            ),
            f(
                "histogramObserve",
                &[("name", Type::Text), ("value", Type::Decimal)],
                Type::Whole,
            ),
            f("exportPrometheus", &[], Type::Text),
            f("reset", &[], Type::Flag),
        ],
        "clarity:pg" => vec![
            f(
                "connect",
                &[
                    ("host", Type::Text),
                    ("port", Type::Whole),
                    ("user", Type::Text),
                    ("database", Type::Text),
                    ("password", Type::Text),
                ],
                res(Type::Whole),
            ),
            f(
                "queryJson",
                &[("handle", Type::Whole), ("sql", Type::Text)],
                res(Type::Text),
            ),
            f(
                "exec",
                &[("handle", Type::Whole), ("sql", Type::Text)],
                res(Type::Whole),
            ),
            f("close", &[("handle", Type::Whole)], Type::Flag),
            f(
                "encodeStartup",
                &[("user", Type::Text), ("database", Type::Text)],
                Type::Text,
            ),
            f("encodeQuery", &[("sql", Type::Text)], Type::Text),
            f(
                "mockServerStart",
                &[
                    ("addr", Type::Text),
                    ("sqlHandle", Type::Whole),
                    ("maxQueries", Type::Whole),
                ],
                res(Type::Text),
            ),
            f(
                "mockServerStartScram",
                &[
                    ("addr", Type::Text),
                    ("sqlHandle", Type::Whole),
                    ("password", Type::Text),
                    ("maxQueries", Type::Whole),
                ],
                res(Type::Text),
            ),
            f(
                "pbkdf2Sha256",
                &[
                    ("password", Type::Text),
                    ("salt", Type::Text),
                    ("iterations", Type::Whole),
                ],
                Type::Text,
            ),
        ],
        "clarity:redis" => vec![
            f(
                "connect",
                &[("host", Type::Text), ("port", Type::Whole)],
                res(Type::Whole),
            ),
            f("ping", &[("handle", Type::Whole)], res(Type::Text)),
            f(
                "set",
                &[
                    ("handle", Type::Whole),
                    ("key", Type::Text),
                    ("value", Type::Text),
                ],
                res(Type::Flag),
            ),
            f(
                "put",
                &[
                    ("handle", Type::Whole),
                    ("key", Type::Text),
                    ("value", Type::Text),
                ],
                res(Type::Flag),
            ),
            f(
                "setEx",
                &[
                    ("handle", Type::Whole),
                    ("key", Type::Text),
                    ("value", Type::Text),
                    ("ttlSec", Type::Whole),
                ],
                res(Type::Flag),
            ),
            f(
                "get",
                &[("handle", Type::Whole), ("key", Type::Text)],
                res(Type::Optional(Box::new(Type::Text))),
            ),
            f(
                "del",
                &[("handle", Type::Whole), ("key", Type::Text)],
                res(Type::Whole),
            ),
            f(
                "incr",
                &[("handle", Type::Whole), ("key", Type::Text)],
                res(Type::Whole),
            ),
            f(
                "hset",
                &[
                    ("handle", Type::Whole),
                    ("key", Type::Text),
                    ("field", Type::Text),
                    ("value", Type::Text),
                ],
                res(Type::Whole),
            ),
            f(
                "hget",
                &[
                    ("handle", Type::Whole),
                    ("key", Type::Text),
                    ("field", Type::Text),
                ],
                res(Type::Optional(Box::new(Type::Text))),
            ),
            f(
                "lpush",
                &[
                    ("handle", Type::Whole),
                    ("key", Type::Text),
                    ("value", Type::Text),
                ],
                res(Type::Whole),
            ),
            f(
                "lrange",
                &[
                    ("handle", Type::Whole),
                    ("key", Type::Text),
                    ("start", Type::Whole),
                    ("stop", Type::Whole),
                ],
                res(list(Type::Text)),
            ),
            f(
                "command",
                &[("handle", Type::Whole), ("args", list(Type::Text))],
                res(Type::Text),
            ),
            f("close", &[("handle", Type::Whole)], Type::Flag),
            f("encodeResp", &[("parts", list(Type::Text))], Type::Text),
            f("decodeResp", &[("raw", Type::Text)], res(Type::Text)),
            f(
                "mockServerStart",
                &[("addr", Type::Text), ("maxCommands", Type::Whole)],
                res(Type::Text),
            ),
        ],
        "clarity:grpc" => vec![
            f("protoEncode", &[("json", Type::Text)], res(Type::Text)),
            f("protoDecode", &[("b64", Type::Text)], res(Type::Text)),
            f(
                "frameEncode",
                &[("payloadB64", Type::Text), ("compressed", Type::Flag)],
                res(Type::Text),
            ),
            f("frameDecode", &[("frameB64", Type::Text)], res(Type::Text)),
            f("serviceNew", &[("name", Type::Text)], Type::Whole),
            f(
                "serviceAddMethod",
                &[
                    ("handle", Type::Whole),
                    ("method", Type::Text),
                    ("responseTemplate", Type::Text),
                ],
                Type::Flag,
            ),
            f(
                "callLoopback",
                &[
                    ("handle", Type::Whole),
                    ("method", Type::Text),
                    ("requestJson", Type::Text),
                ],
                Type::Text,
            ),
            f(
                "serverStart",
                &[
                    ("handle", Type::Whole),
                    ("addr", Type::Text),
                    ("maxRequests", Type::Whole),
                ],
                res(Type::Text),
            ),
            f(
                "callTcp",
                &[
                    ("addr", Type::Text),
                    ("service", Type::Text),
                    ("method", Type::Text),
                    ("requestJson", Type::Text),
                ],
                res(Type::Text),
            ),
            f(
                "h2ServerStart",
                &[
                    ("handle", Type::Whole),
                    ("addr", Type::Text),
                    ("maxRequests", Type::Whole),
                ],
                res(Type::Text),
            ),
            f(
                "callH2",
                &[
                    ("addr", Type::Text),
                    ("service", Type::Text),
                    ("method", Type::Text),
                    ("requestJson", Type::Text),
                ],
                res(Type::Text),
            ),
            f("serviceClose", &[("handle", Type::Whole)], Type::Flag),
        ],
        _ => return None,
    };

    Some(NodeBuiltinSpec {
        canonical_spec,
        module_name,
        records: Vec::new(),
        functions,
    })
}

// ============================================================================
// Clarity Native In-Process Runtime Dispatcher
// ============================================================================

fn arg_str(args: &[Value], i: usize) -> String {
    match args.get(i) {
        Some(Value::Text(s)) => s.clone(),
        Some(other) => other.to_string(),
        None => String::new(),
    }
}

fn arg_int(args: &[Value], i: usize) -> i64 {
    match args.get(i) {
        Some(Value::Int(n)) => *n,
        Some(Value::Float(f)) => *f as i64,
        _ => 0,
    }
}

fn arg_float(args: &[Value], i: usize) -> f64 {
    match args.get(i) {
        Some(Value::Float(f)) => *f,
        Some(Value::Int(n)) => *n as f64,
        _ => 0.0,
    }
}

fn arg_bool(args: &[Value], i: usize) -> bool {
    matches!(args.get(i), Some(Value::Bool(true)))
}

fn arg_str_list(args: &[Value], i: usize) -> Vec<String> {
    match args.get(i) {
        Some(Value::List(items)) => items
            .iter()
            .map(|v| match v {
                Value::Text(s) => s.clone(),
                other => other.to_string(),
            })
            .collect(),
        _ => Vec::new(),
    }
}

fn arg_int_list(args: &[Value], i: usize) -> Vec<i64> {
    match args.get(i) {
        Some(Value::List(items)) => items
            .iter()
            .map(|v| match v {
                Value::Int(n) => *n,
                Value::Float(f) => *f as i64,
                _ => 0,
            })
            .collect(),
        _ => Vec::new(),
    }
}

fn to_res(r: Result<Value, String>) -> Value {
    match r {
        Ok(v) => Value::Ok(Box::new(v)),
        Err(e) => Value::Err(Box::new(Value::Text(e))),
    }
}

fn str_list_val(xs: Vec<String>) -> Value {
    Value::List(xs.into_iter().map(Value::Text).collect())
}

pub fn eval_clarity_battery(canonical: &str, name: &str, args: Vec<Value>) -> Result<Value, String> {
    match canonical {
        "clarity:json" => match name {
            "isValid" => Ok(Value::Bool(std_json::is_valid(&arg_str(&args, 0)))),
            "compact" => Ok(to_res(
                std_json::normalize_compact(&arg_str(&args, 0)).map(Value::Text),
            )),
            "pretty" => Ok(to_res(
                std_json::normalize_pretty(&arg_str(&args, 0), arg_int(&args, 1)).map(Value::Text),
            )),
            "getText" => Ok(to_res(
                std_json::get_text(&arg_str(&args, 0), &arg_str(&args, 1)).map(Value::Text),
            )),
            "getInt" => Ok(to_res(
                std_json::get_int(&arg_str(&args, 0), &arg_str(&args, 1)).map(Value::Int),
            )),
            "getFloat" => Ok(to_res(
                std_json::get_float(&arg_str(&args, 0), &arg_str(&args, 1)).map(Value::Float),
            )),
            "getBool" => Ok(to_res(
                std_json::get_bool(&arg_str(&args, 0), &arg_str(&args, 1)).map(Value::Bool),
            )),
            "getRaw" => Ok(to_res(
                std_json::get_raw(&arg_str(&args, 0), &arg_str(&args, 1)).map(Value::Text),
            )),
            "keys" => Ok(to_res(
                std_json::keys(&arg_str(&args, 0)).map(str_list_val),
            )),
            "arrayLen" => Ok(to_res(
                std_json::array_len(&arg_str(&args, 0)).map(Value::Int),
            )),
            "arrayGet" => Ok(to_res(
                std_json::array_get(&arg_str(&args, 0), arg_int(&args, 1)).map(Value::Text),
            )),
            "objectSet" => Ok(to_res(
                std_json::object_set(&arg_str(&args, 0), &arg_str(&args, 1), &arg_str(&args, 2))
                    .map(Value::Text),
            )),
            "merge" => Ok(to_res(
                std_json::merge_objects(&arg_str(&args, 0), &arg_str(&args, 1)).map(Value::Text),
            )),
            "escapeString" => Ok(Value::Text(std_json::escape_json_str(&arg_str(&args, 0)))),
            other => Err(format!("unknown clarity:json function '{other}'")),
        },
        "clarity:sql" => match name {
            "openMemory" => Ok(Value::Int(sql::open_memory())),
            "openFile" => Ok(to_res(sql::open_file(&arg_str(&args, 0)).map(Value::Int))),
            "close" => Ok(Value::Bool(sql::close(arg_int(&args, 0)))),
            "exec" => Ok(to_res(
                sql::exec(arg_int(&args, 0), &arg_str(&args, 1), &[]).map(Value::Int),
            )),
            "execParams" => Ok(to_res(
                sql::exec(
                    arg_int(&args, 0),
                    &arg_str(&args, 1),
                    &arg_str_list(&args, 2),
                )
                .map(Value::Int),
            )),
            "execScript" => Ok(to_res(
                sql::exec_script(arg_int(&args, 0), &arg_str(&args, 1)).map(Value::Int),
            )),
            "queryJson" => Ok(to_res(
                sql::query_json(arg_int(&args, 0), &arg_str(&args, 1), &[]).map(Value::Text),
            )),
            "queryParamsJson" => Ok(to_res(
                sql::query_json(
                    arg_int(&args, 0),
                    &arg_str(&args, 1),
                    &arg_str_list(&args, 2),
                )
                .map(Value::Text),
            )),
            "queryScalar" => Ok(to_res(
                sql::query_scalar(
                    arg_int(&args, 0),
                    &arg_str(&args, 1),
                    &arg_str_list(&args, 2),
                )
                .map(Value::Text),
            )),
            "begin" => Ok(to_res(sql::begin(arg_int(&args, 0)).map(|_| Value::Bool(true)))),
            "commit" => Ok(to_res(sql::commit(arg_int(&args, 0)).map(|_| Value::Bool(true)))),
            "rollback" => Ok(to_res(
                sql::rollback(arg_int(&args, 0)).map(|_| Value::Bool(true)),
            )),
            "checkpoint" => Ok(to_res(sql::checkpoint(arg_int(&args, 0)).map(Value::Bool))),
            "tables" => Ok(to_res(
                sql::table_names(arg_int(&args, 0)).map(str_list_val),
            )),
            other => Err(format!("unknown clarity:sql function '{other}'")),
        },
        "clarity:http" => match name {
            "routerNew" => Ok(Value::Int(http::router_new())),
            "routerAdd" => Ok(Value::Bool(http::router_add(
                arg_int(&args, 0),
                &arg_str(&args, 1),
                &arg_str(&args, 2),
                arg_int(&args, 3),
                &arg_str(&args, 4),
                &arg_str(&args, 5),
            ))),
            "routerDispatch" => Ok(Value::Text(http::router_dispatch_json(
                arg_int(&args, 0),
                &arg_str(&args, 1),
                &arg_str(&args, 2),
                &arg_str(&args, 3),
            ))),
            "routerClose" => Ok(Value::Bool(http::router_close(arg_int(&args, 0)))),
            "matchRoute" => Ok(Value::Text(http::match_route_json(
                &arg_str(&args, 0),
                &arg_str(&args, 1),
            ))),
            "parseQuery" => Ok(Value::Text(http::parse_query_json(&arg_str(&args, 0)))),
            "serverStart" => Ok(to_res(
                http::server_start(arg_int(&args, 0), &arg_str(&args, 1), arg_int(&args, 2))
                    .map(Value::Text),
            )),
            "httpsServerStart" => Ok(to_res(
                tls::https_server_start(arg_int(&args, 0), &arg_str(&args, 1), arg_int(&args, 2))
                    .map(Value::Text),
            )),
            "h2ServerStart" => Ok(to_res(
                http2::h2_server_start(arg_int(&args, 0), &arg_str(&args, 1), arg_int(&args, 2))
                    .map(Value::Text),
            )),
            "h2Request" => Ok(to_res(
                http2::h2_request_json(
                    &arg_str(&args, 0),
                    &arg_str(&args, 1),
                    &arg_str(&args, 2),
                    &arg_str(&args, 3),
                    &arg_str(&args, 4),
                )
                .map(Value::Text),
            )),
            "h2sServerStart" => Ok(to_res(
                http2::h2s_server_start(arg_int(&args, 0), &arg_str(&args, 1), arg_int(&args, 2))
                    .map(Value::Text),
            )),
            "h2sRequest" => Ok(to_res(
                http2::h2s_request_json(
                    &arg_str(&args, 0),
                    &arg_str(&args, 1),
                    &arg_str(&args, 2),
                    &arg_str(&args, 3),
                    &arg_str(&args, 4),
                )
                .map(Value::Text),
            )),
            "h2sRequestVerified" => Ok(to_res(
                http2::h2s_request_verified_json(
                    &arg_str(&args, 0),
                    &arg_str(&args, 1),
                    &arg_str(&args, 2),
                    &arg_str(&args, 3),
                    &arg_str(&args, 4),
                    &arg_str(&args, 5),
                )
                .map(Value::Text),
            )),
            "h2FrameEncode" => Ok(to_res(
                http2::h2_frame_encode_b64(
                    arg_int(&args, 0),
                    arg_int(&args, 1),
                    arg_int(&args, 2),
                    &arg_str(&args, 3),
                )
                .map(Value::Text),
            )),
            "h2FrameDecode" => Ok(to_res(
                http2::h2_frame_decode_json(&arg_str(&args, 0)).map(Value::Text),
            )),
            "hpackEncode" => Ok(to_res(
                http2::hpack_encode_json(&arg_str(&args, 0)).map(Value::Text),
            )),
            "hpackDecode" => Ok(to_res(
                http2::hpack_decode_json(&arg_str(&args, 0)).map(Value::Text),
            )),
            "fetch" => Ok(to_res(
                http::fetch_json(
                    &arg_str(&args, 0),
                    &arg_str(&args, 1),
                    &arg_str(&args, 2),
                    &arg_str(&args, 3),
                )
                .map(Value::Text),
            )),
            "get" => Ok(to_res(
                http::fetch_json("GET", &arg_str(&args, 0), "", "{}").map(Value::Text),
            )),
            "postJson" => Ok(to_res(
                http::fetch_json(
                    "POST",
                    &arg_str(&args, 0),
                    &arg_str(&args, 1),
                    r#"{"content-type":"application/json"}"#,
                )
                .map(Value::Text),
            )),
            "jsonRpcRequest" => Ok(Value::Text(http::jsonrpc_request(
                arg_int(&args, 0),
                &arg_str(&args, 1),
                &arg_str(&args, 2),
            ))),
            "jsonRpcOk" => Ok(Value::Text(http::jsonrpc_ok(
                arg_int(&args, 0),
                &arg_str(&args, 1),
            ))),
            "jsonRpcError" => Ok(Value::Text(http::jsonrpc_error(
                arg_int(&args, 0),
                arg_int(&args, 1),
                &arg_str(&args, 2),
            ))),
            other => Err(format!("unknown clarity:http function '{other}'")),
        },
        "clarity:tls" => match name {
            "connect" => Ok(to_res(
                tls::tls_connect(&arg_str(&args, 0), arg_int(&args, 1), &arg_str(&args, 2))
                    .map(Value::Int),
            )),
            "send" => Ok(to_res(
                tls::tls_send(arg_int(&args, 0), &arg_str(&args, 1)).map(Value::Int),
            )),
            "recv" => Ok(to_res(tls::tls_recv(arg_int(&args, 0)).map(Value::Text))),
            "close" => Ok(Value::Bool(tls::tls_close(arg_int(&args, 0)))),
            "mockServerStart" => Ok(to_res(
                tls::tls_mock_server_start(
                    &arg_str(&args, 0),
                    &arg_str(&args, 1),
                    arg_int(&args, 2),
                )
                .map(Value::Text),
            )),
            "httpsServerStart" => Ok(to_res(
                tls::https_server_start(arg_int(&args, 0), &arg_str(&args, 1), arg_int(&args, 2))
                    .map(Value::Text),
            )),
            "httpsFetch" => Ok(to_res(
                tls::https_fetch_json(
                    &arg_str(&args, 0),
                    &arg_str(&args, 1),
                    &arg_str(&args, 2),
                    &arg_str(&args, 3),
                )
                .map(Value::Text),
            )),
            "x25519Keypair" => Ok(Value::Text(tls::x25519_keypair_json())),
            "x25519Shared" => Ok(to_res(
                tls::x25519_shared_hex(&arg_str(&args, 0), &arg_str(&args, 1)).map(Value::Text),
            )),
            "chacha20Seal" => Ok(to_res(
                tls::chacha20_seal_b64(
                    &arg_str(&args, 0),
                    &arg_str(&args, 1),
                    &arg_str(&args, 2),
                    &arg_str(&args, 3),
                )
                .map(Value::Text),
            )),
            "chacha20Open" => Ok(to_res(
                tls::chacha20_open_b64(
                    &arg_str(&args, 0),
                    &arg_str(&args, 1),
                    &arg_str(&args, 2),
                    &arg_str(&args, 3),
                )
                .map(Value::Text),
            )),
            "connectVerified" => Ok(to_res(
                tls::tls_connect_verified(
                    &arg_str(&args, 0),
                    arg_int(&args, 1),
                    &arg_str(&args, 2),
                    &arg_str(&args, 3),
                )
                .map(Value::Int),
            )),
            "httpsFetchVerified" => Ok(to_res(
                tls::https_fetch_verified_json(
                    &arg_str(&args, 0),
                    &arg_str(&args, 1),
                    &arg_str(&args, 2),
                    &arg_str(&args, 3),
                    &arg_str(&args, 4),
                )
                .map(Value::Text),
            )),
            "verifyCertChain" => Ok(to_res(
                tls::verify_cert_chain_json(
                    &arg_str(&args, 0),
                    &arg_str(&args, 1),
                    &arg_str(&args, 2),
                )
                .map(Value::Text),
            )),
            "aes128GcmSeal" => Ok(to_res(
                tls::aes128_gcm_seal_b64(
                    &arg_str(&args, 0),
                    &arg_str(&args, 1),
                    &arg_str(&args, 2),
                    &arg_str(&args, 3),
                )
                .map(Value::Text),
            )),
            "aes128GcmOpen" => Ok(to_res(
                tls::aes128_gcm_open_b64(
                    &arg_str(&args, 0),
                    &arg_str(&args, 1),
                    &arg_str(&args, 2),
                    &arg_str(&args, 3),
                )
                .map(Value::Text),
            )),
            "aes256GcmSeal" => Ok(to_res(
                tls::aes256_gcm_seal_b64(
                    &arg_str(&args, 0),
                    &arg_str(&args, 1),
                    &arg_str(&args, 2),
                    &arg_str(&args, 3),
                )
                .map(Value::Text),
            )),
            "aes256GcmOpen" => Ok(to_res(
                tls::aes256_gcm_open_b64(
                    &arg_str(&args, 0),
                    &arg_str(&args, 1),
                    &arg_str(&args, 2),
                    &arg_str(&args, 3),
                )
                .map(Value::Text),
            )),
            "connectMtls" => Ok(to_res(
                tls::tls_connect_mtls(
                    &arg_str(&args, 0),
                    arg_int(&args, 1),
                    &arg_str(&args, 2),
                    &arg_str(&args, 3),
                    &arg_str(&args, 4),
                    &arg_str(&args, 5),
                )
                .map(Value::Int),
            )),
            "httpsFetchMtls" => Ok(to_res(
                tls::https_fetch_mtls_json(
                    &arg_str(&args, 0),
                    &arg_str(&args, 1),
                    &arg_str(&args, 2),
                    &arg_str(&args, 3),
                    &arg_str(&args, 4),
                    &arg_str(&args, 5),
                    &arg_str(&args, 6),
                )
                .map(Value::Text),
            )),
            "checkRevocation" => Ok(to_res(
                tls::check_revocation_json(
                    &arg_str(&args, 0),
                    &arg_str(&args, 1),
                    &arg_str(&args, 2),
                )
                .map(Value::Text),
            )),
            other => Err(format!("unknown clarity:tls function '{other}'")),
        },
        "clarity:async" => match name {
            "setDeterministic" => Ok(Value::Bool(async_rt::set_deterministic(arg_bool(&args, 0)))),
            "isDeterministic" => Ok(Value::Bool(async_rt::is_deterministic())),
            "nowMs" => Ok(Value::Int(async_rt::now_ms())),
            "advanceClock" => Ok(Value::Int(async_rt::advance_clock_ms(arg_int(&args, 0)))),
            "sleep" => Ok(Value::Int(async_rt::sleep_ms(arg_int(&args, 0)))),
            "raceTwo" => Ok(Value::Text(async_rt::race_two(
                &arg_str(&args, 0),
                arg_int(&args, 1),
                &arg_str(&args, 2),
                arg_int(&args, 3),
            ))),
            "raceWithTimeout" => {
                let labels = arg_str_list(&args, 0);
                let delays = arg_int_list(&args, 1);
                let entries: Vec<(String, i64)> = labels
                    .into_iter()
                    .enumerate()
                    .map(|(i, l)| (l, delays.get(i).copied().unwrap_or(0)))
                    .collect();
                Ok(to_res(
                    async_rt::race_with_timeout(&entries, arg_int(&args, 2)).map(Value::Text),
                ))
            }
            "parallelAll" => {
                let labels = arg_str_list(&args, 0);
                let delays = arg_int_list(&args, 1);
                let entries: Vec<(String, i64)> = labels
                    .into_iter()
                    .enumerate()
                    .map(|(i, l)| (l, delays.get(i).copied().unwrap_or(0)))
                    .collect();
                Ok(str_list_val(async_rt::parallel_all(&entries)))
            }
            other => Err(format!("unknown clarity:async function '{other}'")),
        },
        "clarity:compress" => match name {
            "gzipText" => Ok(Value::Text(std_pkgs::base64_encode(&compress::gzip_compress(
                arg_str(&args, 0).as_bytes(),
            )))),
            "gunzipText" => {
                let r = std_pkgs::base64_decode(&arg_str(&args, 0))
                    .and_then(|b| compress::gzip_decompress(&b))
                    .map(|b| Value::Text(String::from_utf8_lossy(&b).into_owned()));
                Ok(to_res(r))
            }
            "zlibText" => Ok(Value::Text(std_pkgs::base64_encode(&compress::zlib_compress(
                arg_str(&args, 0).as_bytes(),
            )))),
            "unzlibText" => {
                let r = std_pkgs::base64_decode(&arg_str(&args, 0))
                    .and_then(|b| compress::zlib_decompress(&b))
                    .map(|b| Value::Text(String::from_utf8_lossy(&b).into_owned()));
                Ok(to_res(r))
            }
            "lz4Text" => Ok(Value::Text(std_pkgs::base64_encode(&compress::lz4_compress(
                arg_str(&args, 0).as_bytes(),
            )))),
            "unlz4Text" => {
                let r = std_pkgs::base64_decode(&arg_str(&args, 0))
                    .and_then(|b| compress::lz4_decompress(&b))
                    .map(|b| Value::Text(String::from_utf8_lossy(&b).into_owned()));
                Ok(to_res(r))
            }
            "zstdText" => Ok(Value::Text(std_pkgs::base64_encode(&compress::zstd_compress(
                arg_str(&args, 0).as_bytes(),
            )))),
            "unzstdText" => {
                let r = std_pkgs::base64_decode(&arg_str(&args, 0))
                    .and_then(|b| compress::zstd_decompress(&b))
                    .map(|b| Value::Text(String::from_utf8_lossy(&b).into_owned()));
                Ok(to_res(r))
            }
            "snappyText" => Ok(Value::Text(std_pkgs::base64_encode(
                &compress::snappy_compress(arg_str(&args, 0).as_bytes()),
            ))),
            "unsnappyText" => {
                let r = std_pkgs::base64_decode(&arg_str(&args, 0))
                    .and_then(|b| compress::snappy_decompress(&b))
                    .map(|b| Value::Text(String::from_utf8_lossy(&b).into_owned()));
                Ok(to_res(r))
            }
            "tarPack" => {
                let names = arg_str_list(&args, 0);
                let contents = arg_str_list(&args, 1);
                let mut entries = BTreeMap::new();
                for (i, n) in names.into_iter().enumerate() {
                    let c = contents.get(i).cloned().unwrap_or_default();
                    entries.insert(n, c.into_bytes());
                }
                Ok(Value::Text(std_pkgs::base64_encode(&compress::tar_create(
                    &entries,
                ))))
            }
            "tarList" => {
                let r = std_pkgs::base64_decode(&arg_str(&args, 0))
                    .and_then(|b| compress::tar_extract(&b))
                    .map(|m| str_list_val(m.into_keys().collect()));
                Ok(to_res(r))
            }
            "tarRead" => {
                let target = arg_str(&args, 1);
                let r = std_pkgs::base64_decode(&arg_str(&args, 0))
                    .and_then(|b| compress::tar_extract(&b))
                    .and_then(|m| {
                        m.get(&target)
                            .map(|v| Value::Text(String::from_utf8_lossy(v).into_owned()))
                            .ok_or_else(|| format!("entry '{target}' not found in tar"))
                    });
                Ok(to_res(r))
            }
            "zipPack" => {
                let names = arg_str_list(&args, 0);
                let contents = arg_str_list(&args, 1);
                let mut entries = BTreeMap::new();
                for (i, n) in names.into_iter().enumerate() {
                    let c = contents.get(i).cloned().unwrap_or_default();
                    entries.insert(n, c.into_bytes());
                }
                Ok(Value::Text(std_pkgs::base64_encode(&compress::zip_create(
                    &entries,
                ))))
            }
            "zipList" => {
                let r = std_pkgs::base64_decode(&arg_str(&args, 0))
                    .and_then(|b| compress::zip_extract(&b))
                    .map(|m| str_list_val(m.into_keys().collect()));
                Ok(to_res(r))
            }
            "zipRead" => {
                let target = arg_str(&args, 1);
                let r = std_pkgs::base64_decode(&arg_str(&args, 0))
                    .and_then(|b| compress::zip_extract(&b))
                    .and_then(|m| {
                        m.get(&target)
                            .map(|v| Value::Text(String::from_utf8_lossy(v).into_owned()))
                            .ok_or_else(|| format!("entry '{target}' not found in zip"))
                    });
                Ok(to_res(r))
            }
            other => Err(format!("unknown clarity:compress function '{other}'")),
        },
        "clarity:regex" => match name {
            "isMatch" => Ok(to_res(
                std_regex::is_match(&arg_str(&args, 0), &arg_str(&args, 1)).map(Value::Bool),
            )),
            "find" => Ok(to_res(
                std_regex::find(&arg_str(&args, 0), &arg_str(&args, 1)).map(|opt| match opt {
                    Some(s) => Value::Some(Box::new(Value::Text(s))),
                    None => Value::None,
                }),
            )),
            "findAll" => Ok(to_res(
                std_regex::find_all(&arg_str(&args, 0), &arg_str(&args, 1)).map(str_list_val),
            )),
            "captures" => Ok(to_res(
                std_regex::captures(&arg_str(&args, 0), &arg_str(&args, 1)).map(str_list_val),
            )),
            "replaceAll" => Ok(to_res(
                std_regex::replace_all(&arg_str(&args, 0), &arg_str(&args, 1), &arg_str(&args, 2))
                    .map(Value::Text),
            )),
            "split" => Ok(to_res(
                std_regex::split(&arg_str(&args, 0), &arg_str(&args, 1)).map(str_list_val),
            )),
            other => Err(format!("unknown clarity:regex function '{other}'")),
        },
        "clarity:data" => match name {
            "tomlParse" => Ok(to_res(
                data::toml_parse_json(&arg_str(&args, 0)).map(Value::Text),
            )),
            "tomlStringify" => Ok(to_res(
                data::toml_stringify_json(&arg_str(&args, 0)).map(Value::Text),
            )),
            "yamlParse" => Ok(to_res(
                data::yaml_parse_json(&arg_str(&args, 0)).map(Value::Text),
            )),
            "yamlStringify" => Ok(to_res(
                data::yaml_stringify_json(&arg_str(&args, 0)).map(Value::Text),
            )),
            "csvParse" => Ok(Value::Text(data::csv_parse_json(&arg_str(&args, 0)))),
            "csvStringify" => Ok(to_res(
                data::csv_stringify_json(&arg_str(&args, 0)).map(Value::Text),
            )),
            "base64Encode" => Ok(Value::Text(std_pkgs::base64_encode(
                arg_str(&args, 0).as_bytes(),
            ))),
            "base64Decode" => Ok(to_res(
                std_pkgs::base64_decode(&arg_str(&args, 0))
                    .map(|b| Value::Text(String::from_utf8_lossy(&b).into_owned())),
            )),
            "hexEncode" => Ok(Value::Text(std_pkgs::hex_encode(
                arg_str(&args, 0).as_bytes(),
            ))),
            "hexDecode" => Ok(to_res(
                std_pkgs::hex_decode(&arg_str(&args, 0))
                    .map(|b| Value::Text(String::from_utf8_lossy(&b).into_owned())),
            )),
            "sha256" => Ok(Value::Text(std_pkgs::sha256_hex(arg_str(&args, 0).as_bytes()))),
            "hmacSha256" => Ok(Value::Text(std_pkgs::hmac_sha256_hex(
                arg_str(&args, 0).as_bytes(),
                arg_str(&args, 1).as_bytes(),
            ))),
            "blake3" => Ok(Value::Text(std_pkgs::blake3_hex(arg_str(&args, 0).as_bytes()))),
            "crc32" => Ok(Value::Int(std_pkgs::crc32(arg_str(&args, 0).as_bytes()) as i64)),
            "diffLines" => Ok(Value::Text(data::diff_lines(
                &arg_str(&args, 0),
                &arg_str(&args, 1),
            ))),
            "fuzzyScore" => Ok(Value::Int(data::fuzzy_score(
                &arg_str(&args, 0),
                &arg_str(&args, 1),
            ))),
            "fuzzyFilter" => Ok(str_list_val(data::fuzzy_filter(
                &arg_str(&args, 0),
                &arg_str_list(&args, 1),
            ))),
            "cborEncode" => Ok(to_res(
                data::cbor_encode_json(&arg_str(&args, 0)).map(Value::Text),
            )),
            "cborDecode" => Ok(to_res(
                data::cbor_decode_json(&arg_str(&args, 0)).map(Value::Text),
            )),
            "msgpackEncode" => Ok(to_res(
                data::msgpack_encode_json(&arg_str(&args, 0)).map(Value::Text),
            )),
            "msgpackDecode" => Ok(to_res(
                data::msgpack_decode_json(&arg_str(&args, 0)).map(Value::Text),
            )),
            "markdownToHtml" => Ok(Value::Text(data::markdown_to_html(&arg_str(&args, 0)))),
            "highlightCode" => Ok(Value::Text(data::highlight_code(
                &arg_str(&args, 0),
                &arg_str(&args, 1),
            ))),
            other => Err(format!("unknown clarity:data function '{other}'")),
        },
        "clarity:kv" => match name {
            "openMemory" => Ok(Value::Int(data::kv_open_memory())),
            "openFile" => Ok(to_res(data::kv_open_file(&arg_str(&args, 0)).map(Value::Int))),
            "set" | "put" => Ok(Value::Bool(data::kv_set(
                arg_int(&args, 0),
                &arg_str(&args, 1),
                &arg_str(&args, 2),
                0,
            ))),
            "setEx" => Ok(Value::Bool(data::kv_set(
                arg_int(&args, 0),
                &arg_str(&args, 1),
                &arg_str(&args, 2),
                arg_int(&args, 3),
            ))),
            "get" => Ok(match data::kv_get(arg_int(&args, 0), &arg_str(&args, 1)) {
                Some(v) => Value::Some(Box::new(Value::Text(v))),
                None => Value::None,
            }),
            "delete" => Ok(Value::Bool(data::kv_delete(
                arg_int(&args, 0),
                &arg_str(&args, 1),
            ))),
            "incr" => Ok(Value::Int(data::kv_incr(
                arg_int(&args, 0),
                &arg_str(&args, 1),
                arg_int(&args, 2),
            ))),
            "prefixScan" => Ok(str_list_val(data::kv_prefix_scan(
                arg_int(&args, 0),
                &arg_str(&args, 1),
            ))),
            "close" => Ok(Value::Bool(data::kv_close(arg_int(&args, 0)))),
            other => Err(format!("unknown clarity:kv function '{other}'")),
        },
        "clarity:media" => match name {
            "imageCreate" => Ok(Value::Int(media::image_create(
                arg_int(&args, 0),
                arg_int(&args, 1),
                &arg_str(&args, 2),
            ))),
            "imageFillRect" => Ok(Value::Bool(media::image_fill_rect(
                arg_int(&args, 0),
                arg_int(&args, 1),
                arg_int(&args, 2),
                arg_int(&args, 3),
                arg_int(&args, 4),
                &arg_str(&args, 5),
            ))),
            "imageDrawLine" => Ok(Value::Bool(media::image_draw_line(
                arg_int(&args, 0),
                arg_int(&args, 1),
                arg_int(&args, 2),
                arg_int(&args, 3),
                arg_int(&args, 4),
                &arg_str(&args, 5),
            ))),
            "imageFillCircle" => Ok(Value::Bool(media::image_fill_circle(
                arg_int(&args, 0),
                arg_int(&args, 1),
                arg_int(&args, 2),
                arg_int(&args, 3),
                &arg_str(&args, 4),
            ))),
            "imageDrawText" => Ok(Value::Bool(media::image_draw_text(
                arg_int(&args, 0),
                arg_int(&args, 1),
                arg_int(&args, 2),
                &arg_str(&args, 3),
                &arg_str(&args, 4),
                arg_int(&args, 5),
            ))),
            "imageEncodePng" => Ok(to_res(
                media::image_encode_png_b64(arg_int(&args, 0)).map(Value::Text),
            )),
            "imageEncodeSvg" => Ok(to_res(
                media::image_encode_svg(arg_int(&args, 0)).map(Value::Text),
            )),
            "imageClose" => Ok(Value::Bool(media::image_close(arg_int(&args, 0)))),
            "audioSineWav" => Ok(Value::Text(media::audio_sine_wav_b64(
                arg_float(&args, 0),
                arg_int(&args, 1),
                arg_int(&args, 2),
            ))),
            "audioSquareWav" => Ok(Value::Text(media::audio_square_wav_b64(
                arg_float(&args, 0),
                arg_int(&args, 1),
                arg_int(&args, 2),
            ))),
            "rgbToHex" => Ok(Value::Text(media::rgb_to_hex(
                arg_int(&args, 0),
                arg_int(&args, 1),
                arg_int(&args, 2),
            ))),
            "hexToRgb" => Ok(Value::Text(media::hex_to_rgb_json(&arg_str(&args, 0)))),
            "hslToHex" => Ok(Value::Text(media::hsl_to_hex(
                arg_float(&args, 0),
                arg_float(&args, 1),
                arg_float(&args, 2),
            ))),
            "blendHex" => Ok(Value::Text(media::blend_hex(
                &arg_str(&args, 0),
                &arg_str(&args, 1),
                arg_float(&args, 2),
            ))),
            "contrastRatio" => Ok(Value::Float(media::contrast_ratio(
                &arg_str(&args, 0),
                &arg_str(&args, 1),
            ))),
            "sin" => Ok(Value::Float(arg_float(&args, 0).sin())),
            "cos" => Ok(Value::Float(arg_float(&args, 0).cos())),
            "tan" => Ok(Value::Float(arg_float(&args, 0).tan())),
            "sqrt" => Ok(Value::Float(arg_float(&args, 0).sqrt())),
            "pow" => Ok(Value::Float(arg_float(&args, 0).powf(arg_float(&args, 1)))),
            "ln" => Ok(Value::Float(arg_float(&args, 0).ln())),
            "exp" => Ok(Value::Float(arg_float(&args, 0).exp())),
            other => Err(format!("unknown clarity:media function '{other}'")),
        },
        "clarity:telemetry" => match name {
            "spanStart" => Ok(Value::Int(data::span_start(
                &arg_str(&args, 0),
                arg_int(&args, 1),
                &arg_str(&args, 2),
            ))),
            "spanEnd" => Ok(Value::Bool(data::span_end(
                arg_int(&args, 0),
                &arg_str(&args, 1),
            ))),
            "spansExportJson" => Ok(Value::Text(data::spans_export_json())),
            "counterInc" => Ok(Value::Float(data::counter_inc(
                &arg_str(&args, 0),
                arg_float(&args, 1),
            ))),
            "gaugeSet" => Ok(Value::Float(data::gauge_set(
                &arg_str(&args, 0),
                arg_float(&args, 1),
            ))),
            "histogramObserve" => Ok(Value::Int(data::histogram_observe(
                &arg_str(&args, 0),
                arg_float(&args, 1),
            ))),
            "exportPrometheus" => Ok(Value::Text(data::export_prometheus())),
            "reset" => Ok(Value::Bool(data::telemetry_reset())),
            other => Err(format!("unknown clarity:telemetry function '{other}'")),
        },
        "clarity:pg" => match name {
            "connect" => Ok(to_res(
                protocols::pg_connect(
                    &arg_str(&args, 0),
                    arg_int(&args, 1),
                    &arg_str(&args, 2),
                    &arg_str(&args, 3),
                    &arg_str(&args, 4),
                )
                .map(Value::Int),
            )),
            "queryJson" => Ok(to_res(
                protocols::pg_query_json(arg_int(&args, 0), &arg_str(&args, 1)).map(Value::Text),
            )),
            "exec" => Ok(to_res(
                protocols::pg_exec(arg_int(&args, 0), &arg_str(&args, 1)).map(Value::Int),
            )),
            "close" => Ok(Value::Bool(protocols::pg_close(arg_int(&args, 0)))),
            "encodeStartup" => Ok(Value::Text(protocols::pg_encode_startup(
                &arg_str(&args, 0),
                &arg_str(&args, 1),
            ))),
            "encodeQuery" => Ok(Value::Text(protocols::pg_encode_query(&arg_str(&args, 0)))),
            "mockServerStart" => Ok(to_res(
                protocols::pg_mock_server_start(
                    &arg_str(&args, 0),
                    arg_int(&args, 1),
                    arg_int(&args, 2),
                )
                .map(Value::Text),
            )),
            "mockServerStartScram" => Ok(to_res(
                protocols::pg_mock_server_start_scram(
                    &arg_str(&args, 0),
                    arg_int(&args, 1),
                    &arg_str(&args, 2),
                    arg_int(&args, 3),
                )
                .map(Value::Text),
            )),
            "pbkdf2Sha256" => {
                let pw = arg_str(&args, 0);
                let salt = arg_str(&args, 1);
                let iters = arg_int(&args, 2).max(1) as u32;
                let dk = protocols::pbkdf2_hmac_sha256(pw.as_bytes(), salt.as_bytes(), iters);
                Ok(Value::Text(std_pkgs::hex_encode(&dk)))
            }
            other => Err(format!("unknown clarity:pg function '{other}'")),
        },
        "clarity:redis" => match name {
            "connect" => Ok(to_res(
                protocols::redis_connect(&arg_str(&args, 0), arg_int(&args, 1)).map(Value::Int),
            )),
            "ping" => Ok(to_res(
                protocols::redis_ping(arg_int(&args, 0)).map(Value::Text),
            )),
            "set" | "put" => Ok(to_res(
                protocols::redis_set(arg_int(&args, 0), &arg_str(&args, 1), &arg_str(&args, 2))
                    .map(Value::Bool),
            )),
            "setEx" => Ok(to_res(
                protocols::redis_set_ex(
                    arg_int(&args, 0),
                    &arg_str(&args, 1),
                    &arg_str(&args, 2),
                    arg_int(&args, 3),
                )
                .map(Value::Bool),
            )),
            "get" => Ok(to_res(
                protocols::redis_get(arg_int(&args, 0), &arg_str(&args, 1)).map(|opt| match opt {
                    Some(s) => Value::Some(Box::new(Value::Text(s))),
                    None => Value::None,
                }),
            )),
            "del" => Ok(to_res(
                protocols::redis_del(arg_int(&args, 0), &arg_str(&args, 1)).map(Value::Int),
            )),
            "incr" => Ok(to_res(
                protocols::redis_incr(arg_int(&args, 0), &arg_str(&args, 1)).map(Value::Int),
            )),
            "hset" => Ok(to_res(
                protocols::redis_hset(
                    arg_int(&args, 0),
                    &arg_str(&args, 1),
                    &arg_str(&args, 2),
                    &arg_str(&args, 3),
                )
                .map(Value::Int),
            )),
            "hget" => Ok(to_res(
                protocols::redis_hget(
                    arg_int(&args, 0),
                    &arg_str(&args, 1),
                    &arg_str(&args, 2),
                )
                .map(|opt| match opt {
                    Some(s) => Value::Some(Box::new(Value::Text(s))),
                    None => Value::None,
                }),
            )),
            "lpush" => Ok(to_res(
                protocols::redis_lpush(arg_int(&args, 0), &arg_str(&args, 1), &arg_str(&args, 2))
                    .map(Value::Int),
            )),
            "lrange" => Ok(to_res(
                protocols::redis_lrange(
                    arg_int(&args, 0),
                    &arg_str(&args, 1),
                    arg_int(&args, 2),
                    arg_int(&args, 3),
                )
                .map(str_list_val),
            )),
            "command" => Ok(to_res(
                protocols::redis_command_json(arg_int(&args, 0), &arg_str_list(&args, 1))
                    .map(Value::Text),
            )),
            "close" => Ok(Value::Bool(protocols::redis_close(arg_int(&args, 0)))),
            "encodeResp" => Ok(Value::Text(protocols::resp_encode_command(&arg_str_list(
                &args, 0,
            )))),
            "decodeResp" => Ok(to_res(
                protocols::resp_decode_json(&arg_str(&args, 0)).map(Value::Text),
            )),
            "mockServerStart" => Ok(to_res(
                protocols::redis_mock_server_start(&arg_str(&args, 0), arg_int(&args, 1))
                    .map(Value::Text),
            )),
            other => Err(format!("unknown clarity:redis function '{other}'")),
        },
        "clarity:grpc" => match name {
            "protoEncode" => Ok(to_res(
                protocols::proto_encode_json(&arg_str(&args, 0)).map(Value::Text),
            )),
            "protoDecode" => Ok(to_res(
                protocols::proto_decode_json(&arg_str(&args, 0)).map(Value::Text),
            )),
            "frameEncode" => Ok(to_res(
                protocols::grpc_frame_encode(&arg_str(&args, 0), arg_bool(&args, 1))
                    .map(Value::Text),
            )),
            "frameDecode" => Ok(to_res(
                protocols::grpc_frame_decode(&arg_str(&args, 0)).map(Value::Text),
            )),
            "serviceNew" => Ok(Value::Int(protocols::grpc_service_new(&arg_str(&args, 0)))),
            "serviceAddMethod" => Ok(Value::Bool(protocols::grpc_service_add_method(
                arg_int(&args, 0),
                &arg_str(&args, 1),
                &arg_str(&args, 2),
            ))),
            "callLoopback" => Ok(Value::Text(protocols::grpc_call_loopback(
                arg_int(&args, 0),
                &arg_str(&args, 1),
                &arg_str(&args, 2),
            ))),
            "serverStart" => Ok(to_res(
                protocols::grpc_server_start(
                    arg_int(&args, 0),
                    &arg_str(&args, 1),
                    arg_int(&args, 2),
                )
                .map(Value::Text),
            )),
            "callTcp" => Ok(to_res(
                protocols::grpc_call_tcp(
                    &arg_str(&args, 0),
                    &arg_str(&args, 1),
                    &arg_str(&args, 2),
                    &arg_str(&args, 3),
                )
                .map(Value::Text),
            )),
            "h2ServerStart" => Ok(to_res(
                protocols::grpc_h2_server_start(
                    arg_int(&args, 0),
                    &arg_str(&args, 1),
                    arg_int(&args, 2),
                )
                .map(Value::Text),
            )),
            "callH2" => Ok(to_res(
                protocols::grpc_call_h2(
                    &arg_str(&args, 0),
                    &arg_str(&args, 1),
                    &arg_str(&args, 2),
                    &arg_str(&args, 3),
                )
                .map(Value::Text),
            )),
            "serviceClose" => Ok(Value::Bool(protocols::grpc_service_close(arg_int(
                &args, 0,
            )))),
            other => Err(format!("unknown clarity:grpc function '{other}'")),
        },
        _ => Err(format!("unknown clarity stdlib module '{canonical}'")),
    }
}

// ============================================================================
// Pure-Rust Target Emitters (`#![forbid(unsafe_code)]`, ZERO external crates!)
// Embeds Clarity's own verified `src/std_pkgs/` engines for 100% parity.
// ============================================================================

fn strip_inner_docs(src: &str) -> String {
    src.lines()
        .take_while(|l| l.trim() != "#[cfg(test)]")
        .filter(|l| !l.trim_start().starts_with("//!") && !l.trim_start().starts_with("#!["))
        .collect::<Vec<_>>()
        .join("\n")
}

fn rewrite_crate_imports(src: &str, replacement: &str) -> String {
    strip_inner_docs(src).replace("crate::", replacement)
}

fn strip_mod_decls(src: &str) -> String {
    strip_inner_docs(src)
        .lines()
        .filter(|l| {
            let t = l.trim();
            !t.starts_with("pub mod ") && !t.starts_with("pub use blake3::")
        })
        .collect::<Vec<_>>()
        .join("\n")
}

fn embed_rs_eng_multi(
    include_json: bool,
    include_std_root: bool,
    include_blake3: bool,
    include_async: bool,
    include_compress: bool,
    extra_mods: &[(&str, &str)],
) -> String {
    let mut out = String::from("#[allow(dead_code, unused_imports, unused_variables, clippy::all)]\nmod _eng {\n");
    if include_json {
        out.push_str("pub mod lsp {\n  pub mod json {\n");
        out.push_str(&strip_inner_docs(include_str!("../lsp/json.rs")));
        out.push_str("\n  }\n}\n");
    }
    out.push_str("pub mod std_pkgs {\n");
    if include_std_root {
        out.push_str(&strip_mod_decls(include_str!("../std_pkgs/mod.rs")));
        out.push('\n');
    }
    if include_blake3 {
        out.push_str("  pub mod blake3 {\n");
        out.push_str(&strip_inner_docs(include_str!("../std_pkgs/blake3.rs")));
        out.push_str("\n  }\n  pub use blake3::{blake3_hash, blake3_hex};\n");
    }
    if include_json {
        out.push_str("  pub mod json {\n");
        out.push_str(&rewrite_crate_imports(
            include_str!("../std_pkgs/json.rs"),
            "super::super::",
        ));
        out.push_str("\n  }\n");
    }
    if include_async {
        out.push_str("  pub mod async_rt {\n");
        out.push_str(&rewrite_crate_imports(
            include_str!("../std_pkgs/async_rt.rs"),
            "super::super::",
        ));
        out.push_str("\n  }\n");
    }
    if include_compress {
        out.push_str("  pub mod compress {\n");
        out.push_str(&rewrite_crate_imports(
            include_str!("../std_pkgs/compress.rs"),
            "super::super::",
        ));
        out.push_str("\n  }\n");
    }
    for (mname, msrc) in extra_mods {
        out.push_str(&format!("  pub mod {mname} {{\n"));
        out.push_str(&rewrite_crate_imports(msrc, "super::super::"));
        out.push_str("\n  }\n");
    }
    out.push_str("}\n}\n");
    out
}

fn embed_rs_eng(
    include_json: bool,
    include_std_root: bool,
    include_blake3: bool,
    include_async: bool,
    include_compress: bool,
    extra_mod: Option<(&str, &str)>,
) -> String {
    match extra_mod {
        Some(m) => embed_rs_eng_multi(
            include_json,
            include_std_root,
            include_blake3,
            include_async,
            include_compress,
            &[m],
        ),
        None => embed_rs_eng_multi(
            include_json,
            include_std_root,
            include_blake3,
            include_async,
            include_compress,
            &[],
        ),
    }
}

const RS_SQL_HOOK_SHIM: &str = r#"
pub fn query_json(handle: i64, query: &str, params: &[String]) -> Result<String, String> {
    super::super::super::super::clarity_runtime::sql_query_json_hook(handle, query, params)
        .unwrap_or_else(|| Err(format!("unknown sql handle {handle}")))
}
pub fn exec(handle: i64, query: &str, params: &[String]) -> Result<i64, String> {
    super::super::super::super::clarity_runtime::sql_exec_hook(handle, query, params)
        .unwrap_or_else(|| Err(format!("unknown sql handle {handle}")))
}
"#;

pub fn emit_rs_battery_stdlib(canonical: &str) -> Option<String> {
    match canonical {
        "clarity:json" => {
            let mut s = embed_rs_eng(true, false, false, false, false, None);
            s.push_str(
                r#"use _eng::std_pkgs::json as j;
pub fn is_valid(raw: String) -> bool { j::is_valid(&raw) }
pub fn compact(raw: String) -> Result<String, String> { j::normalize_compact(&raw) }
pub fn pretty(raw: String, indent: i64) -> Result<String, String> { j::normalize_pretty(&raw, indent) }
pub fn get_text(raw: String, path: String) -> Result<String, String> { j::get_text(&raw, &path) }
pub fn get_int(raw: String, path: String) -> Result<i64, String> { j::get_int(&raw, &path) }
pub fn get_float(raw: String, path: String) -> Result<f64, String> { j::get_float(&raw, &path) }
pub fn get_bool(raw: String, path: String) -> Result<bool, String> { j::get_bool(&raw, &path) }
pub fn get_raw(raw: String, path: String) -> Result<String, String> { j::get_raw(&raw, &path) }
pub fn keys(raw: String) -> Result<Vec<String>, String> { j::keys(&raw) }
pub fn array_len(raw: String) -> Result<i64, String> { j::array_len(&raw) }
pub fn array_get(raw: String, index: i64) -> Result<String, String> { j::array_get(&raw, index) }
pub fn object_set(raw: String, key: String, value_json: String) -> Result<String, String> { j::object_set(&raw, &key, &value_json) }
pub fn merge(left: String, right: String) -> Result<String, String> { j::merge_objects(&left, &right) }
pub fn escape_string(text: String) -> String { j::escape_json_str(&text) }
"#,
            );
            Some(s)
        }
        "clarity:sql" => {
            let mut s = embed_rs_eng(
                true,
                true,
                false,
                false,
                false,
                Some(("sql", include_str!("../std_pkgs/sql.rs"))),
            );
            s.push_str(
                r#"use _eng::std_pkgs::sql;
pub fn open_memory() -> i64 {
    crate::clarity_runtime::register_sql_hooks(sql::query_json, sql::exec);
    sql::open_memory()
}
pub fn open_file(path: String) -> Result<i64, String> {
    crate::clarity_runtime::register_sql_hooks(sql::query_json, sql::exec);
    sql::open_file(&path)
}
pub fn close(handle: i64) -> bool { sql::close(handle) }
pub fn exec(handle: i64, query: String) -> Result<i64, String> { sql::exec(handle, &query, &[]) }
pub fn exec_params(handle: i64, query: String, params: Vec<String>) -> Result<i64, String> { sql::exec(handle, &query, &params) }
pub fn exec_script(handle: i64, script: String) -> Result<i64, String> { sql::exec_script(handle, &script) }
pub fn query_json(handle: i64, query: String) -> Result<String, String> { sql::query_json(handle, &query, &[]) }
pub fn query_params_json(handle: i64, query: String, params: Vec<String>) -> Result<String, String> { sql::query_json(handle, &query, &params) }
pub fn query_scalar(handle: i64, query: String, params: Vec<String>) -> Result<String, String> { sql::query_scalar(handle, &query, &params) }
pub fn begin(handle: i64) -> Result<bool, String> { sql::begin(handle).map(|_| true) }
pub fn commit(handle: i64) -> Result<bool, String> { sql::commit(handle).map(|_| true) }
pub fn rollback(handle: i64) -> Result<bool, String> { sql::rollback(handle).map(|_| true) }
pub fn checkpoint(handle: i64) -> Result<bool, String> { sql::checkpoint(handle) }
pub fn tables(handle: i64) -> Result<Vec<String>, String> { sql::table_names(handle) }
"#,
            );
            Some(s)
        }
        "clarity:http" => {
            let mut s = embed_rs_eng_multi(
                true,
                true,
                false,
                false,
                false,
                &[
                    ("http", include_str!("../std_pkgs/http.rs")),
                    ("http2", include_str!("../std_pkgs/http2.rs")),
                    ("tls", include_str!("../std_pkgs/tls.rs")),
                    ("x509", include_str!("../std_pkgs/x509.rs")),
                ],
            );
            s.push_str(
                r##"use _eng::std_pkgs::{http, http2, tls};
pub fn router_new() -> i64 { http::router_new() }
pub fn router_add(router: i64, method: String, pattern: String, status: i64, content_type: String, body_template: String) -> bool {
    http::router_add(router, &method, &pattern, status, &content_type, &body_template)
}
pub fn router_dispatch(router: i64, method: String, url: String, body: String) -> String {
    http::router_dispatch_json(router, &method, &url, &body)
}
pub fn router_close(router: i64) -> bool { http::router_close(router) }
pub fn match_route(pattern: String, url: String) -> String { http::match_route_json(&pattern, &url) }
pub fn parse_query(url: String) -> String { http::parse_query_json(&url) }
pub fn server_start(router: i64, addr: String, max_requests: i64) -> Result<String, String> {
    http::server_start(router, &addr, max_requests)
}
pub fn https_server_start(router: i64, addr: String, max_requests: i64) -> Result<String, String> {
    tls::https_server_start(router, &addr, max_requests)
}
pub fn h2_server_start(router: i64, addr: String, max_streams: i64) -> Result<String, String> {
    http2::h2_server_start(router, &addr, max_streams)
}
pub fn h2_request(addr: String, method: String, path: String, headers_json: String, body: String) -> Result<String, String> {
    http2::h2_request_json(&addr, &method, &path, &headers_json, &body)
}
pub fn h2s_server_start(router: i64, addr: String, max_streams: i64) -> Result<String, String> {
    http2::h2s_server_start(router, &addr, max_streams)
}
pub fn h2s_request(addr: String, method: String, path: String, headers_json: String, body: String) -> Result<String, String> {
    http2::h2s_request_json(&addr, &method, &path, &headers_json, &body)
}
pub fn h2s_request_verified(addr: String, method: String, path: String, headers_json: String, body: String, ca_pem: String) -> Result<String, String> {
    http2::h2s_request_verified_json(&addr, &method, &path, &headers_json, &body, &ca_pem)
}
pub fn h2_frame_encode(frame_type: i64, flags: i64, stream_id: i64, payload_b64: String) -> Result<String, String> {
    http2::h2_frame_encode_b64(frame_type, flags, stream_id, &payload_b64)
}
pub fn h2_frame_decode(frame_b64: String) -> Result<String, String> { http2::h2_frame_decode_json(&frame_b64) }
pub fn hpack_encode(headers_json: String) -> Result<String, String> { http2::hpack_encode_json(&headers_json) }
pub fn hpack_decode(block_b64: String) -> Result<String, String> { http2::hpack_decode_json(&block_b64) }
pub fn fetch(method: String, url: String, body: String, headers_json: String) -> Result<String, String> {
    http::fetch_json(&method, &url, &body, &headers_json)
}
pub fn get(url: String) -> Result<String, String> { http::fetch_json("GET", &url, "", "{}") }
pub fn post_json(url: String, body_json: String) -> Result<String, String> {
    http::fetch_json("POST", &url, &body_json, r#"{"content-type":"application/json"}"#)
}
pub fn json_rpc_request(id: i64, method: String, params_json: String) -> String { http::jsonrpc_request(id, &method, &params_json) }
pub fn json_rpc_ok(id: i64, result_json: String) -> String { http::jsonrpc_ok(id, &result_json) }
pub fn json_rpc_error(id: i64, code: i64, message: String) -> String { http::jsonrpc_error(id, code, &message) }
"##,
            );
            Some(s)
        }
        "clarity:tls" => {
            let mut s = embed_rs_eng_multi(
                true,
                true,
                false,
                false,
                false,
                &[
                    ("http", include_str!("../std_pkgs/http.rs")),
                    ("tls", include_str!("../std_pkgs/tls.rs")),
                    ("x509", include_str!("../std_pkgs/x509.rs")),
                ],
            );
            s.push_str(
                r#"use _eng::std_pkgs::tls;
pub fn connect(host: String, port: i64, alpn: String) -> Result<i64, String> { tls::tls_connect(&host, port, &alpn) }
pub fn send(handle: i64, text: String) -> Result<i64, String> { tls::tls_send(handle, &text) }
pub fn recv(handle: i64) -> Result<String, String> { tls::tls_recv(handle) }
pub fn close(handle: i64) -> bool { tls::tls_close(handle) }
pub fn mock_server_start(addr: String, response_prefix: String, max_conns: i64) -> Result<String, String> { tls::tls_mock_server_start(&addr, &response_prefix, max_conns) }
pub fn https_server_start(router: i64, addr: String, max_requests: i64) -> Result<String, String> { tls::https_server_start(router, &addr, max_requests) }
pub fn https_fetch(method: String, url: String, body: String, headers_json: String) -> Result<String, String> { tls::https_fetch_json(&method, &url, &body, &headers_json) }
pub fn connect_verified(host: String, port: i64, alpn: String, ca_pem: String) -> Result<i64, String> { tls::tls_connect_verified(&host, port, &alpn, &ca_pem) }
pub fn https_fetch_verified(method: String, url: String, body: String, headers_json: String, ca_pem: String) -> Result<String, String> { tls::https_fetch_verified_json(&method, &url, &body, &headers_json, &ca_pem) }
pub fn verify_cert_chain(chain_pem: String, ca_pem: String, hostname: String) -> Result<String, String> { tls::verify_cert_chain_json(&chain_pem, &ca_pem, &hostname) }
pub fn aes128_gcm_seal(key_hex: String, nonce_hex: String, aad: String, plaintext: String) -> Result<String, String> { tls::aes128_gcm_seal_b64(&key_hex, &nonce_hex, &aad, &plaintext) }
pub fn aes128_gcm_open(key_hex: String, nonce_hex: String, aad: String, ciphertext_b64: String) -> Result<String, String> { tls::aes128_gcm_open_b64(&key_hex, &nonce_hex, &aad, &ciphertext_b64) }
pub fn aes256_gcm_seal(key_hex: String, nonce_hex: String, aad: String, plaintext: String) -> Result<String, String> { tls::aes256_gcm_seal_b64(&key_hex, &nonce_hex, &aad, &plaintext) }
pub fn aes256_gcm_open(key_hex: String, nonce_hex: String, aad: String, ciphertext_b64: String) -> Result<String, String> { tls::aes256_gcm_open_b64(&key_hex, &nonce_hex, &aad, &ciphertext_b64) }
pub fn connect_mtls(host: String, port: i64, alpn: String, ca_pem: String, client_cert_pem: String, client_key_pem: String) -> Result<i64, String> { tls::tls_connect_mtls(&host, port, &alpn, &ca_pem, &client_cert_pem, &client_key_pem) }
pub fn https_fetch_mtls(method: String, url: String, body: String, headers_json: String, ca_pem: String, client_cert_pem: String, client_key_pem: String) -> Result<String, String> { tls::https_fetch_mtls_json(&method, &url, &body, &headers_json, &ca_pem, &client_cert_pem, &client_key_pem) }
pub fn check_revocation(leaf_pem: String, issuer_pem: String, source: String) -> Result<String, String> { tls::check_revocation_json(&leaf_pem, &issuer_pem, &source) }
pub fn x25519_keypair() -> String { tls::x25519_keypair_json() }
pub fn x25519_shared(secret_hex: String, peer_public_hex: String) -> Result<String, String> { tls::x25519_shared_hex(&secret_hex, &peer_public_hex) }
pub fn chacha20_seal(key_hex: String, nonce_hex: String, aad: String, plaintext: String) -> Result<String, String> { tls::chacha20_seal_b64(&key_hex, &nonce_hex, &aad, &plaintext) }
pub fn chacha20_open(key_hex: String, nonce_hex: String, aad: String, ciphertext_b64: String) -> Result<String, String> { tls::chacha20_open_b64(&key_hex, &nonce_hex, &aad, &ciphertext_b64) }
"#,
            );
            Some(s)
        }
        "clarity:async" => {
            let mut s = embed_rs_eng(false, false, false, true, false, None);
            s.push_str(
                r#"use _eng::std_pkgs::async_rt;
pub fn set_deterministic(enabled: bool) -> bool { async_rt::set_deterministic(enabled) }
pub fn is_deterministic() -> bool { async_rt::is_deterministic() }
pub fn now_ms() -> i64 { async_rt::now_ms() }
pub fn set_clock_ms(ms: i64) { async_rt::set_clock_ms(ms) }
pub fn advance_clock(ms: i64) -> i64 { async_rt::advance_clock_ms(ms) }
pub fn sleep(ms: i64) -> i64 { async_rt::sleep_ms(ms) }
pub fn race_two(label_a: String, delay_a: i64, label_b: String, delay_b: i64) -> String {
    async_rt::race_two(&label_a, delay_a, &label_b, delay_b)
}
pub fn race_with_timeout(labels: Vec<String>, delays: Vec<i64>, timeout_ms: i64) -> Result<String, String> {
    let entries: Vec<(String, i64)> = labels.into_iter().enumerate().map(|(i, l)| (l, delays.get(i).copied().unwrap_or(0))).collect();
    async_rt::race_with_timeout(&entries, timeout_ms)
}
pub fn parallel_all(labels: Vec<String>, delays: Vec<i64>) -> Vec<String> {
    let entries: Vec<(String, i64)> = labels.into_iter().enumerate().map(|(i, l)| (l, delays.get(i).copied().unwrap_or(0))).collect();
    async_rt::parallel_all(&entries)
}
"#,
            );
            Some(s)
        }
        "clarity:compress" => {
            let mut s = embed_rs_eng(false, true, false, false, true, None);
            s.push_str(
                r#"use std::collections::BTreeMap;
use _eng::std_pkgs::{self, compress};
pub fn gzip_text(text: String) -> String { std_pkgs::base64_encode(&compress::gzip_compress(text.as_bytes())) }
pub fn gunzip_text(b64: String) -> Result<String, String> {
    std_pkgs::base64_decode(&b64).and_then(|b| compress::gzip_decompress(&b)).map(|b| String::from_utf8_lossy(&b).into_owned())
}
pub fn zlib_text(text: String) -> String { std_pkgs::base64_encode(&compress::zlib_compress(text.as_bytes())) }
pub fn unzlib_text(b64: String) -> Result<String, String> {
    std_pkgs::base64_decode(&b64).and_then(|b| compress::zlib_decompress(&b)).map(|b| String::from_utf8_lossy(&b).into_owned())
}
pub fn lz4_text(text: String) -> String { std_pkgs::base64_encode(&compress::lz4_compress(text.as_bytes())) }
pub fn unlz4_text(b64: String) -> Result<String, String> {
    std_pkgs::base64_decode(&b64).and_then(|b| compress::lz4_decompress(&b)).map(|b| String::from_utf8_lossy(&b).into_owned())
}
pub fn zstd_text(text: String) -> String { std_pkgs::base64_encode(&compress::zstd_compress(text.as_bytes())) }
pub fn unzstd_text(b64: String) -> Result<String, String> {
    std_pkgs::base64_decode(&b64).and_then(|b| compress::zstd_decompress(&b)).map(|b| String::from_utf8_lossy(&b).into_owned())
}
pub fn snappy_text(text: String) -> String { std_pkgs::base64_encode(&compress::snappy_compress(text.as_bytes())) }
pub fn unsnappy_text(b64: String) -> Result<String, String> {
    std_pkgs::base64_decode(&b64).and_then(|b| compress::snappy_decompress(&b)).map(|b| String::from_utf8_lossy(&b).into_owned())
}
pub fn tar_pack(names: Vec<String>, contents: Vec<String>) -> String {
    let mut m = BTreeMap::new();
    for (i, n) in names.into_iter().enumerate() { m.insert(n, contents.get(i).cloned().unwrap_or_default().into_bytes()); }
    std_pkgs::base64_encode(&compress::tar_create(&m))
}
pub fn tar_list(b64: String) -> Result<Vec<String>, String> {
    std_pkgs::base64_decode(&b64).and_then(|b| compress::tar_extract(&b)).map(|m| m.into_keys().collect())
}
pub fn tar_read(b64: String, name: String) -> Result<String, String> {
    std_pkgs::base64_decode(&b64).and_then(|b| compress::tar_extract(&b)).and_then(|m| {
        m.get(&name).map(|v| String::from_utf8_lossy(v).into_owned()).ok_or_else(|| format!("entry '{}' not found", name))
    })
}
pub fn zip_pack(names: Vec<String>, contents: Vec<String>) -> String {
    let mut m = BTreeMap::new();
    for (i, n) in names.into_iter().enumerate() { m.insert(n, contents.get(i).cloned().unwrap_or_default().into_bytes()); }
    std_pkgs::base64_encode(&compress::zip_create(&m))
}
pub fn zip_list(b64: String) -> Result<Vec<String>, String> {
    std_pkgs::base64_decode(&b64).and_then(|b| compress::zip_extract(&b)).map(|m| m.into_keys().collect())
}
pub fn zip_read(b64: String, name: String) -> Result<String, String> {
    std_pkgs::base64_decode(&b64).and_then(|b| compress::zip_extract(&b)).and_then(|m| {
        m.get(&name).map(|v| String::from_utf8_lossy(v).into_owned()).ok_or_else(|| format!("entry '{}' not found", name))
    })
}
"#,
            );
            Some(s)
        }
        "clarity:regex" => {
            let mut s = embed_rs_eng(
                false,
                false,
                false,
                false,
                false,
                Some(("regex", include_str!("../std_pkgs/regex.rs"))),
            );
            s.push_str(
                r#"use _eng::std_pkgs::regex as rx;
pub fn is_match(pattern: String, text: String) -> Result<bool, String> { rx::is_match(&pattern, &text) }
pub fn find(pattern: String, text: String) -> Result<Option<String>, String> { rx::find(&pattern, &text) }
pub fn find_all(pattern: String, text: String) -> Result<Vec<String>, String> { rx::find_all(&pattern, &text) }
pub fn captures(pattern: String, text: String) -> Result<Vec<String>, String> { rx::captures(&pattern, &text) }
pub fn replace_all(pattern: String, text: String, replacement: String) -> Result<String, String> { rx::replace_all(&pattern, &text, &replacement) }
pub fn split(pattern: String, text: String) -> Result<Vec<String>, String> { rx::split(&pattern, &text) }
"#,
            );
            Some(s)
        }
        "clarity:data" => {
            let mut s = embed_rs_eng(
                true,
                true,
                true,
                true,
                false,
                Some(("data", include_str!("../std_pkgs/data.rs"))),
            );
            s.push_str(
                r#"use _eng::std_pkgs::{self, data};
pub fn toml_parse(input: String) -> Result<String, String> { data::toml_parse_json(&input) }
pub fn toml_stringify(json: String) -> Result<String, String> { data::toml_stringify_json(&json) }
pub fn yaml_parse(input: String) -> Result<String, String> { data::yaml_parse_json(&input) }
pub fn yaml_stringify(json: String) -> Result<String, String> { data::yaml_stringify_json(&json) }
pub fn csv_parse(input: String) -> String { data::csv_parse_json(&input) }
pub fn csv_stringify(json: String) -> Result<String, String> { data::csv_stringify_json(&json) }
pub fn base64_encode(text: String) -> String { std_pkgs::base64_encode(text.as_bytes()) }
pub fn base64_decode(b64: String) -> Result<String, String> { std_pkgs::base64_decode(&b64).map(|b| String::from_utf8_lossy(&b).into_owned()) }
pub fn hex_encode(text: String) -> String { std_pkgs::hex_encode(text.as_bytes()) }
pub fn hex_decode(hex: String) -> Result<String, String> { std_pkgs::hex_decode(&hex).map(|b| String::from_utf8_lossy(&b).into_owned()) }
pub fn sha256(text: String) -> String { std_pkgs::sha256_hex(text.as_bytes()) }
pub fn hmac_sha256(key: String, message: String) -> String { std_pkgs::hmac_sha256_hex(key.as_bytes(), message.as_bytes()) }
pub fn blake3(text: String) -> String { std_pkgs::blake3_hex(text.as_bytes()) }
pub fn crc32(text: String) -> i64 { std_pkgs::crc32(text.as_bytes()) as i64 }
pub fn diff_lines(left: String, right: String) -> String { data::diff_lines(&left, &right) }
pub fn fuzzy_score(query: String, candidate: String) -> i64 { data::fuzzy_score(&query, &candidate) }
pub fn fuzzy_filter(query: String, candidates: Vec<String>) -> Vec<String> { data::fuzzy_filter(&query, &candidates) }
pub fn cbor_encode(json: String) -> Result<String, String> { data::cbor_encode_json(&json) }
pub fn cbor_decode(b64: String) -> Result<String, String> { data::cbor_decode_json(&b64) }
pub fn msgpack_encode(json: String) -> Result<String, String> { data::msgpack_encode_json(&json) }
pub fn msgpack_decode(b64: String) -> Result<String, String> { data::msgpack_decode_json(&b64) }
pub fn markdown_to_html(input: String) -> String { data::markdown_to_html(&input) }
pub fn highlight_code(lang: String, code: String) -> String { data::highlight_code(&lang, &code) }
"#,
            );
            Some(s)
        }
        "clarity:kv" => {
            let mut s = embed_rs_eng(
                true,
                true,
                false,
                true,
                false,
                Some(("data", include_str!("../std_pkgs/data.rs"))),
            );
            s.push_str(
                r#"use _eng::std_pkgs::data;
pub fn open_memory() -> i64 { data::kv_open_memory() }
pub fn open_file(path: String) -> Result<i64, String> { data::kv_open_file(&path) }
pub fn set(handle: i64, key: String, value: String) -> bool { data::kv_set(handle, &key, &value, 0) }
pub fn put(handle: i64, key: String, value: String) -> bool { data::kv_set(handle, &key, &value, 0) }
pub fn set_ex(handle: i64, key: String, value: String, ttl_ms: i64) -> bool { data::kv_set(handle, &key, &value, ttl_ms) }
pub fn get(handle: i64, key: String) -> Option<String> { data::kv_get(handle, &key) }
pub fn delete(handle: i64, key: String) -> bool { data::kv_delete(handle, &key) }
pub fn incr(handle: i64, key: String, delta: i64) -> i64 { data::kv_incr(handle, &key, delta) }
pub fn prefix_scan(handle: i64, prefix: String) -> Vec<String> { data::kv_prefix_scan(handle, &prefix) }
pub fn close(handle: i64) -> bool { data::kv_close(handle) }
"#,
            );
            Some(s)
        }
        "clarity:media" => {
            let mut s = embed_rs_eng(
                true,
                true,
                false,
                false,
                true,
                Some(("media", include_str!("../std_pkgs/media.rs"))),
            );
            s.push_str(
                r#"use _eng::std_pkgs::media;
pub fn image_create(width: i64, height: i64, bg_hex: String) -> i64 { media::image_create(width, height, &bg_hex) }
pub fn image_fill_rect(handle: i64, x: i64, y: i64, w: i64, h: i64, hex: String) -> bool { media::image_fill_rect(handle, x, y, w, h, &hex) }
pub fn image_draw_line(handle: i64, x0: i64, y0: i64, x1: i64, y1: i64, hex: String) -> bool { media::image_draw_line(handle, x0, y0, x1, y1, &hex) }
pub fn image_fill_circle(handle: i64, cx: i64, cy: i64, r: i64, hex: String) -> bool { media::image_fill_circle(handle, cx, cy, r, &hex) }
pub fn image_draw_text(handle: i64, x: i64, y: i64, text: String, hex: String, scale: i64) -> bool { media::image_draw_text(handle, x, y, &text, &hex, scale) }
pub fn image_encode_png(handle: i64) -> Result<String, String> { media::image_encode_png_b64(handle) }
pub fn image_encode_svg(handle: i64) -> Result<String, String> { media::image_encode_svg(handle) }
pub fn image_close(handle: i64) -> bool { media::image_close(handle) }
pub fn audio_sine_wav(freq_hz: f64, duration_ms: i64, sample_rate: i64) -> String { media::audio_sine_wav_b64(freq_hz, duration_ms, sample_rate) }
pub fn audio_square_wav(freq_hz: f64, duration_ms: i64, sample_rate: i64) -> String { media::audio_square_wav_b64(freq_hz, duration_ms, sample_rate) }
pub fn rgb_to_hex(r: i64, g: i64, b: i64) -> String { media::rgb_to_hex(r, g, b) }
pub fn hex_to_rgb(hex: String) -> String { media::hex_to_rgb_json(&hex) }
pub fn hsl_to_hex(h: f64, s: f64, l: f64) -> String { media::hsl_to_hex(h, s, l) }
pub fn blend_hex(a: String, b: String, t: f64) -> String { media::blend_hex(&a, &b, t) }
pub fn contrast_ratio(a: String, b: String) -> f64 { media::contrast_ratio(&a, &b) }
pub fn sin(x: f64) -> f64 { x.sin() }
pub fn cos(x: f64) -> f64 { x.cos() }
pub fn tan(x: f64) -> f64 { x.tan() }
pub fn sqrt(x: f64) -> f64 { x.sqrt() }
pub fn pow(x: f64, y: f64) -> f64 { x.powf(y) }
pub fn ln(x: f64) -> f64 { x.ln() }
pub fn exp(x: f64) -> f64 { x.exp() }
"#,
            );
            Some(s)
        }
        "clarity:telemetry" => {
            let mut s = embed_rs_eng(
                true,
                true,
                false,
                true,
                false,
                Some(("data", include_str!("../std_pkgs/data.rs"))),
            );
            s.push_str(
                r#"use _eng::std_pkgs::data;
pub fn span_start(name: String, parent_id: i64, attrs_json: String) -> i64 { data::span_start(&name, parent_id, &attrs_json) }
pub fn span_end(span_id: i64, status: String) -> bool { data::span_end(span_id, &status) }
pub fn spans_export_json() -> String { data::spans_export_json() }
pub fn counter_inc(name: String, delta: f64) -> f64 { data::counter_inc(&name, delta) }
pub fn gauge_set(name: String, value: f64) -> f64 { data::gauge_set(&name, value) }
pub fn histogram_observe(name: String, value: f64) -> i64 { data::histogram_observe(&name, value) }
pub fn export_prometheus() -> String { data::export_prometheus() }
pub fn reset() -> bool { data::telemetry_reset() }
"#,
            );
            Some(s)
        }
        "clarity:pg" => {
            let mut s = embed_rs_eng_multi(
                true,
                true,
                false,
                false,
                false,
                &[
                    ("sql", RS_SQL_HOOK_SHIM),
                    ("http", include_str!("../std_pkgs/http.rs")),
                    ("http2", include_str!("../std_pkgs/http2.rs")),
                    ("tls", include_str!("../std_pkgs/tls.rs")),
                    ("x509", include_str!("../std_pkgs/x509.rs")),
                ],
            );
            s.push_str("#[allow(dead_code, unused_imports, unused_variables, clippy::all)]\nmod _proto {\n");
            s.push_str(&rewrite_crate_imports(
                include_str!("../std_pkgs/protocols.rs"),
                "super::_eng::",
            ));
            s.push_str("\n}\n");
            s.push_str(
                r#"pub fn connect(host: String, port: i64, user: String, database: String, password: String) -> Result<i64, String> { _proto::pg_connect(&host, port, &user, &database, &password) }
pub fn query_json(handle: i64, query: String) -> Result<String, String> { _proto::pg_query_json(handle, &query) }
pub fn exec(handle: i64, query: String) -> Result<i64, String> { _proto::pg_exec(handle, &query) }
pub fn close(handle: i64) -> bool { _proto::pg_close(handle) }
pub fn encode_startup(user: String, database: String) -> String { _proto::pg_encode_startup(&user, &database) }
pub fn encode_query(query: String) -> String { _proto::pg_encode_query(&query) }
pub fn mock_server_start(addr: String, sql_handle: i64, max_queries: i64) -> Result<String, String> { _proto::pg_mock_server_start(&addr, sql_handle, max_queries) }
pub fn mock_server_start_scram(addr: String, sql_handle: i64, password: String, max_queries: i64) -> Result<String, String> { _proto::pg_mock_server_start_scram(&addr, sql_handle, &password, max_queries) }
pub fn pbkdf2_sha256(password: String, salt: String, iterations: i64) -> String { _eng::std_pkgs::hex_encode(&_proto::pbkdf2_hmac_sha256(password.as_bytes(), salt.as_bytes(), iterations.max(1) as u32)) }
"#,
            );
            Some(s)
        }
        "clarity:redis" => {
            let mut s = embed_rs_eng_multi(
                true,
                true,
                false,
                false,
                false,
                &[
                    ("sql", RS_SQL_HOOK_SHIM),
                    ("http", include_str!("../std_pkgs/http.rs")),
                    ("http2", include_str!("../std_pkgs/http2.rs")),
                    ("tls", include_str!("../std_pkgs/tls.rs")),
                    ("x509", include_str!("../std_pkgs/x509.rs")),
                ],
            );
            s.push_str("#[allow(dead_code, unused_imports, unused_variables, clippy::all)]\nmod _proto {\n");
            s.push_str(&rewrite_crate_imports(
                include_str!("../std_pkgs/protocols.rs"),
                "super::_eng::",
            ));
            s.push_str("\n}\n");
            s.push_str(
                r#"pub fn connect(host: String, port: i64) -> Result<i64, String> { _proto::redis_connect(&host, port) }
pub fn ping(handle: i64) -> Result<String, String> { _proto::redis_ping(handle) }
pub fn set(handle: i64, key: String, value: String) -> Result<bool, String> { _proto::redis_set(handle, &key, &value) }
pub fn put(handle: i64, key: String, value: String) -> Result<bool, String> { _proto::redis_set(handle, &key, &value) }
pub fn set_ex(handle: i64, key: String, value: String, ttl_sec: i64) -> Result<bool, String> { _proto::redis_set_ex(handle, &key, &value, ttl_sec) }
pub fn get(handle: i64, key: String) -> Result<Option<String>, String> { _proto::redis_get(handle, &key) }
pub fn del(handle: i64, key: String) -> Result<i64, String> { _proto::redis_del(handle, &key) }
pub fn incr(handle: i64, key: String) -> Result<i64, String> { _proto::redis_incr(handle, &key) }
pub fn hset(handle: i64, key: String, field: String, value: String) -> Result<i64, String> { _proto::redis_hset(handle, &key, &field, &value) }
pub fn hget(handle: i64, key: String, field: String) -> Result<Option<String>, String> { _proto::redis_hget(handle, &key, &field) }
pub fn lpush(handle: i64, key: String, value: String) -> Result<i64, String> { _proto::redis_lpush(handle, &key, &value) }
pub fn lrange(handle: i64, key: String, start: i64, stop: i64) -> Result<Vec<String>, String> { _proto::redis_lrange(handle, &key, start, stop) }
pub fn command(handle: i64, args: Vec<String>) -> Result<String, String> { _proto::redis_command_json(handle, &args) }
pub fn close(handle: i64) -> bool { _proto::redis_close(handle) }
pub fn encode_resp(parts: Vec<String>) -> String { _proto::resp_encode_command(&parts) }
pub fn decode_resp(raw: String) -> Result<String, String> { _proto::resp_decode_json(&raw) }
pub fn mock_server_start(addr: String, max_commands: i64) -> Result<String, String> { _proto::redis_mock_server_start(&addr, max_commands) }
"#,
            );
            Some(s)
        }
        "clarity:grpc" => {
            let mut s = embed_rs_eng_multi(
                true,
                true,
                false,
                false,
                false,
                &[
                    ("sql", RS_SQL_HOOK_SHIM),
                    ("http", include_str!("../std_pkgs/http.rs")),
                    ("http2", include_str!("../std_pkgs/http2.rs")),
                    ("tls", include_str!("../std_pkgs/tls.rs")),
                    ("x509", include_str!("../std_pkgs/x509.rs")),
                ],
            );
            s.push_str("#[allow(dead_code, unused_imports, unused_variables, clippy::all)]\nmod _proto {\n");
            s.push_str(&rewrite_crate_imports(
                include_str!("../std_pkgs/protocols.rs"),
                "super::_eng::",
            ));
            s.push_str("\n}\n");
            s.push_str(
                r#"pub fn proto_encode(json: String) -> Result<String, String> { _proto::proto_encode_json(&json) }
pub fn proto_decode(b64: String) -> Result<String, String> { _proto::proto_decode_json(&b64) }
pub fn frame_encode(payload_b64: String, compressed: bool) -> Result<String, String> { _proto::grpc_frame_encode(&payload_b64, compressed) }
pub fn frame_decode(frame_b64: String) -> Result<String, String> { _proto::grpc_frame_decode(&frame_b64) }
pub fn service_new(name: String) -> i64 { _proto::grpc_service_new(&name) }
pub fn service_add_method(handle: i64, method: String, response_template: String) -> bool { _proto::grpc_service_add_method(handle, &method, &response_template) }
pub fn call_loopback(handle: i64, method: String, request_json: String) -> String { _proto::grpc_call_loopback(handle, &method, &request_json) }
pub fn server_start(handle: i64, addr: String, max_requests: i64) -> Result<String, String> { _proto::grpc_server_start(handle, &addr, max_requests) }
pub fn call_tcp(addr: String, service: String, method: String, request_json: String) -> Result<String, String> { _proto::grpc_call_tcp(&addr, &service, &method, &request_json) }
pub fn h2_server_start(handle: i64, addr: String, max_requests: i64) -> Result<String, String> { _proto::grpc_h2_server_start(handle, &addr, max_requests) }
pub fn call_h2(addr: String, service: String, method: String, request_json: String) -> Result<String, String> { _proto::grpc_call_h2(&addr, &service, &method, &request_json) }
pub fn service_close(handle: i64) -> bool { _proto::grpc_service_close(handle) }
"#,
            );
            Some(s)
        }
        _ => None,
    }
}
