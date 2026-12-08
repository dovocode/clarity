use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpStream;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use clarity::ast::Target;
use clarity::codegen;
use clarity::compile_path;
use clarity::diagnostics::render_diagnostics;

fn run_cmd(dir: &Path, program: &str, args: &[&str]) -> String {
    let output = Command::new(program)
        .args(args)
        .current_dir(dir)
        .output()
        .unwrap_or_else(|e| panic!("Failed to launch '{}' in {}: {}", program, dir.display(), e));
    if !output.status.success() {
        panic!(
            "Command '{} {}' failed in {} (status {}):\n--- STDOUT ---\n{}\n--- STDERR ---\n{}",
            program,
            args.join(" "),
            dir.display(),
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    }
    String::from_utf8_lossy(&output.stdout).to_string()
}

fn work_dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join("clarity_e2e_http").join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn raw_http_get(addr: &str, path: &str) -> (u16, String) {
    let mut stream = TcpStream::connect(addr)
        .unwrap_or_else(|e| panic!("Failed to connect to {}: {}", addr, e));
    let req = format!(
        "GET {} HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n",
        path
    );
    stream.write_all(req.as_bytes()).expect("write request");
    let mut raw = String::new();
    stream.read_to_string(&mut raw).expect("read response");
    let (head, body) = raw.split_once("\r\n\r\n").expect("valid http response");
    let status: u16 = head
        .lines()
        .next()
        .expect("status line")
        .split_whitespace()
        .nth(1)
        .expect("status code")
        .parse()
        .expect("u16 status");
    (status, body.to_string())
}

#[test]
fn e2e_http_ts_hono() {
    let (_, checked) = compile_path(Path::new("examples/http-ts-hono"), &[Target::TypeScript])
        .unwrap_or_else(|(sources, diags)| panic!("{}", render_diagnostics(&diags, &sources)));

    let dir = work_dir("http-ts-hono");
    codegen::generate_for_target(&checked, Target::TypeScript)
        .write_to_dir(&dir)
        .expect("write hono project");

    run_cmd(&dir, "pnpm", &["install", "--silent"]);
    run_cmd(&dir, "pnpm", &["exec", "tsc"]);

    let probe = r#"
import assert from "node:assert/strict";
import { createApp } from "./dist/server.js";

const app = createApp();
for (const [path, status, expected] of [
  ["/health", 200, "ok"],
  ["/orders/42", 200, "order#42: Espresso Grinder (24900 cents)"],
  ["/orders/999", 404, "Order 999 not found"],
  ["/orders/abc", 400, "Invalid order id: abc"],
]) {
  const res = await app.request(path);
  assert.equal(res.status, status, `status for ${path}`);
  assert.equal(await res.text(), expected, `body for ${path}`);
}
console.log("HONO_OK");
"#;
    fs::write(dir.join("probe.mjs"), probe).expect("write probe");
    let out = run_cmd(&dir, "node", &["probe.mjs"]);
    assert_eq!(out.trim(), "HONO_OK");
}

#[test]
fn e2e_http_ts_express() {
    let (_, checked) = compile_path(Path::new("examples/http-ts-express"), &[Target::TypeScript])
        .unwrap_or_else(|(sources, diags)| panic!("{}", render_diagnostics(&diags, &sources)));

    let dir = work_dir("http-ts-express");
    codegen::generate_for_target(&checked, Target::TypeScript)
        .write_to_dir(&dir)
        .expect("write express project");

    run_cmd(&dir, "pnpm", &["install", "--silent"]);
    run_cmd(&dir, "pnpm", &["exec", "tsc"]);

    let probe = r#"
import assert from "node:assert/strict";
import { createApp } from "./dist/server.js";

const app = createApp();
const server = await new Promise((resolve) => {
  const s = app.listen(0, "127.0.0.1", () => resolve(s));
});
const { port } = server.address();
try {
  for (const [path, status, expected] of [
    ["/health", 200, "ok"],
    ["/orders/42", 200, "order#42: Espresso Grinder (24900 cents)"],
    ["/orders/999", 404, "Order 999 not found"],
    ["/orders/abc", 400, "Invalid order id: abc"],
  ]) {
    const res = await fetch(`http://127.0.0.1:${port}${path}`);
    assert.equal(res.status, status, `status for ${path}`);
    assert.equal(await res.text(), expected, `body for ${path}`);
  }
  console.log("EXPRESS_OK");
} finally {
  server.close();
}
"#;
    fs::write(dir.join("probe.mjs"), probe).expect("write probe");
    let out = run_cmd(&dir, "node", &["probe.mjs"]);
    assert_eq!(out.trim(), "EXPRESS_OK");
}

#[test]
fn e2e_http_ts_nestjs_pure_clarity() {
    let (_, checked) = compile_path(Path::new("examples/http-ts-nestjs"), &[Target::TypeScript])
        .unwrap_or_else(|(sources, diags)| panic!("{}", render_diagnostics(&diags, &sources)));

    let dir = work_dir("http-ts-nestjs");
    codegen::generate_for_target(&checked, Target::TypeScript)
        .write_to_dir(&dir)
        .expect("write nestjs project");

    run_cmd(&dir, "pnpm", &["install", "--silent"]);
    run_cmd(&dir, "pnpm", &["exec", "tsc"]);

    let probe = r#"
import assert from "node:assert/strict";
import { createApp } from "./dist/server.js";

const app = await createApp();
await app.listen(0, "127.0.0.1");
const baseUrl = await app.getUrl();
try {
  for (const [path, status, expected] of [
    ["/health", 200, "ok"],
    ["/orders/42", 200, "order#42: Espresso Grinder (24900 cents)"],
    ["/orders/999", 404, "Order 999 not found"],
    ["/orders/abc", 400, "Invalid order id: abc"],
  ]) {
    const res = await fetch(`${baseUrl}${path}`);
    assert.equal(res.status, status, `status for ${path}`);
    assert.equal(await res.text(), expected, `body for ${path}`);
  }
  console.log("NESTJS_OK");
} finally {
  await app.close();
}
"#;
    fs::write(dir.join("probe.mjs"), probe).expect("write probe");
    let out = run_cmd(&dir, "node", &["probe.mjs"]);
    assert_eq!(out.trim(), "NESTJS_OK");
}

#[test]
fn e2e_http_go_stdlib() {
    let (_, checked) = compile_path(Path::new("examples/http-go-stdlib"), &[Target::Go])
        .unwrap_or_else(|(sources, diags)| panic!("{}", render_diagnostics(&diags, &sources)));

    let dir = work_dir("http-go-stdlib");
    codegen::generate_for_target(&checked, Target::Go)
        .write_to_dir(&dir)
        .expect("write go stdlib http project");

    let go_test = r#"package main

import (
	"example.com/http-go-stdlib/server"
	"io"
	"net/http"
	"net/http/httptest"
	"testing"
)

func TestRoutes(t *testing.T) {
	ts := httptest.NewServer(server.CreateMux())
	defer ts.Close()

	cases := []struct {
		path   string
		status int
		body   string
	}{
		{"/health", 200, "ok"},
		{"/orders/42", 200, "order#42: Espresso Grinder (24900 cents)"},
		{"/orders/999", 404, "Order 999 not found"},
		{"/orders/abc", 400, "Invalid order id: abc"},
	}

	for _, tc := range cases {
		resp, err := http.Get(ts.URL + tc.path)
		if err != nil {
			t.Fatalf("GET %s failed: %v", tc.path, err)
		}
		b, _ := io.ReadAll(resp.Body)
		resp.Body.Close()
		if resp.StatusCode != tc.status || string(b) != tc.body {
			t.Fatalf("GET %s: got (%d, %q), want (%d, %q)", tc.path, resp.StatusCode, string(b), tc.status, tc.body)
		}
	}
}
"#;
    fs::write(dir.join("http_test.go"), go_test).expect("write go test");
    run_cmd(&dir, "go", &["mod", "tidy"]);
    run_cmd(&dir, "go", &["test", "-v", "./..."]);
}

#[test]
fn e2e_http_go_chi() {
    let (_, checked) = compile_path(Path::new("examples/http-go-chi"), &[Target::Go])
        .unwrap_or_else(|(sources, diags)| panic!("{}", render_diagnostics(&diags, &sources)));

    let dir = work_dir("http-go-chi");
    codegen::generate_for_target(&checked, Target::Go)
        .write_to_dir(&dir)
        .expect("write go chi project");

    let go_test = r#"package main

import (
	"example.com/http-go-chi/server"
	"io"
	"net/http"
	"net/http/httptest"
	"testing"
)

func TestChiRoutes(t *testing.T) {
	ts := httptest.NewServer(server.CreateRouter())
	defer ts.Close()

	cases := []struct {
		path   string
		status int
		body   string
	}{
		{"/health", 200, "ok"},
		{"/orders/42", 200, "order#42: Espresso Grinder (24900 cents)"},
		{"/orders/999", 404, "Order 999 not found"},
		{"/orders/abc", 400, "Invalid order id: abc"},
	}

	for _, tc := range cases {
		resp, err := http.Get(ts.URL + tc.path)
		if err != nil {
			t.Fatalf("GET %s failed: %v", tc.path, err)
		}
		b, _ := io.ReadAll(resp.Body)
		resp.Body.Close()
		if resp.StatusCode != tc.status || string(b) != tc.body {
			t.Fatalf("GET %s: got (%d, %q), want (%d, %q)", tc.path, resp.StatusCode, string(b), tc.status, tc.body)
		}
	}
}
"#;
    fs::write(dir.join("http_test.go"), go_test).expect("write go chi test");
    run_cmd(&dir, "go", &["mod", "tidy"]);
    run_cmd(&dir, "go", &["test", "-v", "./..."]);
}

#[test]
fn e2e_http_rust_tiny_http() {
    let (_, checked) = compile_path(Path::new("examples/http-rust-tiny-http"), &[Target::Rust])
        .unwrap_or_else(|(sources, diags)| panic!("{}", render_diagnostics(&diags, &sources)));

    let dir = work_dir("http-rust-tiny-http");
    codegen::generate_for_target(&checked, Target::Rust)
        .write_to_dir(&dir)
        .expect("write tiny_http project");

    run_cmd(&dir, "cargo", &["build", "--quiet"]);
    let bin = dir.join("target/debug/http_rust_tiny_http");
    let mut child = Command::new(&bin)
        .env("CLARITY_ADDR", "127.0.0.1:0")
        .env("CLARITY_MAX_REQUESTS", "4")
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn tiny_http binary");

    let stdout = child.stdout.take().expect("stdout");
    let mut reader = BufReader::new(stdout);
    let mut first_line = String::new();
    reader.read_line(&mut first_line).expect("read listening line");
    let addr = first_line
        .trim()
        .strip_prefix("LISTENING http://")
        .unwrap_or_else(|| panic!("Unexpected startup line: {:?}", first_line));

    assert_eq!(raw_http_get(addr, "/health"), (200, "ok".to_string()));
    assert_eq!(
        raw_http_get(addr, "/orders/42"),
        (200, "order#42: Espresso Grinder (24900 cents)".to_string())
    );
    assert_eq!(
        raw_http_get(addr, "/orders/999"),
        (404, "Order 999 not found".to_string())
    );
    assert_eq!(
        raw_http_get(addr, "/orders/abc"),
        (400, "Invalid order id: abc".to_string())
    );

    let mut second_line = String::new();
    reader.read_line(&mut second_line).expect("read handled count");
    assert_eq!(second_line.trim(), "Handled 4 request(s)");
    let status = child.wait().expect("wait tiny_http");
    assert!(status.success());
}

#[test]
fn e2e_http_rust_axum() {
    let (_, checked) = compile_path(
        Path::new("examples/http-rust-axum/clarity"),
        &[Target::Rust],
    )
    .unwrap_or_else(|(sources, diags)| panic!("{}", render_diagnostics(&diags, &sources)));

    let dir = work_dir("http-rust-axum");
    fs::create_dir_all(dir.join("src")).expect("mkdir src");
    fs::copy("examples/http-rust-axum/Cargo.toml", dir.join("Cargo.toml")).expect("copy Cargo.toml");
    fs::copy("examples/http-rust-axum/src/main.rs", dir.join("src/main.rs")).expect("copy main.rs");

    codegen::generate_for_target(&checked, Target::Rust)
        .write_to_dir(&dir.join("generated/rust"))
        .expect("write clarity axum domain crate");

    run_cmd(&dir, "cargo", &["test", "--quiet"]);
}
