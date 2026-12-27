//! Zero-Dependency Pure-Rust BLAKE3 & Content-Addressed Proof Certificates.
//!
//! Provides:
//! 1. Full RFC/official-spec BLAKE3-256 cryptographic hashing (`blake3_hash`, `blake3_hex`)
//!    with multi-chunk Merkle tree chaining, `#![forbid(unsafe_code)]`, zero external crates.
//! 2. Whitespace- and comment-invariant canonical AST and SSA IR content hashing
//!    (`hash_checked_program`, `hash_ir_program`).
//! 3. Tamper-evident `ProofCertificate` serialization embedded directly in native ELF64
//!    `.note.clarity.proof` notes and WebAssembly `"clarity.proof"` custom sections.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use crate::ir::{IrInst, IrProgram, format_ir};
use crate::lsp::json::JsonValue;
use crate::types::{
    CheckedExpr, CheckedExprKind, CheckedFunctionBody, CheckedModule, CheckedProgram, CheckedStmt,
    CheckedStmtKind, CheckedStringPart, Type,
};

pub use crate::std_pkgs::blake3::{Blake3Hasher, blake3_hash, blake3_hex};

/// Lowercase hex form of a digest.
pub(crate) fn hex(digest: &[u8; 32]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    digest
        .iter()
        .flat_map(|byte| [byte >> 4, byte & 15])
        .map(|digit| char::from(DIGITS[usize::from(digit)]))
        .collect()
}

// ============================================================================
// Canonical Content-Addressed AST & IR Hashing (Span / Formatting Invariant)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionContentHash {
    pub name: String,
    pub ir_blake3: String,
}

fn write_len_prefixed(buf: &mut Vec<u8>, bytes: &[u8]) {
    buf.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
    buf.extend_from_slice(bytes);
}

fn write_str(buf: &mut Vec<u8>, s: &str) {
    write_len_prefixed(buf, s.as_bytes());
}

fn hash_type(buf: &mut Vec<u8>, ty: &Type) {
    write_str(buf, &format!("{:?}", ty));
}

fn hash_expr(buf: &mut Vec<u8>, expr: &CheckedExpr) {
    hash_type(buf, &expr.ty);
    match &expr.kind {
        CheckedExprKind::IntLit(v) => {
            buf.push(1);
            buf.extend_from_slice(&v.to_le_bytes());
        }
        CheckedExprKind::DecimalLit(v) => {
            buf.push(2);
            buf.extend_from_slice(&v.to_bits().to_le_bytes());
        }
        CheckedExprKind::BoolLit(b) => {
            buf.push(3);
            buf.push(u8::from(*b));
        }
        CheckedExprKind::StringLit(s) => {
            buf.push(4);
            write_str(buf, s);
        }
        CheckedExprKind::InterpolatedString(parts) => {
            buf.push(5);
            buf.extend_from_slice(&(parts.len() as u64).to_le_bytes());
            for p in parts {
                match p {
                    CheckedStringPart::Literal(s) => {
                        buf.push(0);
                        write_str(buf, s);
                    }
                    CheckedStringPart::Expr(e) => {
                        buf.push(1);
                        hash_expr(buf, e);
                    }
                }
            }
        }
        CheckedExprKind::LocalVar(n) => {
            buf.push(6);
            write_str(buf, n);
        }
        CheckedExprKind::SelfField(n) => {
            buf.push(7);
            write_str(buf, n);
        }
        CheckedExprKind::Unary { op, expr } => {
            buf.push(8);
            write_str(buf, &format!("{:?}", op));
            hash_expr(buf, expr);
        }
        CheckedExprKind::Binary { op, left, right } => {
            buf.push(9);
            write_str(buf, &format!("{:?}", op));
            hash_expr(buf, left);
            hash_expr(buf, right);
        }
        CheckedExprKind::Between {
            value,
            low,
            high,
            negated,
        } => {
            buf.push(10);
            buf.push(u8::from(*negated));
            hash_expr(buf, value);
            hash_expr(buf, low);
            hash_expr(buf, high);
        }
        CheckedExprKind::Call { callee, args } => {
            buf.push(11);
            write_str(buf, &format!("{:?}", callee));
            buf.extend_from_slice(&(args.len() as u64).to_le_bytes());
            for a in args {
                hash_expr(buf, a);
            }
        }
        CheckedExprKind::CapabilityCall {
            capability,
            module_id,
            method,
            args,
        } => {
            buf.push(12);
            write_str(buf, capability);
            buf.extend_from_slice(&(*module_id as u64).to_le_bytes());
            write_str(buf, method);
            buf.extend_from_slice(&(args.len() as u64).to_le_bytes());
            for a in args {
                hash_expr(buf, a);
            }
        }
        CheckedExprKind::Clamp { value, low, high } => {
            buf.push(13);
            hash_expr(buf, value);
            hash_expr(buf, low);
            hash_expr(buf, high);
        }
        CheckedExprKind::Percent {
            value,
            rate,
            subtract,
        } => {
            buf.push(14);
            buf.push(u8::from(*subtract));
            hash_expr(buf, value);
            hash_expr(buf, rate);
        }
        CheckedExprKind::RecordLit {
            module_id,
            name,
            fields,
        } => {
            buf.push(15);
            buf.extend_from_slice(&(*module_id as u64).to_le_bytes());
            write_str(buf, name);
            buf.extend_from_slice(&(fields.len() as u64).to_le_bytes());
            for (k, v) in fields {
                write_str(buf, k);
                hash_expr(buf, v);
            }
        }
        CheckedExprKind::FieldAccess { target, field } => {
            buf.push(16);
            hash_expr(buf, target);
            write_str(buf, field);
        }
        CheckedExprKind::ListLit(items) => {
            buf.push(17);
            buf.extend_from_slice(&(items.len() as u64).to_le_bytes());
            for it in items {
                hash_expr(buf, it);
            }
        }
        CheckedExprKind::IfExpr {
            condition,
            then_expr,
            else_expr,
        } => {
            buf.push(18);
            hash_expr(buf, condition);
            hash_expr(buf, then_expr);
            hash_expr(buf, else_expr);
        }
        CheckedExprKind::LengthOf(e) => {
            buf.push(19);
            hash_expr(buf, e);
        }
        CheckedExprKind::ItemAt { index, list } => {
            buf.push(20);
            hash_expr(buf, index);
            hash_expr(buf, list);
        }
        CheckedExprKind::OrDefault {
            expr,
            fallback,
            is_result,
        } => {
            buf.push(21);
            buf.push(u8::from(*is_result));
            hash_expr(buf, expr);
            hash_expr(buf, fallback);
        }
        CheckedExprKind::Rows {
            list,
            filters,
            order,
            take,
        } => {
            buf.push(22);
            hash_expr(buf, list);
            buf.extend_from_slice(&(filters.len() as u64).to_le_bytes());
            for f in filters {
                hash_expr(buf, f);
            }
            if let Some((col, desc)) = order {
                buf.push(1);
                write_str(buf, col);
                buf.push(u8::from(*desc));
            } else {
                buf.push(0);
            }
            if let Some(t) = take {
                buf.push(1);
                hash_expr(buf, t);
            } else {
                buf.push(0);
            }
        }
        other => {
            // Strip span-free deterministic debug tag for less frequent expression forms.
            buf.push(255);
            write_str(buf, &strip_spans_from_debug(&format!("{:?}", other)));
        }
    }
}

fn strip_spans_from_debug(raw: &str) -> String {
    // Removes `Span { file: FileId(...), start: ..., end: ... }` segments so
    // formatting/comments never affect the canonical content hash.
    let mut out = String::with_capacity(raw.len());
    let bytes = raw.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i..].starts_with(b"Span {") {
            let mut depth = 0usize;
            while i < bytes.len() {
                if bytes[i] == b'{' {
                    depth += 1;
                } else if bytes[i] == b'}' {
                    depth = depth.saturating_sub(1);
                    i += 1;
                    if depth == 0 {
                        break;
                    }
                    continue;
                }
                i += 1;
            }
            out.push_str("Span");
        } else {
            out.push(bytes[i] as char);
            i += 1;
        }
    }
    out
}

fn hash_stmt(buf: &mut Vec<u8>, stmt: &CheckedStmt) {
    match &stmt.kind {
        CheckedStmtKind::Let {
            name,
            ty,
            mutable,
            value,
        } => {
            buf.push(1);
            write_str(buf, name);
            hash_type(buf, ty);
            buf.push(u8::from(*mutable));
            hash_expr(buf, value);
        }
        CheckedStmtKind::Set { name, value } => {
            buf.push(2);
            write_str(buf, name);
            hash_expr(buf, value);
        }
        CheckedStmtKind::Return(opt) => {
            buf.push(3);
            if let Some(e) = opt {
                buf.push(1);
                hash_expr(buf, e);
            } else {
                buf.push(0);
            }
        }
        CheckedStmtKind::If {
            condition,
            then_stmts,
            else_stmts,
        } => {
            buf.push(4);
            hash_expr(buf, condition);
            hash_stmts(buf, then_stmts);
            if let Some(es) = else_stmts {
                buf.push(1);
                hash_stmts(buf, es);
            } else {
                buf.push(0);
            }
        }
        CheckedStmtKind::While {
            condition,
            invariants,
            decreases,
            body,
        } => {
            buf.push(5);
            hash_expr(buf, condition);
            buf.extend_from_slice(&(invariants.len() as u64).to_le_bytes());
            for inv in invariants {
                if let Some(lbl) = &inv.label {
                    buf.push(1);
                    write_str(buf, lbl);
                } else {
                    buf.push(0);
                }
                hash_expr(buf, &inv.expr);
            }
            if let Some(dec) = decreases {
                buf.push(1);
                hash_expr(buf, dec);
            } else {
                buf.push(0);
            }
            hash_stmts(buf, body);
        }
        CheckedStmtKind::Prove(e) => {
            buf.push(6);
            hash_expr(buf, e);
        }
        CheckedStmtKind::Provide {
            capabilities,
            bindings,
            body,
        } => {
            buf.push(7);
            buf.extend_from_slice(&(capabilities.len() as u64).to_le_bytes());
            for c in capabilities {
                write_str(buf, c);
            }
            buf.extend_from_slice(&(bindings.len() as u64).to_le_bytes());
            for b in bindings {
                write_str(buf, &b.capability);
                buf.extend_from_slice(&(b.handlers.len() as u64).to_le_bytes());
                for h in &b.handlers {
                    write_str(buf, &h.name);
                    hash_type(buf, &h.return_type);
                    hash_stmts(buf, &h.body);
                }
            }
            hash_stmts(buf, body);
        }
        CheckedStmtKind::Expr(e) => {
            buf.push(8);
            hash_expr(buf, e);
        }
        other => {
            buf.push(255);
            write_str(buf, &strip_spans_from_debug(&format!("{:?}", other)));
        }
    }
}

fn hash_stmts(buf: &mut Vec<u8>, stmts: &[CheckedStmt]) {
    buf.extend_from_slice(&(stmts.len() as u64).to_le_bytes());
    for s in stmts {
        hash_stmt(buf, s);
    }
}

/// Hashes a node through its debug form without spans. The node must not contain a hash map.
fn hash_debug(buf: &mut Vec<u8>, node: &impl std::fmt::Debug) {
    write_str(buf, &strip_spans_from_debug(&format!("{node:?}")));
}

/// Hashes declarations that change what a proof claims but that the main walk does not visit.
/// Without them, a source with a weaker refinement or budget would still match a certificate.
fn hash_proof_obligations(buf: &mut Vec<u8>, module: &CheckedModule) {
    hash_debug(buf, &module.type_aliases);
    hash_debug(buf, &module.choices);
    hash_debug(buf, &module.classes);
    hash_debug(buf, &module.capabilities);
    hash_debug(buf, &module.properties);
    for model in &module.models {
        hash_debug(buf, &(model.fairness, model.max_states, &model.symmetry_groups));
    }
    for func in &module.functions {
        hash_debug(
            buf,
            &(
                &func.param_refinements,
                &func.return_refinement,
                &func.requires,
                &func.ensures,
                &func.decreases,
                &func.budget,
            ),
        );
    }
}

fn hash_module(buf: &mut Vec<u8>, module: &CheckedModule) {
    write_str(buf, &module.name);
    hash_proof_obligations(buf, module);
    buf.extend_from_slice(&(module.records.len() as u64).to_le_bytes());
    for rec in &module.records {
        write_str(buf, &rec.name);
        buf.extend_from_slice(&(rec.fields.len() as u64).to_le_bytes());
        for (fnm, fty) in &rec.fields {
            write_str(buf, fnm);
            hash_type(buf, fty);
        }
        buf.extend_from_slice(&(rec.invariants.len() as u64).to_le_bytes());
        for inv in &rec.invariants {
            hash_expr(buf, &inv.expr);
        }
    }
    buf.extend_from_slice(&(module.capabilities.len() as u64).to_le_bytes());
    for cap in &module.capabilities {
        write_str(buf, &cap.name);
        buf.extend_from_slice(&(cap.methods.len() as u64).to_le_bytes());
        for m in &cap.methods {
            write_str(buf, &m.name);
            hash_type(buf, &m.return_type);
        }
    }
    buf.extend_from_slice(&(module.models.len() as u64).to_le_bytes());
    for model in &module.models {
        write_str(buf, &model.name);
        buf.extend_from_slice(&(model.state_fields.len() as u64).to_le_bytes());
        for st in &model.state_fields {
            write_str(buf, &st.name);
            hash_type(buf, &st.ty);
            hash_expr(buf, &st.initial);
        }
        buf.extend_from_slice(&(model.properties.len() as u64).to_le_bytes());
        for prop in &model.properties {
            write_str(buf, &strip_spans_from_debug(&format!("{:?}", prop)));
        }
        buf.extend_from_slice(&(model.transitions.len() as u64).to_le_bytes());
        for tr in &model.transitions {
            write_str(buf, &tr.name);
            if let Some(g) = &tr.guard {
                buf.push(1);
                hash_expr(buf, g);
            } else {
                buf.push(0);
            }
            hash_stmts(buf, &tr.body);
        }
    }
    buf.extend_from_slice(&(module.functions.len() as u64).to_le_bytes());
    for func in &module.functions {
        write_str(buf, &func.name);
        buf.push(u8::from(func.is_pure));
        buf.extend_from_slice(&(func.params.len() as u64).to_le_bytes());
        for (pn, pt) in &func.params {
            write_str(buf, pn);
            hash_type(buf, pt);
        }
        hash_type(buf, &func.return_type);
        for req in &func.requires {
            hash_expr(buf, &req.expr);
        }
        for ens in &func.ensures {
            hash_expr(buf, &ens.expr);
        }
        match &func.body {
            CheckedFunctionBody::Portable(stmts) => {
                buf.push(1);
                hash_stmts(buf, stmts);
            }
            CheckedFunctionBody::TargetSpecific(blocks) => {
                buf.push(2);
                let mut sorted: BTreeMap<&str, &Vec<CheckedStmt>> = BTreeMap::new();
                for (t, s) in blocks {
                    sorted.insert(t.as_str(), s);
                }
                buf.extend_from_slice(&(sorted.len() as u64).to_le_bytes());
                for (t, s) in sorted {
                    write_str(buf, t);
                    hash_stmts(buf, s);
                }
            }
        }
    }
}

/// Compute a whitespace- and comment-invariant BLAKE3-256 content hash of a
/// checked Clarity program (canonical AST + contracts + types + models).
pub fn hash_checked_program(program: &CheckedProgram) -> String {
    let mut buf = Vec::with_capacity(4096);
    buf.extend_from_slice(b"CLARITY-AST-V2\0");
    write_str(&mut buf, &program.config.name);
    buf.extend_from_slice(&(program.modules.len() as u64).to_le_bytes());
    for module in &program.modules {
        hash_module(&mut buf, module);
    }
    blake3_hex(&buf)
}

/// Compute a canonical BLAKE3-256 Merkle root and per-function content hashes
/// for a Clarity SSA `IrProgram`.
///
/// A function hash covers the function text and the content of the strings it loads, so it does not
/// change when another function gains a string. The root covers the string table and every function.
pub fn hash_ir_program(ir: &IrProgram) -> (String, Vec<FunctionContentHash>) {
    // Text and names never hold a raw newline, so this marker appears once per function.
    let text = format_ir(ir);
    let mut sections = text.split("\nfn @");
    let header = sections.next().unwrap_or_default();

    let mut function_hashes: Vec<FunctionContentHash> = ir
        .functions
        .iter()
        .zip(sections)
        .map(|(func, section)| {
            let mut hasher = Blake3Hasher::new();
            hasher.update(section.as_bytes());
            for inst in func.blocks.iter().flat_map(|block| &block.insts) {
                if let IrInst::ConstStr { str_id, .. } = inst
                    && let Some(content) = ir.strings.get(*str_id as usize)
                {
                    hasher.update(&(content.len() as u64).to_le_bytes());
                    hasher.update(content.as_bytes());
                }
            }
            FunctionContentHash {
                name: func.name.clone(),
                ir_blake3: hex(&hasher.finalize()),
            }
        })
        .collect();
    debug_assert_eq!(function_hashes.len(), ir.functions.len());
    function_hashes.sort_by(|a, b| a.name.cmp(&b.name));

    let mut merkle_input = Vec::new();
    merkle_input.extend_from_slice(b"CLARITY-IR-MERKLE-V2\0");
    write_str(&mut merkle_input, header);
    merkle_input.extend_from_slice(&(function_hashes.len() as u64).to_le_bytes());
    for fh in &function_hashes {
        write_str(&mut merkle_input, &fh.name);
        write_str(&mut merkle_input, &fh.ir_blake3);
    }
    (blake3_hex(&merkle_input), function_hashes)
}

// ============================================================================
// Tamper-Evident ProofCertificate (ELF64 .note.clarity.proof & Wasm custom section)
// ============================================================================

const CERT_MAGIC: &[u8; 9] = b"CLRPCERT\x01";

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofCertificate {
    pub format_version: u32,
    pub clarity_version: String,
    pub project_name: String,
    pub source_blake3: String,
    pub ir_blake3: String,
    pub target: String,
    pub contracts_proved: usize,
    pub models_proved: usize,
    pub budgets_proved: usize,
    pub termination_proved: usize,
    pub checks_eliminated: usize,
    pub branches_pruned: usize,
    pub translation_validated: usize,
    pub function_hashes: Vec<FunctionContentHash>,
    pub merkle_root: String,
}

/// What the verifier and the optimizer established about one program.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ProofCounts {
    pub contracts_proved: usize,
    pub models_proved: usize,
    pub budgets_proved: usize,
    pub termination_proved: usize,
    pub checks_eliminated: usize,
    pub branches_pruned: usize,
    pub translation_validated: usize,
}

impl ProofCertificate {
    /// Builds a certificate and computes its Merkle root once, over the final counts.
    pub fn seal(
        project_name: String,
        source_blake3: String,
        ir_blake3: String,
        target: String,
        counts: ProofCounts,
        function_hashes: Vec<FunctionContentHash>,
    ) -> Self {
        let mut cert = Self {
            format_version: 1,
            clarity_version: env!("CARGO_PKG_VERSION").to_string(),
            project_name,
            source_blake3,
            ir_blake3,
            target,
            contracts_proved: counts.contracts_proved,
            models_proved: counts.models_proved,
            budgets_proved: counts.budgets_proved,
            termination_proved: counts.termination_proved,
            checks_eliminated: counts.checks_eliminated,
            branches_pruned: counts.branches_pruned,
            translation_validated: counts.translation_validated,
            function_hashes,
            merkle_root: String::new(),
        };
        cert.merkle_root = cert.compute_merkle_root();
        cert
    }

    /// `seal` without budgets or termination proofs.
    #[allow(clippy::too_many_arguments)]
    pub fn build(
        project_name: String,
        source_blake3: String,
        ir_blake3: String,
        target: String,
        contracts_proved: usize,
        models_proved: usize,
        checks_eliminated: usize,
        branches_pruned: usize,
        translation_validated: usize,
        function_hashes: Vec<FunctionContentHash>,
    ) -> Self {
        let counts = ProofCounts {
            contracts_proved,
            models_proved,
            checks_eliminated,
            branches_pruned,
            translation_validated,
            ..ProofCounts::default()
        };
        Self::seal(
            project_name,
            source_blake3,
            ir_blake3,
            target,
            counts,
            function_hashes,
        )
    }

    pub fn with_budgets_and_termination(
        mut self,
        budgets_proved: usize,
        termination_proved: usize,
    ) -> Self {
        self.budgets_proved = budgets_proved;
        self.termination_proved = termination_proved;
        self.merkle_root = self.compute_merkle_root();
        self
    }

    pub fn compute_merkle_root(&self) -> String {
        let mut buf = Vec::with_capacity(512);
        buf.extend_from_slice(b"CLARITY-PROOF-CERT-V1\0");
        buf.extend_from_slice(&self.format_version.to_le_bytes());
        write_str(&mut buf, &self.clarity_version);
        write_str(&mut buf, &self.project_name);
        write_str(&mut buf, &self.source_blake3);
        write_str(&mut buf, &self.ir_blake3);
        write_str(&mut buf, &self.target);
        buf.extend_from_slice(&(self.contracts_proved as u64).to_le_bytes());
        buf.extend_from_slice(&(self.models_proved as u64).to_le_bytes());
        buf.extend_from_slice(&(self.budgets_proved as u64).to_le_bytes());
        buf.extend_from_slice(&(self.termination_proved as u64).to_le_bytes());
        buf.extend_from_slice(&(self.checks_eliminated as u64).to_le_bytes());
        buf.extend_from_slice(&(self.branches_pruned as u64).to_le_bytes());
        buf.extend_from_slice(&(self.translation_validated as u64).to_le_bytes());
        buf.extend_from_slice(&(self.function_hashes.len() as u64).to_le_bytes());
        for fh in &self.function_hashes {
            write_str(&mut buf, &fh.name);
            write_str(&mut buf, &fh.ir_blake3);
        }
        blake3_hex(&buf)
    }

    pub fn verify_integrity(&self) -> bool {
        self.format_version == 1
            && self.merkle_root.len() == 64
            && self.merkle_root == self.compute_merkle_root()
    }

    pub fn encode_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(512);
        out.extend_from_slice(CERT_MAGIC);
        out.extend_from_slice(&self.format_version.to_le_bytes());
        write_str(&mut out, &self.clarity_version);
        write_str(&mut out, &self.project_name);
        write_str(&mut out, &self.source_blake3);
        write_str(&mut out, &self.ir_blake3);
        write_str(&mut out, &self.target);
        out.extend_from_slice(&(self.contracts_proved as u64).to_le_bytes());
        out.extend_from_slice(&(self.models_proved as u64).to_le_bytes());
        out.extend_from_slice(&(self.budgets_proved as u64).to_le_bytes());
        out.extend_from_slice(&(self.termination_proved as u64).to_le_bytes());
        out.extend_from_slice(&(self.checks_eliminated as u64).to_le_bytes());
        out.extend_from_slice(&(self.branches_pruned as u64).to_le_bytes());
        out.extend_from_slice(&(self.translation_validated as u64).to_le_bytes());
        out.extend_from_slice(&(self.function_hashes.len() as u64).to_le_bytes());
        for fh in &self.function_hashes {
            write_str(&mut out, &fh.name);
            write_str(&mut out, &fh.ir_blake3);
        }
        write_str(&mut out, &self.merkle_root);
        out
    }

    pub fn decode_bytes(bytes: &[u8]) -> Result<Self, String> {
        if bytes.len() < CERT_MAGIC.len() || &bytes[..CERT_MAGIC.len()] != CERT_MAGIC {
            return Err("Invalid Clarity proof certificate header".to_string());
        }
        let mut cursor = CERT_MAGIC.len();

        let read_u32 = |c: &mut usize| -> Result<u32, String> {
            if *c + 4 > bytes.len() {
                return Err("Truncated proof certificate (u32)".to_string());
            }
            let val = u32::from_le_bytes([bytes[*c], bytes[*c + 1], bytes[*c + 2], bytes[*c + 3]]);
            *c += 4;
            Ok(val)
        };
        let read_u64 = |c: &mut usize| -> Result<u64, String> {
            if *c + 8 > bytes.len() {
                return Err("Truncated proof certificate (u64)".to_string());
            }
            let val = u64::from_le_bytes([
                bytes[*c],
                bytes[*c + 1],
                bytes[*c + 2],
                bytes[*c + 3],
                bytes[*c + 4],
                bytes[*c + 5],
                bytes[*c + 6],
                bytes[*c + 7],
            ]);
            *c += 8;
            Ok(val)
        };
        let read_string = |c: &mut usize| -> Result<String, String> {
            let len = read_u64(c)? as usize;
            if *c + len > bytes.len() {
                return Err("Truncated proof certificate (string)".to_string());
            }
            let s = std::str::from_utf8(&bytes[*c..*c + len])
                .map_err(|_| "Invalid UTF-8 in proof certificate".to_string())?
                .to_string();
            *c += len;
            Ok(s)
        };

        let format_version = read_u32(&mut cursor)?;
        let clarity_version = read_string(&mut cursor)?;
        let project_name = read_string(&mut cursor)?;
        let source_blake3 = read_string(&mut cursor)?;
        let ir_blake3 = read_string(&mut cursor)?;
        let target = read_string(&mut cursor)?;
        let contracts_proved = read_u64(&mut cursor)? as usize;
        let models_proved = read_u64(&mut cursor)? as usize;
        let budgets_proved = read_u64(&mut cursor)? as usize;
        let termination_proved = read_u64(&mut cursor)? as usize;
        let checks_eliminated = read_u64(&mut cursor)? as usize;
        let branches_pruned = read_u64(&mut cursor)? as usize;
        let translation_validated = read_u64(&mut cursor)? as usize;
        let fn_count = read_u64(&mut cursor)? as usize;
        if fn_count > 100_000 {
            return Err("Unreasonable function count in proof certificate".to_string());
        }
        let mut function_hashes = Vec::with_capacity(fn_count);
        for _ in 0..fn_count {
            let name = read_string(&mut cursor)?;
            let ir_blake3 = read_string(&mut cursor)?;
            function_hashes.push(FunctionContentHash { name, ir_blake3 });
        }
        let merkle_root = read_string(&mut cursor)?;

        Ok(Self {
            format_version,
            clarity_version,
            project_name,
            source_blake3,
            ir_blake3,
            target,
            contracts_proved,
            models_proved,
            budgets_proved,
            termination_proved,
            checks_eliminated,
            branches_pruned,
            translation_validated,
            function_hashes,
            merkle_root,
        })
    }

    /// Renders the certificate and its integrity status as one JSON object.
    pub fn format_json(&self) -> String {
        let functions: Vec<String> = self
            .function_hashes
            .iter()
            .map(|function| {
                format!(
                    "{{\"name\":{},\"ir_blake3\":{}}}",
                    json_string(&function.name),
                    json_string(&function.ir_blake3)
                )
            })
            .collect();
        format!(
            concat!(
                "{{\"format_version\":{},\"clarity_version\":{},\"project_name\":{},",
                "\"target\":{},\"integrity_ok\":{},\"source_blake3\":{},\"ir_blake3\":{},",
                "\"merkle_root\":{},\"contracts_proved\":{},\"models_proved\":{},",
                "\"budgets_proved\":{},\"termination_proved\":{},\"checks_eliminated\":{},",
                "\"branches_pruned\":{},\"translation_validated\":{},\"functions\":[{}]}}"
            ),
            self.format_version,
            json_string(&self.clarity_version),
            json_string(&self.project_name),
            json_string(&self.target),
            self.verify_integrity(),
            json_string(&self.source_blake3),
            json_string(&self.ir_blake3),
            json_string(&self.merkle_root),
            self.contracts_proved,
            self.models_proved,
            self.budgets_proved,
            self.termination_proved,
            self.checks_eliminated,
            self.branches_pruned,
            self.translation_validated,
            functions.join(",")
        )
    }

    pub fn format_summary(&self) -> String {
        let mut out = String::new();
        let status = if self.verify_integrity() {
            "AUTHENTIC (BLAKE3 Merkle root verified)"
        } else {
            "TAMPERED (BLAKE3 Merkle root mismatch)"
        };
        let _ = writeln!(out, "Clarity Proof-Carrying Binary Certificate");
        let _ = writeln!(out, "  Status:                 {}", status);
        let _ = writeln!(out, "  Project:                {}", self.project_name);
        let _ = writeln!(out, "  Clarity version:        {}", self.clarity_version);
        let _ = writeln!(out, "  Target:                 {}", self.target);
        let _ = writeln!(out, "  Source BLAKE3:          {}", self.source_blake3);
        let _ = writeln!(out, "  IR BLAKE3:              {}", self.ir_blake3);
        let _ = writeln!(out, "  Certificate Merkle:     {}", self.merkle_root);
        let _ = writeln!(out, "  Contracts proved:       {}", self.contracts_proved);
        let _ = writeln!(out, "  Models proved:          {}", self.models_proved);
        let _ = writeln!(out, "  Static budgets proved:  {}", self.budgets_proved);
        let _ = writeln!(out, "  Termination proved:     {}", self.termination_proved);
        let _ = writeln!(out, "  Checks eliminated:      {}", self.checks_eliminated);
        let _ = writeln!(out, "  Branches pruned:        {}", self.branches_pruned);
        let _ = writeln!(
            out,
            "  Translation validated:  {}",
            self.translation_validated
        );
        let _ = writeln!(out, "  Functions hashed:       {}", self.function_hashes.len());
        out
    }
}

fn json_string(text: &str) -> String {
    JsonValue::str(text).to_json_string()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::Target;

    fn seq_bytes(n: usize) -> Vec<u8> {
        (0..n).map(|i| (i % 251) as u8).collect()
    }

    #[test]
    fn blake3_matches_official_test_vectors() {
        // Official BLAKE3 test vectors from BLAKE3-team/BLAKE3 test_vectors.json
        assert_eq!(
            blake3_hex(b""),
            "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
        );
        assert_eq!(
            blake3_hex(b"abc"),
            "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"
        );
        assert_eq!(
            blake3_hex(&seq_bytes(1)),
            "2d3adedff11b61f14c886e35afa036736dcd87a74d27b5c1510225d0f592e213"
        );
        assert_eq!(
            blake3_hex(&seq_bytes(64)),
            "4eed7141ea4a5cd4b788606bd23f46e212af9cacebacdc7d1f4c6dc7f2511b98"
        );
        assert_eq!(
            blake3_hex(&seq_bytes(1024)),
            "42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7"
        );
        assert_eq!(
            blake3_hex(&seq_bytes(1025)),
            "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444"
        );
        assert_eq!(
            blake3_hex(&seq_bytes(2048)),
            "e776b6028c7cd22a4d0ba182a8bf62205d2ef576467e838ed6f2529b85fba24a"
        );
        assert_eq!(
            blake3_hex(&seq_bytes(2049)),
            "5f4d72f40d7a5f82b15ca2b2e44b1de3c2ef86c426c95c1af0b6879522563030"
        );
    }

    #[test]
    fn canonical_hashing_is_whitespace_and_comment_invariant() {
        let src_a = r#"
pure function safeAdd(a: Integer, b: Integer) returns Integer {
    return a + b
}
function main() {
    print("{safeAdd(2, 3)}")
}
"#;
        let src_b = r#"
// Leading documentation comment
pure function safeAdd(a: Integer, b: Integer) returns Integer {
    // Inline comment with extra spacing
    return   a   +   b
}

// Another comment
function main() {
    print("{safeAdd(2, 3)}")
}
"#;
        let (_, prog_a) = crate::compile_source("cas_a.clarity", src_a, &[Target::Rust]).unwrap();
        let (_, prog_b) = crate::compile_source("cas_a.clarity", src_b, &[Target::Rust]).unwrap();

        assert_eq!(hash_checked_program(&prog_a), hash_checked_program(&prog_b));

        let ir_a = crate::ir::lower_program(&prog_a).unwrap();
        let ir_b = crate::ir::lower_program(&prog_b).unwrap();
        let (root_a, fns_a) = hash_ir_program(&ir_a);
        let (root_b, fns_b) = hash_ir_program(&ir_b);
        assert_eq!(root_a, root_b);
        assert_eq!(fns_a, fns_b);
    }

    fn ir_hashes(source: &str) -> (String, BTreeMap<String, String>) {
        let (_, program) = crate::compile_source("cas_ir", source, &[Target::Rust]).unwrap();
        let ir = crate::ir::lower_program(&program).unwrap();
        let (root, functions) = hash_ir_program(&ir);
        assert_eq!(functions.len(), ir.functions.len());
        let by_name = functions.into_iter().map(|f| (f.name, f.ir_blake3)).collect();
        (root, by_name)
    }

    #[test]
    fn ir_hashes_change_only_for_the_functions_that_changed() {
        let source = r#"
function first() returns Text { return "one\nfn @fake(" }
function second(n: Integer) returns Integer { return n + 1 }
function main() {
    print(first())
    print("{second(2)}")
}
"#;
        let (root, functions) = ir_hashes(source);
        assert_eq!((root.clone(), functions.clone()), ir_hashes(source));
        // Same instructions, other text: only the string content tells the two apart.
        for (from, to, changed) in [("one", "two", "first"), ("n + 1", "n + 2", "second")] {
            let (new_root, new_functions) = ir_hashes(&source.replace(from, to));
            assert_ne!(root, new_root);
            for (name, hash) in &functions {
                assert_eq!(hash != &new_functions[name], name == changed, "{name}");
            }
        }
    }

    #[test]
    fn sealing_once_matches_building_and_adding_counts() {
        let counts = ProofCounts {
            contracts_proved: 1,
            models_proved: 2,
            budgets_proved: 6,
            termination_proved: 7,
            checks_eliminated: 3,
            branches_pruned: 4,
            translation_validated: 5,
        };
        let text = |s: &str| s.to_string();
        let sealed = ProofCertificate::seal(text("p"), text("s"), text("i"), text("t"), counts, vec![]);
        let built = ProofCertificate::build(text("p"), text("s"), text("i"), text("t"), 1, 2, 3, 4, 5, vec![])
            .with_budgets_and_termination(6, 7);
        assert_eq!(sealed, built);
        assert!(sealed.verify_integrity());
    }

    #[test]
    fn proof_certificate_round_trips_and_detects_tampering() {
        let cert = ProofCertificate::build(
            "demo".to_string(),
            blake3_hex(b"source"),
            blake3_hex(b"ir"),
            "x86_64-linux-elf64".to_string(),
            26,
            1,
            4,
            2,
            7,
            vec![FunctionContentHash {
                name: "main".to_string(),
                ir_blake3: blake3_hex(b"main-fn"),
            }],
        );
        assert!(cert.verify_integrity());

        let bytes = cert.encode_bytes();
        let decoded = ProofCertificate::decode_bytes(&bytes).expect("should decode");
        assert_eq!(decoded, cert);
        assert!(decoded.verify_integrity());

        // Tamper with a single proof count: integrity check MUST fail!
        let mut tampered = decoded.clone();
        tampered.contracts_proved += 1;
        assert!(!tampered.verify_integrity());

        // Encode tampered certificate (keeping original merkle_root): decoded still detects tampering!
        let tampered_bytes = tampered.encode_bytes();
        let decoded_tampered = ProofCertificate::decode_bytes(&tampered_bytes).unwrap();
        assert!(!decoded_tampered.verify_integrity());
    }

    fn source_hash(source: &str) -> String {
        let (_, program) = crate::compile_source("cas_a", source, &[Target::Rust])
            .unwrap_or_else(|(_, diags)| panic!("{diags:?}"));
        hash_checked_program(&program)
    }

    #[test]
    fn source_hash_covers_every_proof_obligation() {
        let source = r#"
type Percentage = Integer where value is between 0 and 100
pure function half(n: Percentage) returns Integer
    require n >= 0
    decreases n
    budget { max allocs: 0 }
{
    return n / 2
}
model Light {
    state { on: Boolean = false }
    always "température": on or not on
    fairness strong
    transition flip { set on to not on }
}
property "half shrinks" trials 10 seed 1 for (n: Integer in 0..=9) {
    prove half(n) <= n
}
function main() { print("{half(4)}") }
"#;
        let original = source_hash(source);
        assert_eq!(original, source_hash(source));
        assert_eq!(original, source_hash(&source.replace("return n", "// why\n  return   n")));
        for (from, to) in [
            ("between 0 and 100", "between 0 and 101"),
            ("require n >= 0", "require n >= 1"),
            ("    decreases n\n", ""),
            ("max allocs: 0", "max allocs: 9"),
            ("fairness strong", "fairness weak"),
            ("température", "temperature"),
            ("prove half(n) <= n", "prove half(n) <= 9"),
        ] {
            assert!(source.contains(from), "{from}");
            assert_ne!(original, source_hash(&source.replace(from, to)), "{from}");
        }
    }

    #[test]
    fn certificate_json_is_parseable_and_reports_integrity() {
        let cert = ProofCertificate::build(
            "quote\" slash\\ line\n".to_string(),
            blake3_hex(b"source"),
            blake3_hex(b"ir"),
            "wasm32".to_string(),
            3,
            1,
            4,
            2,
            7,
            vec![FunctionContentHash {
                name: "main".to_string(),
                ir_blake3: blake3_hex(b"main-fn"),
            }],
        )
        .with_budgets_and_termination(5, 6);
        let json = crate::lsp::json::parse_json(&cert.format_json()).expect("valid JSON");
        let text = |key: &str| json.get(key).and_then(JsonValue::as_str);
        assert_eq!(text("project_name"), Some("quote\" slash\\ line\n"));
        assert_eq!(text("source_blake3"), Some(cert.source_blake3.as_str()));
        assert_eq!(text("merkle_root"), Some(cert.merkle_root.as_str()));
        assert_eq!(json.get("integrity_ok"), Some(&JsonValue::Bool(true)));
        assert_eq!(json.get("budgets_proved"), Some(&JsonValue::Int(5)));
        let functions = json.get("functions").and_then(JsonValue::as_array).unwrap();
        assert_eq!(functions[0].get("name"), Some(&JsonValue::str("main")));

        let tampered = ProofCertificate {
            contracts_proved: 99,
            ..cert
        };
        let json = crate::lsp::json::parse_json(&tampered.format_json()).unwrap();
        assert_eq!(json.get("integrity_ok"), Some(&JsonValue::Bool(false)));
    }
}
