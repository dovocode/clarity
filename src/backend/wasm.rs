//! WebAssembly binary encoder. Clarity values are i64, including pointers.
//! Foreign imports use native Wasm scalar types and i32 linear memory addresses.
//! Bulk numeric instructions (list sums and dot products, matrix products, float batches, modular
//! recurrences) use Wasm 2.0 `v128`. Every other program is WebAssembly 1.0.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::ir::{
    BlockId, CAbiType as C, CMemWidth, CoupledModLane, FuncId, HostValKind, IrBinOp, IrBlock,
    IrFunction, IrInst, IrProgram, IrTerminator, IrType, IrUnaryOp, SimdFloatOp, SlotId, VReg,
    c_struct_layout, resolve_c_arg_types, resolve_c_ret_type,
};

pub const WASM_PROOF_SECTION_NAME: &str = "clarity.proof";
const MAGIC: &[u8] = b"\0asm\x01\0\0\0";
const I32: u8 = 0x7f;
const I64: u8 = 0x7e;
const F64: u8 = 0x7c;
const V128: u8 = 0x7b;
const EMPTY: u8 = 0x40;
const END: u8 = 0x0b;
const WRAP: u8 = 0xa7;
const EXTEND: u8 = 0xad;
const EXTEND_SIGNED: u8 = 0xac; // i64.extend_i32_s
const ADD: u8 = 0x7c;
const SUB: u8 = 0x7d;
const MUL: u8 = 0x7e;
const DIV: u8 = 0x7f;
const REM: u8 = 0x81;
const REM_U: u8 = 0x82;
const SELECT: u8 = 0x1b;
const F64_FROM_BITS: u8 = 0xbf; // f64.reinterpret_i64
const F64_TO_BITS: u8 = 0xbd; // i64.reinterpret_f64
const F64_ABS: u8 = 0x99;
const F64_LT: u8 = 0x63;
const F64_GT: u8 = 0x64;
const F64_ADD: u8 = 0xa0;
const F64_MUL: u8 = 0xa2;
const F64_TRUNC_TO_INT: u8 = 0xb0; // i64.trunc_f64_s
const F64_FROM_INT: u8 = 0xb9; // f64.convert_i64_s
const F64_SUB: u8 = 0xa1;
const F64_DIV: u8 = 0xa3;
const F64_NEG: u8 = 0x9a;
const F64_LOAD: u8 = 0x2b;
const I64_LOAD: u8 = 0x29;
const AND: u8 = 0x83;
const XOR: u8 = 0x85;
const SHL: u8 = 0x86;
const SHR_U: u8 = 0x88;
// Opcodes after the 0xfd prefix.
const V128_LOAD: u32 = 0x00;
const V128_LOAD64_SPLAT: u32 = 0x0a;
const V128_CONST: u32 = 0x0c;
const F64X2_SPLAT: u32 = 0x14;
const I64X2_EXTRACT_LANE: u32 = 0x1d;
const F64X2_EXTRACT_LANE: u32 = 0x21;
const F64X2_REPLACE_LANE: u32 = 0x22;
const V128_BITSELECT: u32 = 0x52;
const F64X2_FLOOR: u32 = 0x75;
const I64X2_ADD: u32 = 0xce;
const I64X2_MUL: u32 = 0xd5;
const F64X2_NEG: u32 = 0xed;
const F64X2_ADD: u32 = 0xf0;
const F64X2_SUB: u32 = 0xf1;
const F64X2_MUL: u32 = 0xf2;
const F64X2_DIV: u32 = 0xf3;
/// Scalar and vector comparison for each `SimdFloatOp::SelectCmp` code. Every comparison with NaN is
/// false except `!=`.
const FLOAT_COMPARISONS: [(u8, u32); 6] = [
    (F64_LT, 0x49),
    (0x65, 0x4b),
    (F64_GT, 0x4a),
    (0x66, 0x4c),
    (0x61, 0x47),
    (0x62, 0x48),
];

/// `FloatToStr` prints six decimals below this magnitude and whole numbers above it.
const FLOAT_FRACTION_LIMIT: f64 = 9_000_000_000_000.0;

#[derive(Default)]
struct Bytes(Vec<u8>);

pub(super) fn host_header(module: &str, func: &str, ret: HostValKind, argc: u8) -> Vec<u8> {
    let mut header = Vec::new();
    for name in [module, func] {
        header.extend((name.len() as u32).to_le_bytes());
        header.extend(name.as_bytes());
    }
    header.extend([ret as u8, argc]);
    header
}

// Shared with PE. The IR kind fixes the entire packet shape at compile time.
pub(super) enum WireShape {
    Empty,
    Scalar,
    Text,
    List(HostValKind),
    Tagged(HostValKind, HostValKind),
}

impl From<HostValKind> for WireShape {
    fn from(kind: HostValKind) -> Self {
        use HostValKind::*;
        match kind {
            Void => Self::Empty,
            Int | Float | Bool | Handle => Self::Scalar,
            Str => Self::Text,
            ListStr => Self::List(Str),
            ListInt => Self::List(Int),
            ListHandle => Self::List(Handle),
            ListListStr => Self::List(ListStr),
            OptStr => Self::Tagged(Str, Void),
            OptInt => Self::Tagged(Int, Void),
            ResultInt => Self::Tagged(Int, Str),
            ResultFloat => Self::Tagged(Float, Str),
            ResultBool => Self::Tagged(Bool, Str),
            ResultStr => Self::Tagged(Str, Str),
            ResultListStr => Self::Tagged(ListStr, Str),
            ResultOptStr => Self::Tagged(OptStr, Str),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum WireMode {
    Size,
    Write,
    Read,
}

const GET_CURSOR: [u8; 2] = [0x23, 6];
const SET_CURSOR: [u8; 2] = [0x24, 6];

impl Bytes {
    // Keep temporary buffers and partially decoded trees alive across allocations.
    // Save the GC threshold on the operand stack until the result is rooted.
    fn defer_gc(&mut self) {
        self.bytes(&[0x23, 3]);
        self.int(i64::MAX);
        self.bytes(&[0x24, 3]);
    }

    fn restore_gc(&mut self, scratch: u32) {
        self.set(scratch);
        self.bytes(&[0x24, 3]);
        self.get(scratch);
    }

    fn c_string(&mut self, hb: &HelperTable, to_c: bool) {
        self.locals(2, false);
        if to_c {
            self.field(0, 0);
            self.set(1);
            self.increment(0, 8);
        } else {
            self.bytes(&[0x02, EMPTY, 0x03, EMPTY]);
            self.get(0);
            self.get(1);
            self.bytes(&[ADD, WRAP, 0x2d, 0, 0, 0x45, 0x0d, 1]);
            self.increment(1, 1);
            self.bytes(&[0x0c, 0, END, END]);
        }
        self.get(1);
        self.int(if to_c { 1 } else { 8 });
        self.byte(ADD);
        self.call_helper(hb, Helper::Alloc);
        self.set(2);
        if to_c {
            self.get(2);
            self.get(1);
            self.bytes(&[ADD, WRAP, 0x41, 0, 0x3a, 0, 0]);
        } else {
            self.addr(2);
            self.get(1);
            self.store(0);
        }
        self.get(2);
        if !to_c {
            self.int(8);
            self.byte(ADD);
        }
        self.get(0);
        self.get(1);
        self.call_helper(hb, Helper::Copy);
        self.get(2);
    }

    fn advance_cursor(&mut self, n: i64) {
        self.bytes(&GET_CURSOR);
        self.int(n);
        self.byte(ADD);
        self.bytes(&SET_CURSOR);
    }

    fn wire_byte(&mut self, value: u8) {
        self.bytes(&GET_CURSOR);
        self.byte(WRAP);
        self.int(value as i64);
        self.bytes(&[0x3c, 0, 0]);
        self.advance_cursor(1);
    }

    // Local 0 holds the Clarity value, local 1 the length or tag, local 2 the index.
    fn wire_scalar(&mut self, mode: WireMode, width: i64, local: u32) {
        if mode != WireMode::Size {
            self.bytes(&GET_CURSOR);
            self.byte(WRAP);
            if mode == WireMode::Read {
                self.bytes(&[
                    match width {
                        1 => 0x31,
                        4 => 0x35,
                        _ => 0x29,
                    },
                    0,
                    0,
                ]);
                self.set(local);
            } else {
                self.get(local);
                self.bytes(&[
                    match width {
                        1 => 0x3c,
                        4 => 0x3e,
                        _ => 0x37,
                    },
                    0,
                    0,
                ]);
            }
        }
        self.advance_cursor(width);
    }

    fn wire(&mut self, hb: &HelperTable, mode: WireMode, kind: HostValKind) {
        use WireShape::*;
        let read = mode == WireMode::Read;
        self.locals(if read { 3 } else { 2 }, false);
        let shape = WireShape::from(kind);
        if matches!(shape, Text | List(_) | Tagged(..)) {
            if !read {
                self.field(0, 0);
                self.set(1);
            }
            self.wire_scalar(mode, if matches!(shape, Tagged(..)) { 1 } else { 4 }, 1);
        }
        match shape {
            Empty => {}
            Scalar => self.wire_scalar(mode, 8, 0),
            Text => {
                if read {
                    self.get(1);
                    self.int(8);
                    self.byte(ADD);
                    self.call_helper(hb, Helper::Alloc);
                    self.set(0);
                    self.addr(0);
                    self.get(1);
                    self.store(0);
                }
                if mode != WireMode::Size {
                    if !read {
                        self.bytes(&GET_CURSOR);
                    }
                    self.get(0);
                    self.int(8);
                    self.byte(ADD);
                    if read {
                        self.bytes(&GET_CURSOR);
                    }
                    self.get(1);
                    self.call_helper(hb, Helper::Copy);
                }
                self.bytes(&GET_CURSOR);
                self.get(1);
                self.byte(ADD);
                self.bytes(&SET_CURSOR);
            }
            List(inner) => {
                if read {
                    self.get(1);
                    self.call_helper(hb, Helper::ListNew);
                    self.set(0);
                }
                self.bytes(&[0x02, EMPTY, 0x03, EMPTY]);
                self.get(2);
                self.get(1);
                self.bytes(&[0x51, 0x0d, 1]);
                self.list_address(2);
                if !read {
                    self.load(0);
                }
                self.call_helper(hb, Helper::Wire(mode, inner));
                if read {
                    self.store(0);
                }
                self.increment(2, 1);
                self.bytes(&[0x0c, 0, END, END]);
            }
            Tagged(ok, err) => {
                if read {
                    self.int(16);
                    self.call_helper(hb, Helper::Alloc);
                    self.set(0);
                    self.addr(0);
                    self.get(1);
                    self.store(0);
                }
                self.get(1);
                self.bytes(&[0x50, 0x04, EMPTY]);
                for (i, inner) in [ok, err].into_iter().enumerate() {
                    if read {
                        self.addr(0);
                    } else if inner == HostValKind::Void {
                        self.int(0);
                    } else {
                        self.field(0, 8);
                    }
                    self.call_helper(hb, Helper::Wire(mode, inner));
                    if read {
                        self.store(8);
                    }
                    if i == 0 {
                        self.byte(0x05);
                    }
                }
                self.byte(END);
            }
        }
        if read {
            self.get(0);
        }
    }
}

impl Bytes {
    fn byte(&mut self, b: u8) {
        self.0.push(b);
    }
    fn bytes(&mut self, bytes: &[u8]) {
        self.0.extend(bytes);
    }
    fn uint(&mut self, mut n: u32) {
        while n >= 128 {
            self.byte(n as u8 | 0x80);
            n >>= 7;
        }
        self.byte(n as u8);
    }

    fn signed(&mut self, mut n: i64) {
        loop {
            let b = n as u8 & 0x7f;
            n >>= 7;
            if (n == 0 && b & 64 == 0) || (n == -1 && b & 64 != 0) {
                self.byte(b);
                return;
            }
            self.byte(b | 0x80);
        }
    }

    fn vector(&mut self, bytes: &[u8]) {
        self.uint(bytes.len() as u32);
        self.bytes(bytes);
    }

    fn section(&mut self, id: u8, body: Bytes) {
        self.byte(id);
        self.vector(&body.0);
    }

    /// Writes a section that holds `count` entries. An empty section only costs bytes.
    fn counted_section(&mut self, id: u8, count: usize, entries: Bytes) {
        if count > 0 {
            let mut body = Bytes::default();
            body.uint(count as u32);
            body.bytes(&entries.0);
            self.section(id, body);
        }
    }

    fn indexed(&mut self, op: u8, index: u32) {
        self.byte(op);
        self.uint(index);
    }
    fn get(&mut self, i: u32) {
        self.indexed(0x20, i);
    }
    fn set(&mut self, i: u32) {
        self.indexed(0x21, i);
    }
    fn tee(&mut self, i: u32) {
        self.indexed(0x22, i);
    }
    fn i32(&mut self, n: u32) {
        self.byte(0x41);
        self.signed(n as i32 as i64);
    }
    fn int(&mut self, n: i64) {
        self.byte(0x42);
        self.signed(n);
    }
    fn float(&mut self, value: f64) {
        self.byte(0x44); // f64.const
        self.bytes(&value.to_le_bytes());
    }
    fn simd(&mut self, op: u32) {
        self.indexed(0xfd, op);
    }
    fn simd_lane(&mut self, op: u32, lane: u8) {
        self.simd(op);
        self.byte(lane);
    }
    /// Pushes a vector that holds `value` in both `f64` lanes.
    fn float_pair(&mut self, value: f64) {
        self.simd(V128_CONST);
        self.bytes(&value.to_le_bytes());
        self.bytes(&value.to_le_bytes());
    }
    fn load_vector(&mut self, offset: u32) {
        self.simd(V128_LOAD);
        self.byte(3); // elements are 8-byte aligned
        self.uint(offset);
    }
    fn get_float(&mut self, local: u32) {
        self.get(local);
        self.byte(F64_FROM_BITS);
    }
    fn addr(&mut self, local: u32) {
        self.get(local);
        self.byte(WRAP);
    }
    fn load(&mut self, offset: u32) {
        self.bytes(&[0x29, 3]);
        self.uint(offset);
    }
    fn store(&mut self, offset: u32) {
        self.bytes(&[0x37, 3]);
        self.uint(offset);
    }
    fn field(&mut self, base: u32, offset: u32) {
        self.addr(base);
        self.load(offset);
    }
    fn call_helper(&mut self, helpers: &HelperTable, helper: Helper) {
        self.indexed(0x10, helpers.index_of(helper));
    }
    fn trap_if(&mut self) {
        self.bytes(&[0x04, EMPTY, 0x00, END]);
    }
    fn increment(&mut self, local: u32, delta: i64) {
        self.get(local);
        self.int(delta);
        self.byte(ADD);
        self.set(local);
    }

    fn typed_locals(&mut self, groups: &[(u32, u8)]) {
        self.uint(groups.len() as u32);
        for &(count, ty) in groups {
            self.uint(count);
            self.byte(ty);
        }
    }

    fn locals(&mut self, count: u32, dispatch: bool) {
        self.uint(1 + u32::from(dispatch));
        self.uint(count);
        self.byte(I64);
        if dispatch {
            self.bytes(&[1, I32]);
        }
    }
}

fn read_uint(bytes: &mut &[u8]) -> Option<usize> {
    let mut n = 0u32;
    for shift in (0..=28).step_by(7) {
        let (&b, rest) = bytes.split_first()?;
        *bytes = rest;
        if shift == 28 && b > 15 {
            return None;
        }
        n |= u32::from(b & 127) << shift;
        if b < 128 {
            return Some(n as usize);
        }
    }
    None
}

fn read_vec<'a>(bytes: &mut &'a [u8]) -> Option<&'a [u8]> {
    let len = read_uint(bytes)?;
    let (value, rest) = bytes.split_at_checked(len)?;
    *bytes = rest;
    Some(value)
}

pub fn read_wasm_proof_certificate(wasm_bytes: &[u8]) -> Option<Vec<u8>> {
    let mut bytes = wasm_bytes.strip_prefix(MAGIC)?;
    while let Some((&kind, rest)) = bytes.split_first() {
        bytes = rest;
        let mut section = read_vec(&mut bytes)?;
        if kind == 0 && read_vec(&mut section)? == WASM_PROOF_SECTION_NAME.as_bytes() {
            return Some(section.to_vec());
        }
    }
    None
}

/// Largest modulus whose reduction is exact in `f64`.
const FLOAT_MODULUS_LIMIT: i64 = 1 << 25;
/// Steps that one call of `ModLinearChunk` runs. V8 replaces baseline code only between calls, so a
/// long sum has to return to its caller. The limit also keeps the `f64` sums exact (at most 2^40).
const MOD_LINEAR_CHUNK_STEPS: i64 = 8 * 4096;

/// The step `s -> (s * mul + add) % modulus` with `mul` and `add` in `0..modulus`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Recurrence {
    mul: i64,
    add: i64,
    modulus: i64,
}

impl Recurrence {
    /// The single step that equals `count` steps. Products fit because `modulus` is at most
    /// `i32::MAX`.
    fn repeated(self, count: i64) -> Self {
        let Self { mul, add, modulus } = self;
        let identity = Self {
            mul: 1,
            add: 0,
            modulus,
        };
        (0..count).fold(identity, |f, _| Self {
            mul: f.mul * mul % modulus,
            add: (f.add * mul + add) % modulus,
            modulus,
        })
    }
}

/// Returns an inverse for which `floor(t * inverse)` is exactly `t / modulus`, for every `modulus`
/// up to `FLOAT_MODULUS_LIMIT` and every `t` below `2 * modulus * modulus`.
///
/// The inverse is above `1 / modulus` by a relative error of at most 3 * 2^-53. It is not below,
/// so a multiple `k * modulus` never rounds under `k`. The quotient stays under `2 * modulus`, so the
/// error adds at most `6 * modulus * 2^-53`, which is at most 3/4 of the gap `1 / modulus` that the
/// largest remainder leaves under `k + 1`. The rest of the gap is 2^-27 or more, and `f64` values
/// there are at most 2^-27 apart, so the product never rounds up to `k + 1`.
fn upper_inverse(modulus: i64) -> f64 {
    (1.0 / modulus as f64).next_up()
}

/// Element type of a bulk list reduction.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Number {
    Int,
    Float,
}

impl Number {
    fn load(self) -> u8 {
        match self {
            Self::Int => I64_LOAD,
            Self::Float => F64_LOAD,
        }
    }
    fn add(self) -> (u8, u32) {
        match self {
            Self::Int => (ADD, I64X2_ADD),
            Self::Float => (F64_ADD, F64X2_ADD),
        }
    }
    fn mul(self) -> (u8, u32) {
        match self {
            Self::Int => (MUL, I64X2_MUL),
            Self::Float => (F64_MUL, F64X2_MUL),
        }
    }
    fn extract_lane(self) -> u32 {
        match self {
            Self::Int => I64X2_EXTRACT_LANE,
            Self::Float => F64X2_EXTRACT_LANE,
        }
    }
}

/// Register that `op` writes, and the registers it reads.
fn float_op_registers(op: &SimdFloatOp) -> (u8, Vec<u8>) {
    use SimdFloatOp::*;
    match *op {
        Const { dst, .. } => (dst, vec![]),
        Copy { dst, src } | Neg { dst, src } => (dst, vec![src]),
        Add { dst, lhs, rhs }
        | Sub { dst, lhs, rhs }
        | Mul { dst, lhs, rhs }
        | Div { dst, lhs, rhs } => (dst, vec![lhs, rhs]),
        SelectCmp {
            dst,
            lhs,
            rhs,
            then_v,
            else_v,
            ..
        } => (dst, vec![lhs, rhs, then_v, else_v]),
    }
}

/// The program of one `SimdFloatBatch`. Registers that hold the same value in every lane and step
/// are set once and shared, so more lanes fit in the machine registers.
#[derive(Clone, PartialEq, Eq, Debug)]
struct FloatKernel {
    inputs: u32,
    init_ops: Vec<SimdFloatOp>,
    body_ops: Vec<SimdFloatOp>,
    result_reg: u8,
    /// Registers that only ever hold one constant.
    constants: Vec<(u8, u64)>,
    /// Inputs that no operation overwrites.
    uniform_inputs: Vec<u8>,
    /// Every other register. Each group of lanes has its own copy.
    varying: Vec<u8>,
}

impl FloatKernel {
    /// Vector registers that a loop body may fill. V8 allocates 15 on x86-64, one is for scratch.
    const VECTOR_BUDGET: usize = 14;

    fn new(
        inputs: usize,
        num_regs: u8,
        init_ops: &[SimdFloatOp],
        body_ops: &[SimdFloatOp],
        result_reg: u8,
    ) -> Result<Self, String> {
        let trace = || init_ops.iter().chain(body_ops);
        let valid = trace().all(|op| {
            let (dst, reads) = float_op_registers(op);
            let known = !matches!(op, SimdFloatOp::SelectCmp { cmp, .. }
                if usize::from(*cmp) >= FLOAT_COMPARISONS.len());
            known && reads.iter().chain([&dst]).all(|&r| r < num_regs)
        });
        if !valid || result_reg >= num_regs || inputs >= usize::from(num_regs) {
            return Err("Wasm: SimdFloatBatch uses an unknown register or comparison".into());
        }
        let mut constants = Vec::new();
        let mut uniform_inputs = Vec::new();
        let mut varying = Vec::new();
        for r in 0..num_regs {
            let mut writes = trace()
                .filter(|op| float_op_registers(op).0 == r)
                .peekable();
            let first_use = trace().find(|op| {
                let (dst, reads) = float_op_registers(op);
                dst == r || reads.contains(&r)
            });
            // The result is also read when the body never runs, so it must not hold body constants.
            match first_use {
                Some(&SimdFloatOp::Const { bits, .. })
                    if r != result_reg
                        && writes.all(|op| *op == SimdFloatOp::Const { dst: r, bits }) =>
                {
                    constants.push((r, bits));
                }
                _ if (1..=inputs).contains(&usize::from(r))
                    && trace().all(|op| float_op_registers(op).0 != r) =>
                {
                    uniform_inputs.push(r);
                }
                _ => varying.push(r),
            }
        }
        let without_constants = |ops: &[SimdFloatOp]| {
            ops.iter()
                .filter(|op| {
                    constants
                        .iter()
                        .all(|&(r, _)| r != float_op_registers(op).0)
                })
                .cloned()
                .collect()
        };
        Ok(Self {
            inputs: inputs as u32,
            init_ops: without_constants(init_ops),
            body_ops: without_constants(body_ops),
            result_reg,
            constants,
            uniform_inputs,
            varying,
        })
    }

    /// Lanes that one helper call runs, widest first.
    fn widths(&self) -> Vec<u32> {
        let shared = self.constants.len() + self.uniform_inputs.len();
        let vectors = Self::VECTOR_BUDGET.saturating_sub(shared) / self.varying.len().max(1);
        let widest = 2 * vectors.clamp(1, 4) as u32;
        if widest > 2 {
            vec![widest, 2, 1]
        } else {
            vec![2, 1]
        }
    }
}

/// `state -> (rows * (state, 1)) % modulus`: one row for each variable, the constant last.
#[derive(Clone, PartialEq, Eq, Debug)]
struct AffineMap {
    modulus: i64,
    rows: Vec<Vec<i64>>,
}

impl AffineMap {
    /// The map that applies `self` first and `next` second.
    fn then(&self, next: &Self) -> Self {
        let size = self.rows.len();
        let modulus = i128::from(self.modulus);
        let cell = |row: &[i64], column: usize| {
            let constant = if column == size {
                i128::from(row[size])
            } else {
                0
            };
            let products = self.rows.iter().zip(row);
            let sum = products
                .map(|(r, &c)| i128::from(r[column]) * i128::from(c))
                .sum::<i128>();
            ((sum + constant) % modulus) as i64
        };
        let rows = next
            .rows
            .iter()
            .map(|row| (0..=size).map(|c| cell(row, c)).collect())
            .collect();
        Self {
            modulus: self.modulus,
            rows,
        }
    }

    fn repeated(&self, mut count: i64) -> Self {
        let size = self.rows.len();
        let identity = (0..size)
            .map(|i| (0..=size).map(|j| i64::from(i == j)).collect())
            .collect();
        let mut result = Self {
            modulus: self.modulus,
            rows: identity,
        };
        let mut square = self.clone();
        while count > 0 {
            if count & 1 == 1 {
                result = result.then(&square);
            }
            square = square.then(&square);
            count >>= 1;
        }
        result
    }
}

/// `CoupledModLane` without its initial value, so equal recurrences share their helpers.
#[derive(Clone, PartialEq, Eq, Debug)]
struct CoupledVariable {
    mul: i64,
    add: i64,
    other: Option<(u8, i64, bool)>,
    weight: i64,
}

#[derive(Clone, PartialEq, Eq, Debug)]
struct CoupledKernel {
    modulus: i64,
    variables: Vec<CoupledVariable>,
}

/// Steps of `CoupledModSum` that one helper call runs, largest first. The reasons for the largest
/// are those of `MOD_LINEAR_CHUNK_STEPS`: each `f64` sum stays under 2^42. Fewer steps than the
/// smallest run one by one.
const COUPLED_CHUNKS: [i64; 2] = [8 * 4096, 256];

impl CoupledKernel {
    fn new(modulus: i64, lanes: &[CoupledModLane]) -> Result<Self, String> {
        let valid = lanes.iter().enumerate().all(|(i, lane)| match lane.other {
            Some((other, _, is_new)) => usize::from(other) < if is_new { i } else { lanes.len() },
            None => true,
        });
        if !valid || lanes.is_empty() {
            return Err("Wasm: CoupledModSum refers to an unknown lane".into());
        }
        let variables = lanes
            .iter()
            .map(|lane| CoupledVariable {
                mul: lane.mul,
                add: lane.add,
                other: lane.other,
                weight: lane.acc_weight,
            })
            .collect();
        Ok(Self { modulus, variables })
    }

    /// One step as a map of the old state, when no step from a state in `0..modulus` overflows `i64`
    /// or has a negative term. Otherwise only the wrapping scalar loop is exact.
    fn transition(&self) -> Option<AffineMap> {
        let modulus = self.modulus;
        if !(2..=i64::from(i32::MAX)).contains(&modulus) {
            return None;
        }
        let size = self.variables.len();
        let mut rows: Vec<Vec<i64>> = Vec::new();
        for (i, v) in self.variables.iter().enumerate() {
            let (other, coeff, is_new) = v.other.unwrap_or((i as u8, 0, false));
            let factors = i128::from(v.mul) + i128::from(coeff);
            let largest = i128::from(modulus - 1) * factors + i128::from(v.add);
            if v.mul < 0 || coeff < 0 || v.add < 0 || largest > i128::from(i64::MAX) {
                return None;
            }
            let mut row = vec![0; size + 1];
            row[i] = v.mul % modulus;
            row[size] = v.add % modulus;
            let coeff = coeff % modulus;
            if is_new {
                for (cell, &term) in row.iter_mut().zip(&rows[usize::from(other)]) {
                    *cell = (*cell + coeff * term % modulus) % modulus;
                }
            } else {
                let cell = &mut row[usize::from(other)];
                *cell = (*cell + coeff) % modulus;
            }
            rows.push(row);
        }
        Some(AffineMap { modulus, rows })
    }

    fn uses_vectors(&self) -> bool {
        self.modulus <= FLOAT_MODULUS_LIMIT
    }

    /// Whether a later variable still reads the value that variable `i` had before this step.
    fn keeps_old_value(&self, i: usize) -> bool {
        self.variables[i + 1..]
            .iter()
            .any(|v| matches!(v.other, Some((other, _, false)) if usize::from(other) == i))
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
enum Helper {
    ToCstr,
    FromCstr,
    Wire(WireMode, HostValKind),
    Alloc,
    Copy,
    IntToStr,
    PrintInt,
    Concat,
    StrEq,
    StrContains,
    Percent,
    ListNew,
    ListAppend,
    ListGet,
    ListTake,
    FreePop,
    GcMarkGray,
    GcCollect,
    WriteFloat,
    FloatToStr,
    PrintFloat,
    ListSumInt,
    ListSumFloat,
    /// Sums floats in any order.
    ListSumFloatFast,
    /// Sums the first `n` integers. The caller keeps `n` within the length.
    ListSumPrefixInt,
    /// Adds products in any order.
    ListDot(Number),
    /// Adds products strictly left to right.
    ListDotStrict,
    MatMulSum,
    MatMulRow,
    SimdFloatBatch(FloatKernel),
    SimdFloatLanes(FloatKernel, u32),
    CoupledModSum(CoupledKernel, AffineMap),
    /// Runs any number of steps, one by one.
    CoupledModSteps(CoupledKernel),
    /// Runs exactly this many steps in vectors, from states in `0..modulus`.
    CoupledModChunk(CoupledKernel, AffineMap, i64),
    MapNew,
    /// Returns the address of the entry, or `!slot` of the slot where the key belongs.
    MapFind {
        key_is_str: bool,
    },
    MapSet {
        key_is_str: bool,
    },
    MapGrow {
        key_is_str: bool,
    },
    MapRemove {
        key_is_str: bool,
    },
    HashStr,
    ModLinearSum(Recurrence),
    ModLinearChunk(Recurrence),
}

/// Runtime helpers that the module calls, in the order of their first call.
///
/// Helpers follow the program functions, so the first call fixes the index of a helper. Emitting a
/// helper body adds the helpers it calls, and an uncalled helper never reaches the module.
struct HelperTable {
    first_index: u32,
    called: RefCell<Vec<Helper>>,
}

impl HelperTable {
    fn index_of(&self, helper: Helper) -> u32 {
        let mut called = self.called.borrow_mut();
        let position = called.iter().position(|h| *h == helper).unwrap_or_else(|| {
            called.push(helper);
            called.len() - 1
        });
        self.first_index + position as u32
    }

    fn get(&self, position: usize) -> Option<Helper> {
        self.called.borrow().get(position).cloned()
    }

    fn contains(&self, helper: Helper) -> bool {
        self.called.borrow().contains(&helper)
    }
}

const SHADOW_STACK_BYTES: usize = 16384;
/// One direct-mapped table serves every memoized function: their bodies call only themselves, so two
/// outer calls never overlap. Entry layout: key, value, generation, padding.
const MEMO_ENTRIES: i64 = 128;
const MEMO_ENTRY_SHIFT: i64 = 5;
const MEMO_TABLE_BYTES: usize = (MEMO_ENTRIES as usize) << MEMO_ENTRY_SHIFT;
/// Longest number text, rounded up to whole words: a sign with 19 digits, or a sign with 13 digits,
/// the point and 6 decimals.
const PRINT_BUFFER_BYTES: usize = 24;
/// Smallest capacity that `ListAppend` grows a list to.
const LIST_MIN_CAPACITY: i64 = 16;
/// Map layout: `[len, capacity, used, table_ptr]`. `used` counts the occupied and deleted slots. The
/// table holds one control byte for each slot, then the `[key, value]` entries. The first table
/// follows the header in the same allocation.
const MAP_LEN: u32 = 0;
const MAP_CAPACITY: u32 = 8;
const MAP_USED: u32 = 16;
const MAP_TABLE: u32 = 24;
const MAP_HEADER_BYTES: i64 = 32;
const MAP_ENTRY_BYTES: i64 = 16;
/// A power of two, and a multiple of 8 so that the entries stay aligned.
const MAP_MIN_CAPACITY: i64 = 16;
const MAP_SLOT_EMPTY: i64 = 0;
const MAP_SLOT_OCCUPIED: i64 = 1;
const MAP_SLOT_DELETED: i64 = 2;
const GC_INITIAL_THRESHOLD: i64 = 262_144;
const GC_MAGIC_LIVE: i64 = 0x434C_0000i64 << 32;
const GC_MAGIC_FREE: i64 = 0x434C_0001i64 << 32;
const GC_MAGIC_MARK: i64 = 0x434C_0002i64 << 32;
const GC_MAGIC_GRAY: i64 = 0x434C_0003i64 << 32;
const GC_MAGIC_MASK: i64 = -0x1_0000_0000i64;
const GC_SIZE_MASK: i64 = 0xFFFF_FFFFi64;

struct HostImports {
    print_str: Option<u32>,
    read_file: Option<u32>,
    write_file: Option<u32>,
    clock_ms: Option<u32>,
    serve_http: Option<u32>,
}

#[derive(Default)]
struct Signatures {
    custom: Vec<(Vec<u8>, Vec<u8>)>,
    internal: Vec<(u32, bool)>,
}

impl Signatures {
    fn add_custom(&mut self, params: Vec<u8>, results: Vec<u8>) -> u32 {
        debug_assert!(self.internal.is_empty());
        let idx = self.custom.len() as u32;
        self.custom.push((params, results));
        idx
    }

    // All internal parameters and non-void results are i64.
    fn intern(&mut self, arity: usize, result: bool) -> u32 {
        let sig = (arity as u32, result);
        if let Some(i) = self.internal.iter().position(|&s| s == sig) {
            return self.custom.len() as u32 + i as u32;
        }
        self.internal.push(sig);
        self.custom.len() as u32 + self.internal.len() as u32 - 1
    }

    fn count(&self) -> usize {
        self.custom.len() + self.internal.len()
    }

    fn encode(&self) -> Bytes {
        let mut out = Bytes::default();
        for (params, results) in &self.custom {
            out.byte(0x60);
            out.uint(params.len() as u32);
            out.bytes(params);
            out.uint(results.len() as u32);
            out.bytes(results);
        }
        for &(arity, result) in &self.internal {
            out.byte(0x60);
            out.uint(arity);
            out.0.extend(std::iter::repeat_n(I64, arity as usize));
            out.byte(result as u8);
            if result {
                out.byte(I64);
            }
        }
        out
    }
}

type ForeignKey = (String, String, Vec<C>, C, bool);
type Callback = (FuncId, Vec<C>, C);

fn c_signature(types: &mut Signatures, args: &[C], ret: &C, callback: bool, variadic: bool) -> u32 {
    let scalar = |ty: &C| match ty {
        C::Int => I64,
        C::Bool if !callback => I64,
        C::Float => F64,
        _ => I32,
    };
    let mut params = Vec::new();
    if matches!(ret, C::Struct(_)) {
        params.push(I32);
    }
    params.extend(args.iter().map(scalar));
    if variadic {
        params.push(I32);
    }
    let results = match ret {
        C::Void | C::Struct(_) => vec![],
        _ => vec![scalar(ret)],
    };
    types.add_custom(params, results)
}

impl Bytes {
    // The two locals hold the current record and the fixed C buffer base.
    // Save parent records on the operand stack while visiting inline children.
    fn c_fields(&mut self, hb: &HelperTable, fields: &[C], record: u32, base: u32, encode: bool) {
        let buffer = record + 1;
        let layout = c_struct_layout(fields, 4);
        for (i, (ty, offset)) in fields.iter().zip(layout.offsets).enumerate() {
            let at = base + offset as u32;
            let slot = i as u32 * 8;
            if let C::Struct(child) = ty {
                self.get(record);
                if encode {
                    self.field(record, slot);
                    self.set(record);
                } else {
                    self.addr(record);
                    self.int(child.len() as i64 * 8);
                    self.call_helper(hb, Helper::Alloc);
                    self.tee(record);
                    self.store(slot);
                }
                self.c_fields(hb, child, record, at, encode);
                self.set(record);
                continue;
            }
            if encode {
                self.addr(buffer);
                self.field(record, slot);
                match ty {
                    C::Int | C::Float => self.store(at),
                    C::Bool => {
                        self.bytes(&[0x50, 0x45, 0x3a, 0]);
                        self.uint(at);
                    }
                    _ => {
                        if *ty == C::Str {
                            self.call_helper(hb, Helper::ToCstr);
                        }
                        self.bytes(&[WRAP, 0x36, 2]);
                        self.uint(at);
                    }
                }
            } else {
                self.addr(record);
                self.addr(buffer);
                match ty {
                    C::Int | C::Float => self.load(at),
                    C::Bool => {
                        self.bytes(&[0x2d, 0]);
                        self.uint(at);
                        self.bytes(&[0x45, 0x45, EXTEND]);
                    }
                    C::Int32 => {
                        self.bytes(&[0x34, 2]); // i64.load32_s
                        self.uint(at);
                    }
                    _ => {
                        self.bytes(&[0x28, 2]);
                        self.uint(at);
                        self.byte(EXTEND);
                        if *ty == C::Str {
                            self.call_helper(hb, Helper::FromCstr);
                        }
                    }
                }
                self.store(slot);
            }
        }
    }

    fn emit_c_value(&mut self, hb: &HelperTable, ty: &C, tmp: u32, callback: bool) {
        match ty {
            C::Struct(fields) => {
                self.set(tmp);
                let size = c_struct_layout(fields, 4).size;
                if callback {
                    self.get(0);
                    self.byte(EXTEND);
                } else {
                    self.int(size as i64);
                    self.call_helper(hb, Helper::Alloc);
                }
                self.set(tmp + 1);
                // Zero padding without requiring Wasm bulk-memory instructions.
                for offset in (0..size).step_by(8) {
                    if size - offset >= 8 {
                        self.addr(tmp + 1);
                        self.int(0);
                        self.store(offset as u32);
                    } else {
                        for byte in offset..size {
                            self.addr(tmp + 1);
                            self.i32(0);
                            self.bytes(&[0x3a, 0]);
                            self.uint(byte as u32);
                        }
                    }
                }
                self.c_fields(hb, fields, tmp, 0, true);
                if !callback {
                    self.addr(tmp + 1);
                }
            }
            C::Str => {
                self.call_helper(hb, Helper::ToCstr);
                self.byte(WRAP);
            }
            C::Int32 | C::Ptr | C::Callback { .. } => self.byte(WRAP),
            C::Float => self.byte(F64_FROM_BITS),
            C::Bool => {
                self.bytes(&[0x50, 0x45]);
                if !callback {
                    self.byte(EXTEND);
                }
            }
            _ => {}
        }
    }

    fn read_c_value(&mut self, hb: &HelperTable, ty: &C, tmp: u32, callback: bool) {
        match ty {
            C::Struct(fields) => {
                self.byte(EXTEND);
                self.set(tmp + 1);
                self.int(fields.len() as i64 * 8);
                self.call_helper(hb, Helper::Alloc);
                self.tee(tmp);
                self.c_fields(hb, fields, tmp, 0, false);
            }
            C::Str => {
                self.byte(EXTEND);
                self.call_helper(hb, Helper::FromCstr);
            }
            C::Ptr | C::Callback { .. } => self.byte(EXTEND),
            C::Int32 => self.byte(EXTEND_SIGNED),
            C::Float => self.byte(F64_TO_BITS),
            C::Bool => self.bytes(&[if callback { 0x45 } else { 0x50 }, 0x45, EXTEND]),
            C::Void => self.int(0),
            C::Int => {}
        }
    }
}

struct Module {
    callbacks: Vec<Callback>,
    foreign: HashMap<ForeignKey, u32>,
    bridge: Option<u32>,
    types: Signatures,
    imports: HostImports,
    functions: BTreeMap<FuncId, (u32, bool)>,
    table: BTreeMap<FuncId, u32>,
    helpers: HelperTable,
    /// Address of each string that a function loads, by index in `IrProgram::strings`.
    strings: BTreeMap<u32, i64>,
    /// Addresses of "true" and "false", when a function converts a Boolean to text.
    booleans: Option<(i64, i64)>,
    /// Without a heap there is no allocator, collector, shadow stack, or arena.
    has_heap: bool,
    /// End of the buffer that `PrintInt` and `PrintFloat` fill backwards.
    print_buffer_end: i64,
    shadow_base: i64,
    heap_start: i64,
    memo_base: i64,
    /// Global that counts outer calls. An entry is valid only in the generation that wrote it, so
    /// raising the count empties the table, also after a trap.
    memo_generation: u8,
    /// Memoized body of each `branching_recursion` function. Only the body calls it. Everything
    /// else calls the wrapper in `functions`, which starts an empty table.
    memo_bodies: BTreeMap<FuncId, u32>,
}

fn string(data: &mut Vec<u8>, value: &str) -> i64 {
    let ptr = 16 + data.len() as i64;
    data.extend((value.len() as u64).to_le_bytes());
    data.extend(value.as_bytes());
    data.resize(data.len().next_multiple_of(8), 0);
    ptr
}

/// What the program functions need from the module around them.
#[derive(Default)]
struct Requirements {
    strings: BTreeSet<u32>,
    print: bool,
    print_number: bool,
    booleans: bool,
    heap: bool,
    indirect_call: bool,
    read_file: bool,
    write_file: bool,
    clock_ms: bool,
    serve_http: bool,
}

impl Requirements {
    fn of(program: &IrProgram) -> Self {
        let mut needs = Self::default();
        for f in &program.functions {
            let direct = direct_number_prints(f);
            for (b, block) in f.blocks.iter().enumerate() {
                for (i, inst) in block.insts.iter().enumerate() {
                    needs.heap |= allocates(inst) && !direct.contains(&(b, i));
                    match inst {
                        IrInst::ConstStr { str_id, .. } => {
                            needs.strings.insert(*str_id);
                        }
                        IrInst::Print { .. } => needs.print = true,
                        IrInst::BoolToStr { .. } => needs.booleans = true,
                        IrInst::CallCap { .. } => needs.indirect_call = true,
                        IrInst::FileRead { .. } => needs.read_file = true,
                        IrInst::FileWrite { .. } => needs.write_file = true,
                        IrInst::ClockMs { .. } => needs.clock_ms = true,
                        IrInst::TcpServeHttpOnce { .. } => needs.serve_http = true,
                        _ => {}
                    }
                }
            }
            needs.print_number |= !direct.is_empty();
        }
        needs
    }
}

/// Whether the instruction calls the allocator, directly or through a runtime helper.
fn allocates(inst: &IrInst) -> bool {
    if matches!(inst, IrInst::CCall { variadic_fixed: Some(n), args, .. } if *n < args.len()) {
        return true;
    }
    if let IrInst::CCall {
        arg_types,
        ret_type,
        c_arg_types,
        c_ret_type,
        ..
    } = inst
    {
        return resolve_c_arg_types(arg_types, c_arg_types)
            .iter()
            .chain(std::iter::once(&resolve_c_ret_type(
                *ret_type,
                c_ret_type.as_ref(),
            )))
            .any(|ty| ty.contains_struct() || ty.contains_str());
    }
    if matches!(inst, IrInst::CCallbackPtr { .. } | IrInst::CReadCStr { .. }) {
        return true;
    }
    matches!(
        inst,
        IrInst::HostStdCall { .. }
            | IrInst::AllocRecord { .. }
            | IrInst::ListNew { .. }
            | IrInst::ListAppend { .. }
            | IrInst::ListTake { .. }
            | IrInst::IntToStr { .. }
            | IrInst::FloatToStr { .. }
            | IrInst::StrConcat { .. }
            | IrInst::FileRead { .. }
            | IrInst::AllocCap { .. }
            | IrInst::MapNew { .. }
            | IrInst::MapSet { .. }
    )
}

/// Returns the `IntToStr` or `FloatToStr` whose text only the `Print` at `consumer` reads, when the
/// number still has the same value there. Such a pair prints the text without building a string.
fn fusible_number_print(insts: &[IrInst], consumer: usize, vreg_uses: &[u32]) -> Option<usize> {
    let IrInst::Print { val: text } = insts[consumer] else {
        return None;
    };
    if vreg_uses.get(text.0 as usize) != Some(&1) {
        return None;
    }
    let idx = insts[..consumer]
        .iter()
        .rposition(|i| i.dst() == Some(text))?;
    let (IrInst::IntToStr { val, .. } | IrInst::FloatToStr { val, .. }) = insts[idx] else {
        return None;
    };
    let redefined = insts[idx + 1..consumer]
        .iter()
        .any(|i| i.dst() == Some(val));
    (!redefined).then_some(idx)
}

/// Block and instruction positions of every conversion that `fusible_number_print` accepts.
fn direct_number_prints(f: &IrFunction) -> BTreeSet<(usize, usize)> {
    let vreg_uses = count_vreg_uses(f);
    let mut found = BTreeSet::new();
    for (b, block) in f.blocks.iter().enumerate() {
        for i in 0..block.insts.len() {
            if let Some(idx) = fusible_number_print(&block.insts, i, &vreg_uses) {
                found.insert((b, idx));
            }
        }
    }
    found
}

/// Encodes `program` as a module that holds only the helpers, sections, globals, imports, and
/// literals its functions use.
pub fn compile_wasm(program: &IrProgram, proof_cert: Option<&[u8]>) -> Result<Vec<u8>, String> {
    let needs = Requirements::of(program);
    let mut data = Vec::new();
    let mut strings = BTreeMap::new();
    for &id in &needs.strings {
        let text = program.strings.get(id as usize).ok_or("unknown string")?;
        strings.insert(id, string(&mut data, text));
    }
    let booleans = needs
        .booleans
        .then(|| (string(&mut data, "true"), string(&mut data, "false")));
    let memoized: Vec<&IrFunction> = program
        .functions
        .iter()
        .filter(|f| branching_recursion(f))
        .collect();

    // Memory: literals, number print buffer, memo table, shadow stack, heap. `string` keeps the
    // literals 8-byte aligned.
    let print_buffer_end = 16
        + data.len()
        + if needs.print_number {
            PRINT_BUFFER_BYTES
        } else {
            0
        };
    let memo_base = print_buffer_end;
    let shadow_base = memo_base
        + if memoized.is_empty() {
            0
        } else {
            MEMO_TABLE_BYTES
        };
    let heap_start = shadow_base + if needs.heap { SHADOW_STACK_BYTES } else { 0 };
    let pages = heap_start.div_ceil(65536);
    if pages > 65536 {
        return Err("static data exceeds Wasm memory".into());
    }

    let mut types = Signatures::default();
    let mut import_entries: Vec<(&str, &str, u32)> = Vec::new();
    let mut import = |needed: bool, name: &'static str, params: &[u8], results: &[u8]| {
        needed.then(|| {
            let ty = types.add_custom(params.to_vec(), results.to_vec());
            import_entries.push(("env", name, ty));
            import_entries.len() as u32 - 1
        })
    };
    let imports = HostImports {
        print_str: import(needs.print, "print_str", &[I32, I32], &[]),
        read_file: import(needs.read_file, "read_file", &[I32; 4], &[I32]),
        write_file: import(needs.write_file, "write_file", &[I32; 4], &[]),
        clock_ms: import(needs.clock_ms, "clock_ms", &[], &[I64]),
        serve_http: import(
            needs.serve_http,
            "serve_http_once",
            &[I64, I32, I32],
            &[I64],
        ),
    };

    let mut callbacks = Vec::new();
    let mut foreign = HashMap::new();
    let mut bridge = None;
    let mut export_alloc = false;
    for inst in program
        .functions
        .iter()
        .flat_map(|f| &f.blocks)
        .flat_map(|b| &b.insts)
    {
        match inst {
            IrInst::CCall {
                library,
                symbol,
                arg_types,
                ret_type,
                args,
                c_arg_types,
                c_ret_type,
                variadic_fixed,
                ..
            } => {
                let mut params = resolve_c_arg_types(arg_types, c_arg_types);
                let ret = resolve_c_ret_type(*ret_type, c_ret_type.as_ref());
                if args.len() != arg_types.len()
                    || args.len() != params.len()
                    || params.contains(&C::Void)
                {
                    return Err("invalid C import arguments".into());
                }
                export_alloc |= allocates(inst);
                if let Some(fixed) = *variadic_fixed {
                    if fixed > params.len() {
                        return Err("missing fixed C arguments".into());
                    }
                    params.truncate(fixed);
                }
                let key = (
                    library.clone(),
                    symbol.clone(),
                    params,
                    ret,
                    variadic_fixed.is_some(),
                );
                if !foreign.contains_key(&key) {
                    let ty = c_signature(&mut types, &key.2, &key.3, false, key.4);
                    import_entries.push((library, symbol, ty));
                    foreign.insert(key, import_entries.len() as u32 - 1);
                }
            }
            IrInst::CCallbackPtr {
                func,
                param_types,
                ret_type,
                ..
            } => {
                let key = (*func, param_types.clone(), ret_type.clone());
                if !callbacks.contains(&key) {
                    callbacks.push(key);
                }
                export_alloc = true;
            }
            IrInst::HostStdCall { .. } if bridge.is_none() => {
                bridge = Some(import_entries.len() as u32);
                let ty = types.add_custom(vec![I32, I32], vec![I32]);
                import_entries.push(("clarity_host", "call", ty));
                export_alloc = true;
            }
            _ => {}
        }
    }
    let alloc_type = export_alloc.then(|| types.add_custom(vec![I32], vec![I32]));
    let first_function = import_entries.len() as u32;
    let first_memo_body = first_function + program.functions.len() as u32;
    // 6 mutable i64 heap globals:
    // 0: heap_ptr, 1: shadow_sp, 2: alloc_head, 3: gc_limit, 4: free_head, 5: arena_depth
    let mut globals = Vec::new();
    if needs.heap {
        let (shadow, heap) = (shadow_base as i64, heap_start as i64);
        globals.extend([heap, shadow, 0, heap + GC_INITIAL_THRESHOLD, 0, 0]);
    }
    if bridge.is_some() {
        globals.push(0); // RPC cursor, global 6
    }
    let memo_generation = globals.len() as u8;
    if !memoized.is_empty() {
        globals.push(0); // zero marks an entry that was never written
    }
    let first_callback = first_memo_body + memoized.len() as u32;
    let module_callback_count = callbacks.len() as u32;
    let callback_types: Vec<_> = callbacks
        .iter()
        .map(|(_, args, ret)| c_signature(&mut types, args, ret, true, false))
        .collect();
    let mut module = Module {
        callbacks,
        foreign,
        bridge,
        types,
        imports,
        functions: BTreeMap::new(),
        table: BTreeMap::new(),
        helpers: HelperTable {
            first_index: first_callback + module_callback_count,
            called: RefCell::default(),
        },
        strings,
        booleans,
        has_heap: needs.heap,
        print_buffer_end: print_buffer_end as i64,
        shadow_base: shadow_base as i64,
        heap_start: heap_start as i64,
        memo_base: memo_base as i64,
        memo_generation,
        memo_bodies: BTreeMap::new(),
    };

    let mut signatures = Vec::new();
    let mut names = BTreeSet::from(["memory"]);
    let mut exports = Bytes::default();
    let mut export_count = 1;
    exports.vector(b"memory");
    exports.bytes(&[2, 0]);
    for (index, f) in (first_function..).zip(&program.functions) {
        let result = f.return_type != IrType::Void;
        if module.functions.insert(f.id, (index, result)).is_some() {
            return Err(format!("duplicate function id {:?}", f.id));
        }
        signatures.push(module.types.intern(f.params.len(), result));
        if !f.is_handler_thunk {
            if !names.insert(&f.name) {
                return Err(format!("duplicate export {}", f.name));
            }
            exports.vector(f.name.as_bytes());
            exports.indexed(0, index);
            export_count += 1;
        }
    }
    for (index, f) in (first_memo_body..).zip(&memoized) {
        module.memo_bodies.insert(f.id, index);
        signatures.push(module.types.intern(1, true));
    }
    if let Some(entry) = program.entry {
        let &(index, _) = module
            .functions
            .get(&entry)
            .ok_or("unknown entry function")?;
        if !names.contains("main") {
            exports.vector(b"main");
            exports.indexed(0, index);
            export_count += 1;
        }
    }

    let table_start = u32::from(!module.callbacks.is_empty());
    let mut handlers: Vec<_> = (first_callback..module.helpers.first_index).collect();
    if table_start != 0 {
        if !names.insert("__indirect_function_table") {
            return Err("duplicate table export".into());
        }
        exports.vector(b"__indirect_function_table");
        exports.indexed(1, 0);
        export_count += 1;
    }
    for id in crate::ir::collect_indirect_func_ids(program) {
        let &(index, _) = module
            .functions
            .get(&id)
            .ok_or("unknown capability handler")?;
        module.table.insert(id, table_start + handlers.len() as u32);
        handlers.push(index);
    }

    let mut bodies = Vec::new();
    for f in &program.functions {
        bodies.push(match module.memo_bodies.get(&f.id) {
            Some(&memo_body) => memo_wrapper(memo_body, module.memo_generation),
            None => module.function(f)?,
        });
    }
    for f in memoized {
        bodies.push(module.function(f)?);
    }
    signatures.extend(callback_types);
    for (func, params, ret) in &module.callbacks {
        let &(target, _) = module.functions.get(func).ok_or("unknown C callback")?;
        let shift = u32::from(matches!(ret, C::Struct(_)));
        let tmp = params.len() as u32 + shift;
        let mut b = Bytes::default();
        b.locals(3, false);
        b.defer_gc();
        b.set(tmp + 2);
        for (i, ty) in params.iter().enumerate() {
            b.get(i as u32 + shift);
            b.read_c_value(&module.helpers, ty, tmp, true);
        }
        b.indexed(0x10, target);
        b.emit_c_value(&module.helpers, ret, tmp, true);
        b.get(tmp + 2);
        b.bytes(&[0x24, 3]);
        b.byte(END);
        bodies.push(b);
    }
    let mut position = 0;
    while let Some(helper) = module.helpers.get(position) {
        let mut body = Bytes::default();
        let (arity, result) = body.runtime(helper, &module)?;
        body.byte(END);
        signatures.push(module.types.intern(arity, result));
        bodies.push(body);
        position += 1;
    }
    if let Some(ty) = alloc_type {
        if !names.insert("clarity_alloc") {
            return Err("duplicate export clarity_alloc".into());
        }
        exports.vector(b"clarity_alloc");
        exports.indexed(0, first_function + bodies.len() as u32);
        export_count += 1;
        let mut body = Bytes(vec![0, 0x20, 0, EXTEND]);
        body.call_helper(&module.helpers, Helper::Alloc);
        body.bytes(&[WRAP, END]);
        signatures.push(ty);
        bodies.push(body);
    }
    if module.helpers.contains(Helper::Alloc) != needs.heap {
        return Err("Wasm: heap use does not match the emitted helpers".into());
    }

    let mut out = Bytes(MAGIC.to_vec());
    out.counted_section(1, module.types.count(), module.types.encode());
    let mut import_section = Bytes::default();
    for (library, name, ty) in &import_entries {
        import_section.vector(library.as_bytes());
        import_section.vector(name.as_bytes());
        import_section.byte(0);
        import_section.uint(*ty);
    }
    out.counted_section(2, import_entries.len(), import_section);
    let mut function_section = Bytes::default();
    for &ty in &signatures {
        function_section.uint(ty);
    }
    out.counted_section(3, signatures.len(), function_section);
    // An indirect call needs a table to validate, also when no function creates a capability.
    if needs.indirect_call || !handlers.is_empty() {
        let mut table = Bytes(vec![0x70, 0]);
        table.uint(table_start + handlers.len() as u32);
        out.counted_section(4, 1, table);
    }
    let mut memory = Bytes(vec![0]);
    memory.uint(pages as u32);
    out.counted_section(5, 1, memory);
    let mut global_section = Bytes::default();
    for &init in &globals {
        global_section.bytes(&[I64, 1]);
        global_section.int(init);
        global_section.byte(END);
    }
    out.counted_section(6, globals.len(), global_section);
    out.counted_section(7, export_count, exports);
    if !handlers.is_empty() {
        let mut elements = Bytes(vec![0, 0x41, table_start as u8, END]);
        elements.uint(handlers.len() as u32);
        for &index in &handlers {
            elements.uint(index);
        }
        out.counted_section(9, 1, elements);
    }
    let mut code = Bytes::default();
    for body in &bodies {
        code.vector(&body.0);
    }
    out.counted_section(10, bodies.len(), code);
    if !data.is_empty() {
        let mut literals = Bytes(vec![0]);
        literals.i32(16);
        literals.byte(END);
        literals.vector(&data);
        out.counted_section(11, 1, literals);
    }
    if let Some(proof) = proof_cert {
        let mut custom = Bytes::default();
        custom.vector(WASM_PROOF_SECTION_NAME.as_bytes());
        custom.bytes(proof);
        out.section(0, custom);
    }
    Ok(out.0)
}

/// Starts a new memo generation, then runs the memoized body.
fn memo_wrapper(memo_body: u32, generation: u8) -> Bytes {
    let mut b = Bytes::default();
    b.uint(0); // no locals
    b.bytes(&[0x23, generation]);
    b.int(1);
    b.byte(ADD);
    b.bytes(&[0x24, generation]);
    b.get(0);
    b.indexed(0x10, memo_body);
    b.byte(END);
    b
}

/// Structured control flow. A label names the block that a branch to it continues at.
enum WasmRegion {
    /// Instructions of a block, plus its `Return` or `Trap`.
    Block(BlockId),
    Seq(Vec<WasmRegion>),
    If {
        head: BlockId,
        then_r: Box<WasmRegion>,
        else_r: Box<WasmRegion>,
    },
    /// Instructions of `head`, then `br_if target` on the arm `on_true` selects. The other arm
    /// falls through.
    BranchTo {
        head: BlockId,
        on_true: bool,
        target: BlockId,
    },
    Jump(BlockId),
    /// `loop ... end`. The label continues at `header`, the start of the body.
    Loop {
        header: BlockId,
        body: Box<WasmRegion>,
    },
    /// `block ... end`. The label continues at `follow`, the code after the scope.
    Scope {
        follow: BlockId,
        body: Box<WasmRegion>,
    },
}

fn visit_block_vreg_uses(block: &IrBlock, bump: &mut impl FnMut(VReg)) {
    for inst in &block.insts {
        match inst {
            IrInst::Copy { src, .. }
            | IrInst::BitcastFloatToInt { src, .. }
            | IrInst::BitcastIntToFloat { src, .. }
            | IrInst::StoreSlot { val: src, .. }
            | IrInst::UnaryOp { src, .. }
            | IrInst::AssertNonZero { val: src, .. }
            | IrInst::IntToStr { val: src, .. }
            | IrInst::BoolToStr { val: src, .. }
            | IrInst::Print { val: src }
            | IrInst::FileRead { path: src, .. }
            | IrInst::LoadField { ptr: src, .. }
            | IrInst::ListLen { list: src, .. } => bump(*src),
            IrInst::BinOp { lhs, rhs, .. }
            | IrInst::PercentRound {
                val: lhs,
                rate: rhs,
                ..
            }
            | IrInst::AssertInBounds {
                list: lhs,
                idx: rhs,
                ..
            }
            | IrInst::StrConcat { lhs, rhs, .. }
            | IrInst::StrContains {
                haystack: lhs,
                needle: rhs,
                ..
            }
            | IrInst::FileWrite {
                path: lhs,
                content: rhs,
            }
            | IrInst::TcpServeHttpOnce {
                port: lhs,
                body: rhs,
                ..
            }
            | IrInst::ListAppend {
                list: lhs,
                val: rhs,
            }
            | IrInst::ListGet {
                list: lhs,
                idx: rhs,
                ..
            }
            | IrInst::ListTake {
                list: lhs,
                count: rhs,
                ..
            }
            | IrInst::MapHas {
                map: lhs, key: rhs, ..
            }
            | IrInst::MapRemove {
                map: lhs, key: rhs, ..
            } => {
                bump(*lhs);
                bump(*rhs);
            }
            IrInst::Clamp { val, low, high, .. }
            | IrInst::ListGetOrDefault {
                list: val,
                idx: low,
                default: high,
                ..
            }
            | IrInst::ListSet {
                list: val,
                idx: low,
                val: high,
            }
            | IrInst::ListDot {
                lhs: val,
                rhs: low,
                len: high,
                ..
            }
            | IrInst::MapSet {
                map: val,
                key: low,
                val: high,
                ..
            }
            | IrInst::MapGetOrDefault {
                map: val,
                key: low,
                default: high,
                ..
            } => {
                bump(*val);
                bump(*low);
                bump(*high);
            }
            IrInst::ListWeightedSum { terms, len, .. } => {
                for &(list, _) in terms {
                    bump(list);
                }
                bump(*len);
            }
            IrInst::MatMulSum {
                a,
                b,
                rows,
                inner,
                cols,
                ..
            } => {
                bump(*a);
                bump(*b);
                bump(*rows);
                bump(*inner);
                bump(*cols);
            }
            IrInst::SimdFloatBatch {
                chains,
                steps,
                inputs,
                ..
            } => {
                bump(*chains);
                bump(*steps);
                for &v in inputs {
                    bump(v);
                }
            }
            IrInst::CoupledModSum { steps, lanes, .. } => {
                bump(*steps);
                for lane in lanes {
                    bump(lane.init);
                }
            }
            IrInst::MapNew { .. } => {}
            IrInst::MapLen { map, .. } => bump(*map),
            IrInst::AllocRecord { fields, .. } | IrInst::ListNew { elems: fields, .. } => {
                for &v in fields {
                    bump(v);
                }
            }
            IrInst::AllocCap { methods, .. } => {
                for (_, env) in methods {
                    for &v in env {
                        bump(v);
                    }
                }
            }
            IrInst::Call { args, .. }
            | IrInst::CCall { args, .. }
            | IrInst::HostStdCall { args, .. } => {
                for &v in args {
                    bump(v);
                }
            }
            IrInst::CallCap { cap, args, .. } => {
                bump(*cap);
                for &v in args {
                    bump(v);
                }
            }
            IrInst::ConstInt { .. }
            | IrInst::ConstFloat { .. }
            | IrInst::ConstBool { .. }
            | IrInst::ConstStr { .. }
            | IrInst::LoadSlot { .. }
            | IrInst::ClockMs { .. }
            | IrInst::CCallbackPtr { .. }
            | IrInst::Nop => {}
            IrInst::Select {
                cond,
                then_val,
                else_val,
                ..
            } => {
                bump(*cond);
                bump(*then_val);
                bump(*else_val);
            }
            IrInst::FloatToStr { val, .. } => bump(*val),
            IrInst::CMemRead { ptr, .. } | IrInst::CReadCStr { ptr, .. } => bump(*ptr),
            IrInst::CMemWrite { ptr, val, .. } => {
                bump(*ptr);
                bump(*val);
            }
            IrInst::ListSum { list, .. } => bump(*list),
            IrInst::ModLinearSum { init, steps, .. } => {
                bump(*init);
                bump(*steps);
            }
        }
    }
    match block.term {
        IrTerminator::Branch { cond, .. } => bump(cond),
        IrTerminator::Return(Some(v)) => bump(v),
        IrTerminator::Jump(_) | IrTerminator::Return(None) | IrTerminator::Trap(_) => {}
    }
}

fn count_vreg_uses(f: &IrFunction) -> Vec<u32> {
    let mut uses = vec![0u32; f.vreg_types.len()];
    let mut bump = |v: VReg| {
        if let Some(c) = uses.get_mut(v.0 as usize) {
            *c += 1;
        }
    };
    for block in &f.blocks {
        visit_block_vreg_uses(block, &mut bump);
    }
    uses
}

fn has_loop(f: &IrFunction) -> bool {
    let blocks: BTreeMap<BlockId, &IrBlock> = f.blocks.iter().map(|b| (b.id, b)).collect();
    for blk in &f.blocks {
        let succs = match blk.term {
            IrTerminator::Jump(next) => vec![next],
            IrTerminator::Branch {
                then_bb, else_bb, ..
            } => vec![then_bb, else_bb],
            IrTerminator::Return(_) | IrTerminator::Trap(_) => Vec::new(),
        };
        for s in succs {
            if s == blk.id || can_reach_without(&blocks, s, blk.id, BlockId(u32::MAX)) {
                return true;
            }
        }
    }
    false
}

fn can_reclaim_arena(f: &IrFunction) -> bool {
    if is_gc_pointer_type(f.return_type) {
        return false;
    }
    // Functions containing loops may allocate unboundedly before returning; let GC manage them.
    if has_loop(f) {
        return false;
    }
    let direct = direct_number_prints(f);
    let mut uses_heap = false;
    for (b, block) in f.blocks.iter().enumerate() {
        for (i, inst) in block.insts.iter().enumerate() {
            uses_heap |= allocates(inst) && !direct.contains(&(b, i));
            match inst {
                // A list or map from outside may keep memory that the arena would reclaim.
                IrInst::ListAppend { .. }
                | IrInst::MapSet { .. }
                | IrInst::CallCap { .. }
                | IrInst::CCall { .. }
                | IrInst::CCallbackPtr { .. }
                | IrInst::HostStdCall { .. } => {
                    return false;
                }
                IrInst::ListSet { val, .. }
                    if f.vreg_types
                        .get(val.0 as usize)
                        .is_none_or(|&ty| is_gc_pointer_type(ty)) =>
                {
                    return false;
                }
                IrInst::Call { dst, args, .. } => {
                    if let Some(d) = dst
                        && let Some(&ty) = f.vreg_types.get(d.0 as usize)
                        && is_gc_pointer_type(ty)
                    {
                        return false;
                    }
                    for &a in args {
                        if let Some(ty) = f.vreg_types.get(a.0 as usize)
                            && !matches!(ty, IrType::Int | IrType::Float | IrType::Bool)
                        {
                            return false;
                        }
                    }
                }
                _ => {}
            }
        }
    }
    uses_heap
}

fn can_reach_without(
    blocks: &BTreeMap<BlockId, &IrBlock>,
    start: BlockId,
    target: BlockId,
    avoid: BlockId,
) -> bool {
    if start == avoid {
        return false;
    }
    let mut stack = vec![start];
    let mut seen = BTreeSet::new();
    while let Some(cur) = stack.pop() {
        if cur == target {
            return true;
        }
        if cur == avoid || !seen.insert(cur) {
            continue;
        }
        let Some(blk) = blocks.get(&cur) else {
            continue;
        };
        match blk.term {
            IrTerminator::Jump(next) => stack.push(next),
            IrTerminator::Branch {
                then_bb, else_bb, ..
            } => {
                stack.push(then_bb);
                stack.push(else_bb);
            }
            IrTerminator::Return(_) | IrTerminator::Trap(_) => {}
        }
    }
    false
}

/// Block positions in reverse postorder, dominators, natural loops, and code placement.
///
/// Follows the dominator tree (Ramsey, "Beyond Relooper", ICFP 2022), so every reducible CFG gets
/// native control flow without duplicated blocks: top-tested loops, rotated loops, and loop nests.
struct CfgStructurer<'a> {
    blocks: BTreeMap<BlockId, &'a IrBlock>,
    /// Reachable blocks in reverse postorder.
    order: Vec<BlockId>,
    position: BTreeMap<BlockId, usize>,
    is_loop_header: Vec<bool>,
    /// Blocks that need a label, by the block whose code they follow, latest first.
    after_block: Vec<Vec<usize>>,
    /// Loop exits, by header of the outermost loop they leave, latest first.
    after_loop: Vec<Vec<usize>>,
    needs_label: Vec<bool>,
}

fn successors(term: &IrTerminator) -> Vec<BlockId> {
    match *term {
        IrTerminator::Jump(next) => vec![next],
        IrTerminator::Branch {
            then_bb, else_bb, ..
        } => vec![then_bb, else_bb],
        IrTerminator::Return(_) | IrTerminator::Trap(_) => Vec::new(),
    }
}

fn reverse_postorder(blocks: &BTreeMap<BlockId, &IrBlock>, entry: BlockId) -> Option<Vec<BlockId>> {
    let mut seen = BTreeSet::from([entry]);
    let mut stack = vec![(entry, successors(&blocks.get(&entry)?.term))];
    let mut order = Vec::new();
    while let Some((block, pending)) = stack.last_mut() {
        if let Some(next) = pending.pop() {
            if seen.insert(next) {
                stack.push((next, successors(&blocks.get(&next)?.term)));
            }
        } else {
            order.push(*block);
            stack.pop();
        }
    }
    order.reverse();
    Some(order)
}

/// Immediate dominators by reverse postorder position (Cooper, Harvey, Kennedy).
fn immediate_dominators(preds: &[Vec<usize>]) -> Vec<usize> {
    const UNKNOWN: usize = usize::MAX;
    let mut idom = vec![UNKNOWN; preds.len()];
    idom[0] = 0;
    let mut changed = true;
    while changed {
        changed = false;
        for block in 1..preds.len() {
            let mut common = UNKNOWN;
            for &pred in preds[block].iter().filter(|&&p| idom[p] != UNKNOWN) {
                if common == UNKNOWN {
                    common = pred;
                    continue;
                }
                let mut other = pred;
                while common != other {
                    if common > other {
                        common = idom[common];
                    } else {
                        other = idom[other];
                    }
                }
            }
            if idom[block] != common {
                idom[block] = common;
                changed = true;
            }
        }
    }
    idom
}

impl<'a> CfgStructurer<'a> {
    /// Returns `None` for a CFG with duplicate, unknown, or irreducible blocks.
    fn new(f: &'a IrFunction) -> Option<Self> {
        let blocks: BTreeMap<BlockId, &IrBlock> = f.blocks.iter().map(|b| (b.id, b)).collect();
        if blocks.len() != f.blocks.len() {
            return None;
        }
        let order = reverse_postorder(&blocks, f.blocks.first()?.id)?;
        let position: BTreeMap<BlockId, usize> =
            order.iter().enumerate().map(|(i, &id)| (id, i)).collect();
        let count = order.len();
        let mut preds = vec![Vec::new(); count];
        for (from, id) in order.iter().enumerate() {
            for next in successors(&blocks[id].term) {
                preds[position[&next]].push(from);
            }
        }
        let idom = immediate_dominators(&preds);
        let dominates = |above: usize, mut below: usize| {
            while below > above {
                below = idom[below];
            }
            below == above
        };

        // `loops[header]` holds the blocks that reach a back edge without passing the header.
        let mut loops: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
        let mut needs_label = vec![false; count];
        for (to, sources) in preds.iter().enumerate() {
            let (back, forward): (Vec<usize>, Vec<usize>) =
                sources.iter().partition(|&&from| from >= to);
            if back.iter().any(|&latch| !dominates(to, latch)) {
                return None;
            }
            needs_label[to] = forward.len() > 1;
            if !back.is_empty() {
                let mut members = BTreeSet::from([to]);
                let mut stack = back;
                while let Some(block) = stack.pop() {
                    if members.insert(block) {
                        stack.extend(&preds[block]);
                    }
                }
                loops.insert(to, members);
            }
        }

        let mut after_block = vec![Vec::new(); count];
        let mut after_loop = vec![Vec::new(); count];
        for block in (1..count).rev() {
            // Headers ascend, so the first match is the outermost loop.
            let left_loop = loops
                .iter()
                .find(|(_, members)| members.contains(&idom[block]) && !members.contains(&block));
            if let Some((&header, _)) = left_loop {
                needs_label[block] = true;
                after_loop[header].push(block);
            } else if needs_label[block] {
                after_block[idom[block]].push(block);
            }
        }
        Some(Self {
            blocks,
            order,
            position,
            is_loop_header: (0..count).map(|b| loops.contains_key(&b)).collect(),
            after_block,
            after_loop,
            needs_label,
        })
    }

    /// Emits `block` and everything placed after it. `None` means the nesting is too deep.
    fn tree(&self, block: usize, depth: usize) -> Option<WasmRegion> {
        const MAX_DEPTH: usize = 1000;
        if depth > MAX_DEPTH {
            return None;
        }
        let mut region = self.block_code(block, depth)?;
        for &follow in self.after_block[block].iter().rev() {
            region = self.scope(region, follow, depth)?;
        }
        if self.is_loop_header[block] {
            region = WasmRegion::Loop {
                header: self.order[block],
                body: Box::new(region),
            };
        }
        for &follow in self.after_loop[block].iter().rev() {
            region = self.scope(region, follow, depth)?;
        }
        Some(region)
    }

    fn scope(&self, mut body: WasmRegion, follow: usize, depth: usize) -> Option<WasmRegion> {
        let label = self.order[follow];
        body.drop_final_jump(label);
        Some(WasmRegion::Seq(vec![
            WasmRegion::Scope {
                follow: label,
                body: Box::new(body),
            },
            self.tree(follow, depth + 1)?,
        ]))
    }

    fn block_code(&self, block: usize, depth: usize) -> Option<WasmRegion> {
        let head = self.order[block];
        Some(match self.blocks[&head].term {
            IrTerminator::Return(_) | IrTerminator::Trap(_) => WasmRegion::Block(head),
            IrTerminator::Jump(next) => WasmRegion::Seq(vec![
                WasmRegion::Block(head),
                self.edge(block, next, depth)?,
            ]),
            IrTerminator::Branch {
                then_bb, else_bb, ..
            } => {
                let then_r = self.edge(block, then_bb, depth)?;
                let else_r = self.edge(block, else_bb, depth)?;
                let is_jump = |r: &WasmRegion| matches!(r, WasmRegion::Jump(_));
                let continues = |to: BlockId| self.position[&to] <= block;
                // Prefer the arm that continues a loop, so a latch ends in `br_if` to its header.
                let on_true = is_jump(&then_r) && (continues(then_bb) || !continues(else_bb));
                if on_true || is_jump(&else_r) {
                    let (target, rest) = if on_true {
                        (then_bb, else_r)
                    } else {
                        (else_bb, then_r)
                    };
                    let branch = WasmRegion::BranchTo {
                        head,
                        on_true,
                        target,
                    };
                    WasmRegion::Seq(vec![branch, rest])
                } else {
                    WasmRegion::If {
                        head,
                        then_r: Box::new(then_r),
                        else_r: Box::new(else_r),
                    }
                }
            }
        })
    }

    fn edge(&self, from: usize, to: BlockId, depth: usize) -> Option<WasmRegion> {
        let target = self.position[&to];
        if target <= from || self.needs_label[target] {
            Some(WasmRegion::Jump(to))
        } else {
            self.tree(target, depth + 1)
        }
    }
}

impl WasmRegion {
    /// Removes jumps to `follow` that the end of the region reaches anyway.
    fn drop_final_jump(&mut self, follow: BlockId) {
        match self {
            Self::Jump(target) if *target == follow => *self = Self::Seq(Vec::new()),
            Self::Seq(items) => {
                if let Some(last) = items.last_mut() {
                    last.drop_final_jump(follow);
                }
            }
            Self::If { then_r, else_r, .. } => {
                then_r.drop_final_jump(follow);
                else_r.drop_final_jump(follow);
            }
            Self::Loop { body, .. } => body.drop_final_jump(follow),
            Self::Block(_) | Self::BranchTo { .. } | Self::Jump(_) | Self::Scope { .. } => {}
        }
    }
}

fn try_structure_function(f: &IrFunction) -> Option<WasmRegion> {
    CfgStructurer::new(f)?.tree(0, 0)
}

/// Pure single-integer functions with two or more self calls in one block. A memo table cannot
/// change their results, because they reach no state, host function, or other function. The native
/// backends use the same rule.
fn branching_recursion(f: &IrFunction) -> bool {
    use IrInst::*;
    if !matches!(f.params.as_slice(), [(_, IrType::Int)]) || f.return_type != IrType::Int {
        return false;
    }
    let is_self_call =
        |inst: &IrInst| matches!(inst, Call { func, args, .. } if *func == f.id && args.len() == 1);
    let is_integer_only = |inst: &IrInst| match inst {
        ConstInt { .. }
        | ConstBool { .. }
        | Copy { .. }
        | LoadSlot { .. }
        | StoreSlot { .. }
        | UnaryOp { .. }
        | Clamp { .. }
        | Nop
        | AssertNonZero { .. } => true,
        BinOp { lhs, .. } => f.vreg_types.get(lhs.0 as usize) != Some(&IrType::Str),
        _ => false,
    };
    f.blocks
        .iter()
        .flat_map(|block| &block.insts)
        .all(|inst| is_self_call(inst) || is_integer_only(inst))
        && f.blocks
            .iter()
            .any(|block| block.insts.iter().filter(|i| is_self_call(i)).count() > 1)
}

fn cmp_opcode(op: IrBinOp, invert: bool) -> Option<u8> {
    use IrBinOp::*;
    let eff = if invert {
        match op {
            Eq => Neq,
            Neq => Eq,
            Lt => Gte,
            Lte => Gt,
            Gt => Lte,
            Gte => Lt,
            _ => return None,
        }
    } else {
        op
    };
    Some(match eff {
        Eq => 0x51,
        Neq => 0x52,
        Lt => 0x53,
        Gt => 0x55,
        Lte => 0x57,
        Gte => 0x59,
        _ => return None,
    })
}

fn float_opcode(op: IrBinOp) -> Option<u8> {
    use IrBinOp::*;
    Some(match op {
        Eq => 0x61,
        Neq => 0x62,
        Lt => F64_LT,
        Gt => F64_GT,
        Lte => 0x65,
        Gte => 0x66,
        Add => F64_ADD,
        Sub => 0xa1,
        Mul => F64_MUL,
        Div => 0xa3,
        Mod | And | Or => return None,
    })
}

fn is_float(f: &IrFunction, v: VReg) -> bool {
    f.vreg_types.get(v.0 as usize) == Some(&IrType::Float)
}

/// Returns the comparison defining `cond` when it can move forward to `consumer`:
/// nothing between the two may redefine its operands.
fn fusible_comparison(
    f: &IrFunction,
    insts: &[IrInst],
    consumer: usize,
    cond: VReg,
) -> Option<usize> {
    let idx = insts[..consumer]
        .iter()
        .rposition(|i| i.dst() == Some(cond))?;
    let IrInst::BinOp { op, lhs, rhs, .. } = insts[idx] else {
        return None;
    };
    let redefined = insts[idx + 1..consumer]
        .iter()
        .any(|i| i.dst() == Some(lhs) || i.dst() == Some(rhs));
    let is_text = f.vreg_types.get(lhs.0 as usize) == Some(&IrType::Str);
    (cmp_opcode(op, false).is_some() && !is_text && !redefined).then_some(idx)
}

struct InlineCache {
    /// Single-use comparisons deferred into the `Select` that consumes them.
    comparisons: HashMap<VReg, (IrBinOp, VReg, VReg)>,
    /// Numbers whose text only the `Print` that consumes it reads, by the register of the text,
    /// with the helper that prints them.
    number_prints: HashMap<VReg, (Helper, VReg)>,
    consts: HashMap<VReg, i64>,
    slots: HashMap<VReg, SlotId>,
}

impl InlineCache {
    fn new() -> Self {
        Self {
            comparisons: HashMap::new(),
            number_prints: HashMap::new(),
            consts: HashMap::new(),
            slots: HashMap::new(),
        }
    }

    fn invalidate_slot(&mut self, slot: SlotId) {
        self.slots.retain(|_, s| *s != slot);
    }
}

fn is_gc_pointer_type(ty: IrType) -> bool {
    !matches!(
        ty,
        IrType::Int | IrType::Float | IrType::Bool | IrType::Void
    )
}

struct ShadowFrame {
    saved_sp_local: Option<u32>,
    total_roots: u32,
    vreg_offsets: HashMap<VReg, u32>,
    slot_offsets: HashMap<SlotId, u32>,
}

impl ShadowFrame {
    fn build(f: &IrFunction, needs_roots: bool, saved_sp_local: u32) -> Self {
        if !needs_roots {
            return Self {
                saved_sp_local: None,
                total_roots: 0,
                vreg_offsets: HashMap::new(),
                slot_offsets: HashMap::new(),
            };
        }
        let mut vreg_offsets = HashMap::new();
        let mut slot_offsets = HashMap::new();
        let mut idx = 0u32;
        for (i, &ty) in f.vreg_types.iter().enumerate() {
            if is_gc_pointer_type(ty) {
                vreg_offsets.insert(VReg(i as u32), idx * 8);
                idx += 1;
            }
        }
        for (i, (_, ty)) in f.slots.iter().enumerate() {
            if is_gc_pointer_type(*ty) {
                slot_offsets.insert(SlotId(i as u32), idx * 8);
                idx += 1;
            }
        }
        Self {
            saved_sp_local: (idx > 0).then_some(saved_sp_local),
            total_roots: idx,
            vreg_offsets,
            slot_offsets,
        }
    }

    fn emit_prologue(&self, b: &mut Bytes, shadow_base: i64) {
        let Some(sp_local) = self.saved_sp_local else {
            return;
        };
        let bytes = i64::from(self.total_roots) * 8;
        b.bytes(&[0x23, 1]); // global.get 1 (shadow_sp)
        b.tee(sp_local);
        b.int(bytes);
        b.byte(ADD);
        b.int(shadow_base + SHADOW_STACK_BYTES as i64);
        b.byte(0x55); // i64.gt_s
        b.trap_if();
        for i in 0..self.total_roots {
            b.addr(sp_local);
            b.int(0);
            b.store(i * 8);
        }
        b.get(sp_local);
        b.int(bytes);
        b.byte(ADD);
        b.bytes(&[0x24, 1]); // global.set 1
    }

    fn emit_epilogue(&self, b: &mut Bytes) {
        if let Some(sp_local) = self.saved_sp_local {
            b.get(sp_local);
            b.bytes(&[0x24, 1]); // global.set 1
        }
    }

    fn mirror_vreg(&self, b: &mut Bytes, v: VReg, local: u32) {
        if let (Some(sp_local), Some(&off)) = (self.saved_sp_local, self.vreg_offsets.get(&v)) {
            b.addr(sp_local);
            b.get(local);
            b.store(off);
        }
    }

    fn mirror_slot(&self, b: &mut Bytes, slot: SlotId, local: u32) {
        if let (Some(sp_local), Some(&off)) = (self.saved_sp_local, self.slot_offsets.get(&slot)) {
            b.addr(sp_local);
            b.get(local);
            b.store(off);
        }
    }
}

impl Module {
    fn emit_vreg_operand(
        &self,
        b: &mut Bytes,
        base: u32,
        slots_base: u32,
        v: VReg,
        cache: &InlineCache,
    ) {
        if let Some(&c) = cache.consts.get(&v) {
            b.int(c);
        } else if let Some(&s) = cache.slots.get(&v) {
            b.get(slots_base + s.0);
        } else {
            b.get(base + v.0);
        }
    }

    fn emit_block_body(
        &mut self,
        b: &mut Bytes,
        f: &IrFunction,
        block: &IrBlock,
        vreg_uses: &[u32],
        fuse_branch_cond: Option<VReg>,
        shadow: &ShadowFrame,
    ) -> Result<(InlineCache, Option<(IrBinOp, VReg, VReg)>), String> {
        let base = f.params.len() as u32;
        let slots_base = base + f.vreg_types.len() as u32;
        let mut cache = InlineCache::new();
        let mut fused_cmp = None;
        let mut local_uses: HashMap<VReg, u32> = HashMap::new();
        visit_block_vreg_uses(block, &mut |v| {
            *local_uses.entry(v).or_insert(0) += 1;
        });
        let single_local_use = |dst: VReg| -> bool {
            vreg_uses.get(dst.0 as usize).copied().unwrap_or(0) == 1
                && local_uses.get(&dst).copied().unwrap_or(0) == 1
        };

        // Check if the last non-nop instruction defines `fuse_branch_cond` as a single-use numeric comparison.
        let mut fused_idx = None;
        if let Some(cond_v) = fuse_branch_cond
            && single_local_use(cond_v)
        {
            for (idx, inst) in block.insts.iter().enumerate().rev() {
                if matches!(inst, IrInst::Nop) {
                    continue;
                }
                if let IrInst::BinOp { dst, op, lhs, .. } = *inst
                    && dst == cond_v
                    && cmp_opcode(op, false).is_some()
                    && f.vreg_types.get(lhs.0 as usize).copied() != Some(IrType::Str)
                {
                    fused_idx = Some(idx);
                }
                break;
            }
        }

        let select_comparisons: BTreeSet<usize> = block
            .insts
            .iter()
            .enumerate()
            .filter_map(|(idx, inst)| match *inst {
                IrInst::Select { cond, .. } if single_local_use(cond) => {
                    fusible_comparison(f, &block.insts, idx, cond)
                }
                _ => None,
            })
            .collect();

        let number_prints: BTreeSet<usize> = (0..block.insts.len())
            .filter_map(|idx| fusible_number_print(&block.insts, idx, vreg_uses))
            .collect();

        for (idx, inst) in block.insts.iter().enumerate() {
            if Some(idx) == fused_idx {
                if let IrInst::BinOp { op, lhs, rhs, .. } = *inst {
                    fused_cmp = Some((op, lhs, rhs));
                }
                continue;
            }
            match *inst {
                IrInst::BinOp { dst, op, lhs, rhs } if select_comparisons.contains(&idx) => {
                    cache.comparisons.insert(dst, (op, lhs, rhs));
                    continue;
                }
                IrInst::IntToStr { dst, val } if number_prints.contains(&idx) => {
                    cache.number_prints.insert(dst, (Helper::PrintInt, val));
                    continue;
                }
                IrInst::FloatToStr { dst, val } if number_prints.contains(&idx) => {
                    cache.number_prints.insert(dst, (Helper::PrintFloat, val));
                    continue;
                }
                IrInst::ConstFloat { dst, bits } if single_local_use(dst) => {
                    cache.consts.insert(dst, bits as i64);
                    continue;
                }
                IrInst::ConstInt { dst, value } if single_local_use(dst) => {
                    cache.consts.insert(dst, value);
                    continue;
                }
                IrInst::ConstBool { dst, value } if single_local_use(dst) => {
                    cache.consts.insert(dst, value as i64);
                    continue;
                }
                IrInst::LoadSlot { dst, slot } if single_local_use(dst) => {
                    cache.slots.insert(dst, slot);
                    continue;
                }
                _ => {}
            }
            // If a StoreSlot mutates a slot currently cached by an unconsumed LoadSlot,
            // materialize the old value to its VReg local first so order stays exact.
            if let IrInst::StoreSlot { slot, .. } = *inst {
                let to_flush: Vec<VReg> = cache
                    .slots
                    .iter()
                    .filter(|(_, s)| **s == slot)
                    .map(|(v, _)| *v)
                    .collect();
                for v in to_flush {
                    b.get(slots_base + slot.0);
                    b.set(base + v.0);
                    shadow.mirror_vreg(b, v, base + v.0);
                    cache.slots.remove(&v);
                }
            }
            self.instruction_cached(b, f, inst, &cache, shadow)?;
            if let IrInst::StoreSlot { slot, .. } = *inst {
                cache.invalidate_slot(slot);
            }
        }
        Ok((cache, fused_cmp))
    }

    fn emit_cond_i32(
        &self,
        b: &mut Bytes,
        f: &IrFunction,
        cond: VReg,
        invert: bool,
        cache: &InlineCache,
        fused: Option<(IrBinOp, VReg, VReg)>,
    ) {
        let base = f.params.len() as u32;
        let slots_base = base + f.vreg_types.len() as u32;
        if let Some((op, lhs, rhs)) = fused {
            let float = is_float(f, lhs);
            for operand in [lhs, rhs] {
                self.emit_vreg_operand(b, base, slots_base, operand, cache);
                if float {
                    b.byte(F64_FROM_BITS);
                }
            }
            if float {
                b.byte(float_opcode(op).unwrap());
                // NaN makes both `<` and `>=` false, so negate the result, not the operator.
                if invert {
                    b.byte(0x45); // i32.eqz
                }
            } else {
                b.byte(cmp_opcode(op, invert).unwrap());
            }
        } else {
            self.emit_vreg_operand(b, base, slots_base, cond, cache);
            if invert {
                b.byte(0x50); // i64.eqz -> 1 if cond == 0
            } else {
                b.int(0);
                b.byte(0x52); // i64.ne 0 -> 1 if cond != 0
            }
        }
    }

    fn emit_return_inst(
        &self,
        b: &mut Bytes,
        f: &IrFunction,
        val: Option<VReg>,
        cache: &InlineCache,
        saved_heap: Option<u32>,
        shadow: &ShadowFrame,
    ) -> Result<(), String> {
        let base = f.params.len() as u32;
        let slots_base = base + f.vreg_types.len() as u32;
        if let Some(sh) = saved_heap {
            b.get(sh);
            b.bytes(&[0x24, 0]); // global.set 0 (O(1) arena reclaim)
            b.bytes(&[0x23, 5]); // global.get 5 (arena_depth)
            b.int(1);
            b.byte(SUB);
            b.bytes(&[0x24, 5]); // global.set 5
        }
        shadow.emit_epilogue(b);
        if f.return_type != IrType::Void {
            let v = val.ok_or("missing return value")?;
            self.emit_vreg_operand(b, base, slots_base, v, cache);
            if self.memo_bodies.contains_key(&f.id) {
                self.emit_memo_store(b, slots_base + f.slots.len() as u32);
            }
        }
        b.byte(0x0f);
        Ok(())
    }

    /// Pushes the i32 address of the memo entry for the key in parameter 0.
    fn memo_entry(&self, b: &mut Bytes) {
        b.get(0);
        b.int(MEMO_ENTRIES - 1);
        b.byte(0x83); // i64.and
        b.int(MEMO_ENTRY_SHIFT);
        b.byte(0x86); // i64.shl
        b.int(self.memo_base);
        b.bytes(&[ADD, WRAP]);
    }

    /// Returns the remembered result when this outer call already computed the key.
    fn emit_memo_lookup(&self, b: &mut Bytes) {
        self.memo_entry(b);
        b.load(0);
        b.get(0);
        b.byte(0x51); // i64.eq
        self.memo_entry(b);
        b.load(16);
        b.bytes(&[0x23, self.memo_generation, 0x51]);
        b.bytes(&[0x71, 0x04, EMPTY]); // i32.and, if
        self.memo_entry(b);
        b.load(8);
        b.bytes(&[0x0f, END]);
    }

    /// Remembers the result on top of the stack and leaves it there.
    fn emit_memo_store(&self, b: &mut Bytes, result: u32) {
        b.set(result);
        self.memo_entry(b);
        b.get(0);
        b.store(0);
        self.memo_entry(b);
        b.get(result);
        b.store(8);
        self.memo_entry(b);
        b.bytes(&[0x23, self.memo_generation]);
        b.store(16);
        b.get(result);
    }

    /// `labels` holds the enclosing Wasm labels, innermost last. `if` adds an unnamed one.
    #[allow(clippy::too_many_arguments)]
    fn emit_region(
        &mut self,
        b: &mut Bytes,
        f: &IrFunction,
        blocks: &BTreeMap<BlockId, &IrBlock>,
        vreg_uses: &[u32],
        region: &WasmRegion,
        labels: &mut Vec<Option<BlockId>>,
        saved_heap: Option<u32>,
        shadow: &ShadowFrame,
    ) -> Result<(), String> {
        let depth_of = |labels: &[Option<BlockId>], target: BlockId| {
            labels
                .iter()
                .rev()
                .position(|label| *label == Some(target))
                .map(|depth| depth as u32)
                .ok_or_else(|| format!("no enclosing label for block {target:?}"))
        };
        match region {
            WasmRegion::Block(bid) => {
                let blk = blocks[bid];
                let (cache, _) = self.emit_block_body(b, f, blk, vreg_uses, None, shadow)?;
                match blk.term {
                    IrTerminator::Return(v) => {
                        self.emit_return_inst(b, f, v, &cache, saved_heap, shadow)?
                    }
                    IrTerminator::Trap(_) => b.byte(0x00),
                    IrTerminator::Jump(_) | IrTerminator::Branch { .. } => {}
                }
            }
            WasmRegion::Seq(items) => {
                for item in items {
                    self.emit_region(b, f, blocks, vreg_uses, item, labels, saved_heap, shadow)?;
                }
            }
            WasmRegion::If {
                head,
                then_r,
                else_r,
            } => {
                self.emit_block_and_condition(b, f, blocks[head], vreg_uses, true, shadow)?;
                b.bytes(&[0x04, EMPTY]); // if
                labels.push(None);
                self.emit_region(b, f, blocks, vreg_uses, then_r, labels, saved_heap, shadow)?;
                b.byte(0x05); // else
                self.emit_region(b, f, blocks, vreg_uses, else_r, labels, saved_heap, shadow)?;
                labels.pop();
                b.byte(END);
            }
            WasmRegion::BranchTo {
                head,
                on_true,
                target,
            } => {
                self.emit_block_and_condition(b, f, blocks[head], vreg_uses, *on_true, shadow)?;
                b.indexed(0x0d, depth_of(labels, *target)?); // br_if
            }
            WasmRegion::Jump(target) => b.indexed(0x0c, depth_of(labels, *target)?),
            WasmRegion::Loop {
                header: label,
                body,
            }
            | WasmRegion::Scope {
                follow: label,
                body,
            } => {
                let is_loop = matches!(region, WasmRegion::Loop { .. });
                b.bytes(&[if is_loop { 0x03 } else { 0x02 }, EMPTY]);
                labels.push(Some(*label));
                self.emit_region(b, f, blocks, vreg_uses, body, labels, saved_heap, shadow)?;
                labels.pop();
                b.byte(END);
            }
        }
        Ok(())
    }

    /// Emits the block, then an i32 that is nonzero when its branch goes the `on_true` way.
    fn emit_block_and_condition(
        &mut self,
        b: &mut Bytes,
        f: &IrFunction,
        block: &IrBlock,
        vreg_uses: &[u32],
        on_true: bool,
        shadow: &ShadowFrame,
    ) -> Result<(), String> {
        let IrTerminator::Branch { cond, .. } = block.term else {
            return Err("structured condition without a branch".into());
        };
        let (cache, fused) = self.emit_block_body(b, f, block, vreg_uses, Some(cond), shadow)?;
        self.emit_cond_i32(b, f, cond, !on_true, &cache, fused);
        Ok(())
    }

    fn function(&mut self, f: &IrFunction) -> Result<Bytes, String> {
        if f.blocks.is_empty() || f.params.len() != f.param_vregs.len() {
            return Err(format!("invalid body or parameters for {}", f.name));
        }
        let reclaim = self.has_heap && can_reclaim_arena(f);
        let vreg_uses = count_vreg_uses(f);
        let base = f.params.len() as u32;
        let scratch = base + (f.vreg_types.len() + f.slots.len()) as u32;
        let c_local = u32::from(
            f.blocks
                .iter()
                .flat_map(|b| &b.insts)
                .any(|i| matches!(i, IrInst::CCall { .. })),
        );
        let extra_local = scratch + 1 + c_local;
        let saved_heap = reclaim.then_some(extra_local);
        let shadow = ShadowFrame::build(f, self.has_heap && !reclaim, extra_local);
        let needs_extra = reclaim || shadow.saved_sp_local.is_some();
        let i64_locals =
            (f.vreg_types.len() + f.slots.len() + 1 + usize::from(needs_extra)) as u32 + c_local;

        // Fast path: emit native structured Wasm control flow (zero br_table overhead!).
        if let Some(region) = try_structure_function(f) {
            let mut b = Bytes::default();
            b.locals(i64_locals, false);
            if self.memo_bodies.contains_key(&f.id) {
                self.emit_memo_lookup(&mut b);
            }
            shadow.emit_prologue(&mut b, self.shadow_base);
            for (i, v) in f.param_vregs.iter().enumerate() {
                b.get(i as u32);
                b.set(base + v.0);
                shadow.mirror_vreg(&mut b, *v, base + v.0);
            }
            if let Some(sh) = saved_heap {
                b.bytes(&[0x23, 0]); // global.get 0
                b.set(sh);
                b.bytes(&[0x23, 5]); // global.get 5 (arena_depth)
                b.int(1);
                b.byte(ADD);
                b.bytes(&[0x24, 5]); // global.set 5
            }
            let blocks: BTreeMap<BlockId, &IrBlock> =
                f.blocks.iter().map(|blk| (blk.id, blk)).collect();
            self.emit_region(
                &mut b,
                f,
                &blocks,
                &vreg_uses,
                &region,
                &mut Vec::new(),
                saved_heap,
                &shadow,
            )?;
            if f.return_type != IrType::Void {
                b.byte(0x00); // unreachable tail for Wasm validator when all paths returned
            }
            b.byte(END);
            return Ok(b);
        }

        // General fallback for irreducible CFGs: br_table state-machine dispatch.
        let mut b = Bytes::default();
        let bb = base + i64_locals;
        b.locals(i64_locals, true);
        if self.memo_bodies.contains_key(&f.id) {
            self.emit_memo_lookup(&mut b);
        }
        shadow.emit_prologue(&mut b, self.shadow_base);
        for (i, v) in f.param_vregs.iter().enumerate() {
            b.get(i as u32);
            b.set(base + v.0);
            shadow.mirror_vreg(&mut b, *v, base + v.0);
        }
        if let Some(sh) = saved_heap {
            b.bytes(&[0x23, 0]);
            b.set(sh);
            b.bytes(&[0x23, 5]);
            b.int(1);
            b.byte(ADD);
            b.bytes(&[0x24, 5]);
        }

        // Each nested block ends immediately before its case. Branching out of
        // the remaining cases reaches the loop with the new dispatch index.
        let mut indices = BTreeMap::new();
        b.bytes(&[0x03, EMPTY, 0x02, EMPTY]); // loop, invalid-index block
        for (i, block) in f.blocks.iter().enumerate() {
            if indices.insert(block.id, i as u32).is_some() {
                return Err("duplicate block".into());
            }
            b.bytes(&[0x02, EMPTY]);
        }
        let index = |id| {
            indices
                .get(&id)
                .copied()
                .ok_or_else(|| format!("unknown block {id:?}"))
        };
        let count = f.blocks.len() as u32;
        b.get(bb);
        b.indexed(0x0e, count);
        for depth in 0..=count {
            b.uint(depth);
        }
        for (i, block) in f.blocks.iter().enumerate() {
            b.byte(END);
            let (cache, fused) = if let IrTerminator::Branch { cond, .. } = block.term {
                self.emit_block_body(&mut b, f, block, &vreg_uses, Some(cond), &shadow)?
            } else {
                self.emit_block_body(&mut b, f, block, &vreg_uses, None, &shadow)?
            };
            match block.term {
                IrTerminator::Jump(id) => b.i32(index(id)?),
                IrTerminator::Branch {
                    cond,
                    then_bb,
                    else_bb,
                } => {
                    b.i32(index(then_bb)?);
                    b.i32(index(else_bb)?);
                    self.emit_cond_i32(&mut b, f, cond, false, &cache, fused);
                    b.byte(0x1b); // select
                }
                IrTerminator::Return(v) => {
                    self.emit_return_inst(&mut b, f, v, &cache, saved_heap, &shadow)?;
                    continue;
                }
                IrTerminator::Trap(_) => {
                    b.byte(0x00);
                    continue;
                }
            }
            b.set(bb);
            b.indexed(0x0c, count - i as u32);
        }
        b.bytes(&[END, 0x00, END, 0x00, END]);
        Ok(b)
    }

    fn instruction_cached(
        &mut self,
        b: &mut Bytes,
        f: &IrFunction,
        inst: &IrInst,
        cache: &InlineCache,
        shadow: &ShadowFrame,
    ) -> Result<(), String> {
        let base = f.params.len() as u32;
        let slots = base + f.vreg_types.len() as u32;
        let scratch = slots + f.slots.len() as u32;
        let hb = &self.helpers;
        let get_op = |b: &mut Bytes, v: VReg| {
            self.emit_vreg_operand(b, base, slots, v, cache);
        };
        let fill = |b: &mut Bytes, fields: &[VReg]| {
            for (i, &v) in fields.iter().enumerate() {
                b.addr(scratch);
                get_op(b, v);
                b.store(8 * i as u32);
            }
        };
        // Pushes the i32 address of `list.data[idx]`.
        let element = |b: &mut Bytes, list: VReg, idx: VReg| {
            get_op(b, list);
            b.byte(WRAP);
            b.load(16);
            get_op(b, idx);
            b.int(3);
            b.bytes(&[SHL, ADD, WRAP]);
        };
        let record = |b: &mut Bytes, fields: &[VReg]| {
            b.int(8 * fields.len() as i64);
            b.call_helper(hb, Helper::Alloc);
            b.tee(scratch);
            fill(b, fields);
        };
        match *inst {
            IrInst::ConstInt { value, .. } => b.int(value),
            IrInst::ConstBool { value, .. } => b.int(value as i64),
            IrInst::ConstStr { str_id, .. } => {
                b.int(*self.strings.get(&str_id).ok_or("unknown string")?)
            }
            IrInst::Copy { src, .. }
            | IrInst::BitcastFloatToInt { src, .. }
            | IrInst::BitcastIntToFloat { src, .. } => get_op(b, src),
            IrInst::LoadSlot { slot, .. } => b.get(slots + slot.0),
            IrInst::StoreSlot { slot, val } => {
                get_op(b, val);
                b.set(slots + slot.0);
                shadow.mirror_slot(b, slot, slots + slot.0);
            }
            IrInst::BinOp { op, lhs, rhs, .. } => {
                let ty = *f.vreg_types.get(lhs.0 as usize).ok_or("unknown operand")?;
                if ty == IrType::Float {
                    let opcode = float_opcode(op)
                        .ok_or_else(|| format!("Wasm: '{}' is undefined on Float", op.as_str()))?;
                    get_op(b, lhs);
                    b.byte(F64_FROM_BITS);
                    get_op(b, rhs);
                    b.bytes(&[F64_FROM_BITS, opcode]);
                    let is_comparison = cmp_opcode(op, false).is_some();
                    b.byte(if is_comparison { EXTEND } else { F64_TO_BITS });
                } else {
                    get_op(b, lhs);
                    get_op(b, rhs);
                    b.binary(op, ty, hb);
                }
            }
            IrInst::UnaryOp { op, src, .. } => match op {
                IrUnaryOp::Neg if is_float(f, src) => {
                    get_op(b, src);
                    b.int(i64::MIN);
                    b.byte(0x85); // i64.xor flips only the sign bit
                }
                IrUnaryOp::Neg => {
                    b.int(0);
                    get_op(b, src);
                    b.byte(SUB);
                }
                IrUnaryOp::Not => {
                    get_op(b, src);
                    b.bytes(&[0x50, EXTEND]);
                }
            },
            IrInst::Clamp { val, low, high, .. } => {
                get_op(b, val);
                b.set(scratch);
                let mut materialize = |v: VReg| -> u32 {
                    if let Some(&s) = cache.slots.get(&v) {
                        slots + s.0
                    } else if !cache.consts.contains_key(&v) {
                        base + v.0
                    } else {
                        get_op(b, v);
                        b.set(base + v.0);
                        base + v.0
                    }
                };
                let vl = materialize(val);
                let ll = materialize(low);
                let hl = materialize(high);
                b.clamp(vl, ll, hl, scratch, is_float(f, val));
            }
            IrInst::PercentRound {
                val,
                rate,
                subtract,
                ..
            } => {
                get_op(b, val);
                get_op(b, rate);
                b.int(if subtract { -1 } else { 1 });
                b.call_helper(hb, Helper::Percent);
            }
            IrInst::AssertNonZero { val, .. } => {
                get_op(b, val);
                b.byte(0x50);
                b.trap_if();
            }
            IrInst::AssertInBounds { list, idx, .. } => {
                get_op(b, idx);
                get_op(b, list);
                b.byte(WRAP);
                b.load(0);
                b.byte(0x5a); // i64.ge_u
                b.trap_if();
            }
            IrInst::IntToStr { val, .. } => {
                get_op(b, val);
                b.call_helper(hb, Helper::IntToStr);
            }
            IrInst::BoolToStr { val, .. } => {
                let (yes, no) = self.booleans.ok_or("missing Boolean literals")?;
                b.int(yes);
                b.int(no);
                get_op(b, val);
                b.byte(WRAP);
                b.byte(0x1b);
            }
            IrInst::StrConcat { lhs, rhs, .. } => {
                get_op(b, lhs);
                get_op(b, rhs);
                b.call_helper(hb, Helper::Concat);
            }
            IrInst::StrContains {
                haystack, needle, ..
            } => {
                get_op(b, haystack);
                get_op(b, needle);
                b.call_helper(hb, Helper::StrContains);
            }
            IrInst::Print { val } if cache.number_prints.contains_key(&val) => {
                let (helper, number) = cache.number_prints[&val].clone();
                get_op(b, number);
                b.call_helper(hb, helper);
            }
            IrInst::Print { val } => {
                let imp = self
                    .imports
                    .print_str
                    .ok_or("missing env.print_str import")?;
                get_op(b, val);
                b.tee(scratch);
                b.int(8);
                b.bytes(&[ADD, WRAP]);
                b.field(scratch, 0);
                b.byte(WRAP);
                b.indexed(0x10, imp);
            }
            IrInst::FileRead { dst, path } => {
                let imp = self
                    .imports
                    .read_file
                    .ok_or("missing env.read_file import")?;
                // Allocate [len: i64, bytes[65536]] and root it via dst before calling host.
                b.int(8 + 65536);
                b.call_helper(hb, Helper::Alloc);
                b.set(base + dst.0);
                shadow.mirror_vreg(b, dst, base + dst.0);
                get_op(b, path);
                b.tee(scratch);
                b.int(8);
                b.bytes(&[ADD, WRAP]); // path_ptr: i32
                b.field(scratch, 0);
                b.byte(WRAP); // path_len: i32
                b.get(base + dst.0);
                b.int(8);
                b.bytes(&[ADD, WRAP]); // buf_ptr: i32
                b.i32(65536); // buf_cap: i32
                b.indexed(0x10, imp); // returns i32 bytes read (negative => 0)
                b.byte(0xac); // i64.extend_i32_s
                b.tee(scratch);
                b.int(0);
                b.bytes(&[0x53, 0x04, EMPTY]); // if n < 0 { scratch = 0 }
                b.int(0);
                b.set(scratch);
                b.byte(END);
                b.get(scratch);
                b.int(65536);
                b.bytes(&[0x55, 0x04, EMPTY]); // if n > 65536 { scratch = 65536 }
                b.int(65536);
                b.set(scratch);
                b.byte(END);
                b.addr(base + dst.0);
                b.get(scratch);
                b.store(0);
                return Ok(());
            }
            IrInst::FileWrite { path, content } => {
                let imp = self
                    .imports
                    .write_file
                    .ok_or("missing env.write_file import")?;
                get_op(b, path);
                b.tee(scratch);
                b.int(8);
                b.bytes(&[ADD, WRAP]);
                b.field(scratch, 0);
                b.byte(WRAP);
                get_op(b, content);
                b.tee(scratch);
                b.int(8);
                b.bytes(&[ADD, WRAP]);
                b.field(scratch, 0);
                b.byte(WRAP);
                b.indexed(0x10, imp);
            }
            IrInst::ClockMs { .. } => {
                let imp = self.imports.clock_ms.ok_or("missing env.clock_ms import")?;
                b.indexed(0x10, imp);
            }
            IrInst::TcpServeHttpOnce { port, body, .. } => {
                let imp = self
                    .imports
                    .serve_http
                    .ok_or("missing env.serve_http_once import")?;
                get_op(b, port);
                get_op(b, body);
                b.tee(scratch);
                b.int(8);
                b.bytes(&[ADD, WRAP]);
                b.field(scratch, 0);
                b.byte(WRAP);
                b.indexed(0x10, imp);
            }
            IrInst::AllocRecord { ref fields, .. } => record(b, fields),
            IrInst::LoadField { ptr, field_idx, .. } => {
                get_op(b, ptr);
                b.byte(WRAP);
                b.load(field_idx * 8);
            }
            IrInst::ListNew { ref elems, .. } => {
                b.int(elems.len() as i64);
                b.call_helper(hb, Helper::ListNew);
                b.tee(scratch);
                b.field(scratch, 16);
                b.set(scratch);
                fill(b, elems);
            }
            IrInst::ListLen { list, .. } => {
                get_op(b, list);
                b.byte(WRAP);
                b.load(0);
            }
            IrInst::ListAppend { list, val } => {
                get_op(b, list);
                b.byte(WRAP);
                b.load(0);
                b.tee(scratch);
                get_op(b, list);
                b.byte(WRAP);
                b.load(8);
                b.bytes(&[0x53, 0x04, EMPTY]); // if length < capacity
                get_op(b, list);
                b.byte(WRAP);
                b.load(16);
                b.get(scratch);
                b.int(3);
                b.bytes(&[0x86, ADD, WRAP]); // data + (length << 3)
                get_op(b, val);
                b.store(0);
                get_op(b, list);
                b.byte(WRAP);
                b.get(scratch);
                b.int(1);
                b.byte(ADD);
                b.store(0);
                b.byte(0x05); // else grow
                get_op(b, list);
                get_op(b, val);
                b.call_helper(hb, Helper::ListAppend);
                b.byte(END);
            }
            IrInst::ListGetOrDefault {
                list, idx, default, ..
            } => {
                get_op(b, list);
                get_op(b, idx);
                get_op(b, default);
                b.call_helper(hb, Helper::ListGet);
            }
            IrInst::ListTake { list, count, .. } => {
                get_op(b, list);
                get_op(b, count);
                b.call_helper(hb, Helper::ListTake);
            }
            IrInst::AllocCap { dst, ref methods } => {
                b.int(methods.len() as i64 * 16);
                b.call_helper(hb, Helper::Alloc);
                b.set(base + dst.0);
                shadow.mirror_vreg(b, dst, base + dst.0);
                for (i, (func, fields)) in methods.iter().enumerate() {
                    b.addr(base + dst.0);
                    b.int(self.table[func] as i64);
                    b.store(i as u32 * 16);
                    b.addr(base + dst.0);
                    record(b, fields);
                    b.store(i as u32 * 16 + 8);
                }
                return Ok(());
            }
            IrInst::Call {
                dst,
                func,
                ref args,
            } => {
                let &(wrapper, result) = self.functions.get(&func).ok_or("unknown call target")?;
                let index = match self.memo_bodies.get(&func) {
                    Some(&memo_body) if func == f.id => memo_body,
                    _ => wrapper,
                };
                for &v in args {
                    get_op(b, v);
                }
                b.indexed(0x10, index);
                if result && dst.is_none() {
                    b.byte(0x1a);
                }
            }
            IrInst::CallCap {
                dst,
                cap,
                method_idx,
                ref args,
            } => {
                get_op(b, cap);
                b.set(scratch);
                b.field(scratch, method_idx * 16 + 8);
                for &v in args {
                    get_op(b, v);
                }
                b.field(scratch, method_idx * 16);
                b.byte(WRAP);
                b.indexed(0x11, self.types.intern(args.len() + 1, dst.is_some()));
                b.byte(0);
            }
            IrInst::CCall {
                ref library,
                ref symbol,
                ref arg_types,
                ret_type,
                ref args,
                dst,
                ref c_arg_types,
                ref c_ret_type,
                variadic_fixed,
            } => {
                let mut params = resolve_c_arg_types(arg_types, c_arg_types);
                let tail = params.split_off(variadic_fixed.unwrap_or(args.len()));
                let key = (
                    library.clone(),
                    symbol.clone(),
                    params,
                    resolve_c_ret_type(ret_type, c_ret_type.as_ref()),
                    variadic_fixed.is_some(),
                );
                let needs_buffers = allocates(inst);
                if needs_buffers {
                    // A loop may allocate exclusively inside C calls. Collect before
                    // building the first unrooted C buffer when the heap is full.
                    b.bytes(&[0x23, 5, 0x50, 0x23, 0, 0x23, 3, 0x59, 0x71, 0x04, EMPTY]);
                    b.call_helper(hb, Helper::GcCollect);
                    b.bytes(&[0x23, 0]);
                    b.int(GC_INITIAL_THRESHOLD);
                    b.bytes(&[ADD, 0x24, 3, END]);
                    b.defer_gc();
                }
                if let C::Struct(fields) = &key.3 {
                    b.int(c_struct_layout(fields, 4).size as i64);
                    b.call_helper(hb, Helper::Alloc);
                    b.tee(scratch);
                    b.byte(WRAP);
                    b.addr(scratch);
                }
                for (&v, ty) in args.iter().zip(&key.2) {
                    get_op(b, v);
                    b.emit_c_value(hb, ty, scratch, false);
                }
                if let Some(fixed) = variadic_fixed {
                    let layout = c_struct_layout(&tail, 4);
                    if layout.size == 0 {
                        b.i32(0);
                    } else {
                        let buffer = scratch + 1;
                        b.int(layout.size as i64);
                        b.call_helper(hb, Helper::Alloc);
                        b.set(buffer);
                        for ((&v, ty), offset) in
                            args[fixed..].iter().zip(&tail).zip(layout.offsets)
                        {
                            if let C::Struct(fields) = ty {
                                if ty.size_align(4).0 != 0 {
                                    get_op(b, v);
                                    b.set(scratch);
                                    b.c_fields(hb, fields, scratch, offset as u32, true);
                                }
                                continue;
                            }
                            b.addr(buffer);
                            get_op(b, v);
                            match ty {
                                C::Int | C::Float => b.store(offset as u32),
                                _ => {
                                    b.emit_c_value(hb, ty, scratch, false);
                                    b.bytes(&[0x36, 2]);
                                    b.uint(offset as u32);
                                }
                            }
                        }
                        b.addr(buffer);
                    }
                }
                b.indexed(0x10, self.foreign[&key]);
                b.read_c_value(hb, &key.3, scratch, false);
                if needs_buffers {
                    b.restore_gc(scratch);
                }
                if dst.is_none() {
                    b.byte(0x1a);
                }
            }
            IrInst::CCallbackPtr {
                func,
                ref param_types,
                ref ret_type,
                ..
            } => {
                let key = (func, param_types.clone(), ret_type.clone());
                let index = self
                    .callbacks
                    .iter()
                    .position(|k| k == &key)
                    .ok_or("unknown callback")?;
                b.int(index as i64 + 1);
            }
            IrInst::HostStdCall {
                ref module,
                ref func,
                ref arg_kinds,
                ret_kind,
                ref args,
                dst,
            } => {
                if args.len() != arg_kinds.len() || args.len() > 255 {
                    return Err("invalid host argument count".into());
                }
                let header = host_header(module, func, ret_kind, args.len() as u8);
                b.int((header.len() + args.len()) as i64);
                b.bytes(&SET_CURSOR);
                for (&v, &kind) in args.iter().zip(arg_kinds) {
                    get_op(b, v);
                    b.call_helper(hb, Helper::Wire(WireMode::Size, kind));
                }
                b.bytes(&GET_CURSOR);
                b.call_helper(hb, Helper::Alloc);
                b.tee(scratch);
                b.bytes(&SET_CURSOR);
                b.defer_gc();
                let mut words = header.chunks_exact(8);
                for (i, word) in words.by_ref().enumerate() {
                    b.addr(scratch);
                    b.int(i64::from_le_bytes(word.try_into().unwrap()));
                    b.store(i as u32 * 8);
                }
                b.advance_cursor((header.len() / 8 * 8) as i64);
                for &byte in words.remainder() {
                    b.wire_byte(byte);
                }
                for (&v, &kind) in args.iter().zip(arg_kinds) {
                    b.wire_byte(kind as u8);
                    get_op(b, v);
                    b.call_helper(hb, Helper::Wire(WireMode::Write, kind));
                }
                b.addr(scratch);
                b.bytes(&GET_CURSOR);
                b.get(scratch);
                b.bytes(&[SUB, WRAP]);
                b.indexed(0x10, self.bridge.unwrap());
                b.byte(EXTEND);
                b.bytes(&SET_CURSOR);
                b.bytes(&GET_CURSOR);
                b.bytes(&[WRAP, 0x2d, 0, 0]);
                b.trap_if();
                b.advance_cursor(1);
                b.call_helper(hb, Helper::Wire(WireMode::Read, ret_kind));
                b.restore_gc(scratch);
                if dst.is_none() {
                    b.byte(0x1a);
                }
            }
            IrInst::ConstFloat { bits, .. } => b.int(bits as i64),
            IrInst::Select {
                cond,
                then_val,
                else_val,
                ..
            } => {
                get_op(b, then_val);
                get_op(b, else_val);
                let fused = cache.comparisons.get(&cond).copied();
                self.emit_cond_i32(b, f, cond, false, cache, fused);
                b.byte(SELECT);
            }
            IrInst::FloatToStr { val, .. } => {
                get_op(b, val);
                b.call_helper(hb, Helper::FloatToStr);
            }
            IrInst::ListSum {
                list,
                is_float,
                associative,
                ..
            } => {
                get_op(b, list);
                b.call_helper(
                    hb,
                    match (is_float, associative) {
                        (false, _) => Helper::ListSumInt,
                        (true, false) => Helper::ListSumFloat,
                        (true, true) => Helper::ListSumFloatFast,
                    },
                );
            }
            IrInst::ListGet { list, idx, .. } => {
                element(b, list, idx);
                b.load(0);
            }
            IrInst::ListSet { list, idx, val } => {
                element(b, list, idx);
                get_op(b, val);
                b.store(0);
            }
            IrInst::ListDot {
                lhs,
                rhs,
                len,
                is_float,
                associative,
                ..
            } => {
                for operand in [lhs, rhs, len] {
                    get_op(b, operand);
                }
                b.call_helper(
                    hb,
                    match (is_float, associative) {
                        (false, _) => Helper::ListDot(Number::Int),
                        (true, false) => Helper::ListDotStrict,
                        (true, true) => Helper::ListDot(Number::Float),
                    },
                );
            }
            IrInst::ListWeightedSum { ref terms, len, .. } => {
                let mut weights: BTreeMap<VReg, i64> = BTreeMap::new();
                for &(list, weight) in terms {
                    let total = weights.entry(list).or_default();
                    *total = total.wrapping_add(weight);
                }
                let list_len = |b: &mut Bytes, list: VReg| {
                    get_op(b, list);
                    b.byte(WRAP);
                    b.load(0);
                };
                // Every list limits the length, also one whose weights cancel out.
                get_op(b, len);
                b.set(scratch);
                for &list in weights.keys() {
                    b.get(scratch);
                    list_len(b, list);
                    b.get(scratch);
                    list_len(b, list);
                    b.bytes(&[0x53, SELECT]); // min(scratch, length)
                    b.set(scratch);
                }
                weights.retain(|_, weight| *weight != 0);
                if weights.is_empty() {
                    b.int(0);
                }
                for (i, (&list, &weight)) in weights.iter().enumerate() {
                    get_op(b, list);
                    b.get(scratch);
                    b.call_helper(hb, Helper::ListSumPrefixInt);
                    if weight != 1 {
                        b.int(weight);
                        b.byte(MUL);
                    }
                    if i > 0 {
                        b.byte(ADD);
                    }
                }
            }
            IrInst::MatMulSum {
                a,
                b: rhs,
                rows,
                inner,
                cols,
                ..
            } => {
                for operand in [a, rhs, rows, inner, cols] {
                    get_op(b, operand);
                }
                b.call_helper(hb, Helper::MatMulSum);
            }
            IrInst::SimdFloatBatch {
                chains,
                steps,
                ref inputs,
                num_regs,
                ref init_ops,
                ref body_ops,
                result_reg,
                ..
            } => {
                let kernel =
                    FloatKernel::new(inputs.len(), num_regs, init_ops, body_ops, result_reg)?;
                for &operand in [chains, steps].iter().chain(inputs) {
                    get_op(b, operand);
                }
                b.call_helper(hb, Helper::SimdFloatBatch(kernel));
            }
            IrInst::CoupledModSum {
                modulus,
                steps,
                ref lanes,
                ..
            } => {
                let kernel = CoupledKernel::new(modulus, lanes)?;
                get_op(b, steps);
                for lane in lanes {
                    get_op(b, lane.init);
                }
                b.call_helper(
                    hb,
                    match kernel.transition() {
                        Some(step) => Helper::CoupledModSum(kernel, step),
                        None => Helper::CoupledModSteps(kernel),
                    },
                );
            }
            IrInst::MapNew { .. } => b.call_helper(hb, Helper::MapNew),
            IrInst::MapSet {
                map,
                key,
                val,
                key_is_str,
            } => {
                for operand in [map, key, val] {
                    get_op(b, operand);
                }
                b.call_helper(hb, Helper::MapSet { key_is_str });
            }
            IrInst::MapGetOrDefault {
                map,
                key,
                default,
                key_is_str,
                ..
            } => {
                get_op(b, map);
                get_op(b, key);
                b.call_helper(hb, Helper::MapFind { key_is_str });
                b.tee(scratch);
                b.int(0);
                b.bytes(&[0x59, 0x04, I64]); // found
                b.field(scratch, 8);
                b.byte(0x05);
                get_op(b, default);
                b.byte(END);
            }
            IrInst::MapHas {
                map,
                key,
                key_is_str,
                ..
            } => {
                get_op(b, map);
                get_op(b, key);
                b.call_helper(hb, Helper::MapFind { key_is_str });
                b.int(0);
                b.bytes(&[0x59, EXTEND]);
            }
            IrInst::MapRemove {
                map,
                key,
                key_is_str,
            } => {
                get_op(b, map);
                get_op(b, key);
                b.call_helper(hb, Helper::MapRemove { key_is_str });
            }
            IrInst::MapLen { map, .. } => {
                get_op(b, map);
                b.byte(WRAP);
                b.load(MAP_LEN);
            }
            IrInst::ModLinearSum {
                init,
                mul,
                add,
                modulus,
                steps,
                ..
            } => {
                get_op(b, init);
                get_op(b, steps);
                let recurrence = Recurrence { mul, add, modulus };
                b.call_helper(hb, Helper::ModLinearSum(recurrence));
            }
            IrInst::CMemRead { ptr, width, .. } => {
                get_op(b, ptr);
                b.byte(WRAP);
                b.bytes(&[
                    match width {
                        CMemWidth::I64 | CMemWidth::F64 => 0x29,
                        CMemWidth::U8 => 0x31,
                    },
                    0,
                    0,
                ]);
            }
            IrInst::CMemWrite { ptr, val, width } => {
                get_op(b, ptr);
                b.byte(WRAP);
                get_op(b, val);
                b.bytes(&[
                    match width {
                        CMemWidth::I64 | CMemWidth::F64 => 0x37,
                        CMemWidth::U8 => 0x3c,
                    },
                    0,
                    0,
                ]);
            }
            IrInst::CReadCStr { ptr, .. } => {
                get_op(b, ptr);
                b.bytes(&[WRAP, EXTEND]);
                b.call_helper(hb, Helper::FromCstr);
            }
            IrInst::Nop => {}
        }
        if let Some(dst) = inst.dst() {
            b.set(base + dst.0);
            shadow.mirror_vreg(b, dst, base + dst.0);
        }
        Ok(())
    }
}

impl Bytes {
    fn binary(&mut self, op: IrBinOp, ty: IrType, hb: &HelperTable) {
        use IrBinOp::*;
        if ty == IrType::Str && matches!(op, Eq | Neq) {
            self.call_helper(hb, Helper::StrEq);
            if op == Neq {
                self.bytes(&[0x50, EXTEND]);
            }
            return;
        }
        let opcode = match op {
            Add => ADD,
            Sub => SUB,
            Mul => MUL,
            Div => DIV,
            Mod => REM,
            And => 0x83,
            Or => 0x84,
            Eq => 0x51,
            Neq => 0x52,
            Lt => 0x53,
            Gt => 0x55,
            Lte => 0x57,
            Gte => 0x59,
        };
        self.byte(opcode);
        if matches!(op, Eq | Neq | Lt | Gt | Lte | Gte) {
            self.byte(EXTEND);
        }
    }

    fn clamp(&mut self, val: u32, low: u32, high: u32, temp: u32, float: bool) {
        self.get(val);
        self.get(low);
        self.compare_locals(val, low, 0x55, F64_GT, float);
        self.byte(SELECT); // max(val, low)
        self.tee(temp);
        self.get(high);
        self.compare_locals(temp, high, 0x53, F64_LT, float);
        self.byte(SELECT); // min(temp, high)
    }

    fn compare_locals(&mut self, lhs: u32, rhs: u32, int_op: u8, float_op: u8, float: bool) {
        if float {
            self.get_float(lhs);
            self.get_float(rhs);
            self.byte(float_op);
        } else {
            self.get(lhs);
            self.get(rhs);
            self.byte(int_op);
        }
    }

    /// Emits the body of `helper` and returns its arity and whether it has a result.
    fn runtime(&mut self, helper: Helper, module: &Module) -> Result<(usize, bool), String> {
        use Helper::*;
        let hb = &module.helpers;
        Ok(match helper {
            ToCstr | FromCstr => {
                self.c_string(hb, helper == ToCstr);
                (1, true)
            }
            Wire(mode, kind) => {
                self.wire(hb, mode, kind);
                (usize::from(mode != WireMode::Read), mode == WireMode::Read)
            }
            Alloc => {
                self.alloc(hb);
                (1, true)
            }
            Copy => {
                self.copy_bytes();
                (3, false)
            }
            IntToStr => {
                self.integer_string(hb);
                (1, true)
            }
            PrintInt => {
                let print_str = module
                    .imports
                    .print_str
                    .ok_or("missing env.print_str import")?;
                self.print_integer(module.print_buffer_end, print_str);
                (1, false)
            }
            Concat => {
                self.concat(hb);
                (2, true)
            }
            StrEq => {
                self.str_eq();
                (2, true)
            }
            StrContains => {
                self.str_contains();
                (2, true)
            }
            Percent => {
                self.percent();
                (3, true)
            }
            ListNew => {
                self.list_new(hb);
                (1, true)
            }
            ListAppend => {
                self.list_append(hb);
                (2, false)
            }
            ListGet => {
                self.list_get();
                (3, true)
            }
            ListTake => {
                self.list_take(hb);
                (2, true)
            }
            WriteFloat => {
                self.write_float();
                (2, true)
            }
            FloatToStr => {
                self.float_string(hb);
                (1, true)
            }
            PrintFloat => {
                let print_str = module
                    .imports
                    .print_str
                    .ok_or("missing env.print_str import")?;
                self.print_float(module.print_buffer_end, print_str, hb);
                (1, false)
            }
            ListSumInt => {
                self.list_sum_int();
                (1, true)
            }
            ListSumFloat => {
                self.list_sum_float();
                (1, true)
            }
            ListSumFloatFast => {
                self.list_sum_float_fast();
                (1, true)
            }
            ListSumPrefixInt => {
                self.list_sum_prefix_int();
                (2, true)
            }
            ListDot(number) => {
                self.list_dot(number);
                (3, true)
            }
            ListDotStrict => {
                self.list_dot_strict();
                (3, true)
            }
            MatMulSum => {
                self.mat_mul_sum(hb);
                (5, true)
            }
            MatMulRow => {
                self.mat_mul_row();
                (5, true)
            }
            SimdFloatBatch(kernel) => {
                self.float_batch(&kernel, hb);
                (2 + kernel.inputs as usize, true)
            }
            SimdFloatLanes(kernel, width) => {
                self.float_lanes(&kernel, width);
                (3 + kernel.inputs as usize, true)
            }
            CoupledModSum(kernel, step) => {
                self.coupled_sum(&kernel, &step, hb);
                (1 + kernel.variables.len(), true)
            }
            CoupledModSteps(kernel) => {
                self.coupled_steps(&kernel);
                (1 + kernel.variables.len(), true)
            }
            CoupledModChunk(kernel, step, steps) => {
                self.coupled_chunk(&kernel, &step, steps);
                (kernel.variables.len(), true)
            }
            MapNew => {
                self.map_new(hb);
                (0, true)
            }
            MapFind { key_is_str } => {
                self.map_find(key_is_str, hb);
                (2, true)
            }
            MapSet { key_is_str } => {
                self.map_set(key_is_str, hb);
                (3, false)
            }
            MapGrow { key_is_str } => {
                self.map_grow(key_is_str, hb);
                (1, false)
            }
            MapRemove { key_is_str } => {
                self.map_remove(key_is_str, hb);
                (2, false)
            }
            HashStr => {
                self.hash_str();
                (1, true)
            }
            ModLinearSum(recurrence) => {
                self.mod_linear_sum(recurrence, hb);
                (2, true)
            }
            ModLinearChunk(recurrence) => {
                self.mod_linear_chunk(recurrence);
                (2, true)
            }
            FreePop => {
                self.free_pop();
                (1, true)
            }
            GcMarkGray => {
                self.gc_mark_gray(module.heap_start);
                (1, true)
            }
            GcCollect => {
                self.gc_collect(hb, module.shadow_base);
                (0, false)
            }
        })
    }

    fn emit_grow_if_needed(&mut self, end_local: u32, delta_local: u32) {
        self.get(end_local);
        self.int(1 << 32);
        self.byte(0x56); // i64.gt_u
        self.trap_if();
        self.get(end_local);
        self.int(65535);
        self.byte(ADD);
        self.int(16);
        self.bytes(&[0x88, 0x3f, 0, EXTEND, SUB]); // ceil(end/page) - memory.size
        self.tee(delta_local);
        self.int(0);
        self.bytes(&[0x55, 0x04, EMPTY]);
        self.addr(delta_local);
        self.bytes(&[0x40, 0, 0x41, 0x7f, 0x46]); // memory.grow == -1
        self.trap_if();
        self.byte(END);
    }

    fn alloc(&mut self, hb: &HelperTable) {
        // Param 0: requested payload size.
        // Locals: 1 = req, 2 = ptr, 3 = new_end, 4 = delta_pages.
        self.locals(4, false);

        // Fast path: inside a scoped O(1) arena frame (global 5 > 0), bump heap_ptr directly.
        self.bytes(&[0x23, 5]); // global.get arena_depth
        self.int(0);
        self.bytes(&[0x55, 0x04, EMPTY]); // if arena_depth > 0
        self.bytes(&[0x23, 0]);
        self.tee(2);
        self.get(0);
        self.byte(ADD);
        self.int(7);
        self.byte(ADD);
        self.int(-8);
        self.byte(0x83);
        self.set(3);
        self.emit_grow_if_needed(3, 4);
        self.get(3);
        self.bytes(&[0x24, 0]); // global.set heap_ptr
        self.get(2);
        self.byte(0x0f); // return ptr
        self.byte(END);

        // GC-managed allocation path (arena_depth == 0):
        // Align req to 8 bytes with minimum 8 bytes.
        self.get(0);
        self.int(7);
        self.byte(ADD);
        self.int(-8);
        self.byte(0x83);
        self.tee(1);
        self.int(8);
        self.bytes(&[0x53, 0x04, EMPTY]); // if req < 8 { req = 8 }
        self.int(8);
        self.set(1);
        self.byte(END);

        // 1. Try free list first.
        self.get(1);
        self.call_helper(hb, Helper::FreePop);
        self.tee(2);
        self.int(0);
        self.bytes(&[0x52, 0x04, EMPTY]); // if ptr != 0 { return ptr }
        self.get(2);
        self.byte(0x0f);
        self.byte(END);

        // 2. If heap_ptr >= gc_limit, run mark-sweep GC and retry free list before growing.
        self.bytes(&[0x23, 0, 0x23, 3, 0x59, 0x04, EMPTY]); // if heap_ptr >= gc_limit
        self.call_helper(hb, Helper::GcCollect);
        self.get(1);
        self.call_helper(hb, Helper::FreePop);
        self.tee(2);
        self.int(0);
        self.bytes(&[0x52, 0x04, EMPTY]); // if ptr != 0 { return ptr }
        self.get(2);
        self.byte(0x0f);
        self.byte(END);
        // Live heap genuinely needs more room: raise gc_limit for amortized O(1) growth.
        self.bytes(&[0x23, 0]);
        self.int(GC_INITIAL_THRESHOLD);
        self.byte(ADD);
        self.bytes(&[0x24, 3]);
        self.byte(END);

        // 3. Bump allocate 16-byte header + req payload bytes and link onto alloc_head.
        self.bytes(&[0x23, 0]);
        self.tee(2);
        self.int(16);
        self.byte(ADD);
        self.get(1);
        self.byte(ADD);
        self.set(3);
        self.emit_grow_if_needed(3, 4);
        self.get(3);
        self.bytes(&[0x24, 0]); // global.set heap_ptr

        // [hdr + 0] = alloc_head
        self.addr(2);
        self.bytes(&[0x23, 2]);
        self.store(0);
        // [hdr + 8] = GC_MAGIC_LIVE | req
        self.addr(2);
        self.int(GC_MAGIC_LIVE);
        self.get(1);
        self.byte(0x84); // i64.or
        self.store(8);
        // alloc_head = hdr
        self.get(2);
        self.bytes(&[0x24, 2]);
        // Return payload pointer (hdr + 16).
        self.get(2);
        self.int(16);
        self.byte(ADD);
    }

    // Search free_head (global 4) for a block with cap in [req, req * 2 + 64].
    // Unlinks it, relinks onto alloc_head (global 2), returns payload ptr (hdr + 16) or 0.
    fn free_pop(&mut self) {
        // Param 0: req
        // Locals: 1 = prev, 2 = cur, 3 = cap, 4 = max_cap
        self.locals(4, false);
        self.get(0);
        self.int(2);
        self.byte(MUL);
        self.int(64);
        self.byte(ADD);
        self.set(4);
        self.int(0);
        self.set(1);
        self.bytes(&[0x23, 4]); // global.get free_head
        self.set(2);

        self.bytes(&[0x02, EMPTY, 0x03, EMPTY]); // block, loop
        self.get(2);
        self.bytes(&[0x50, 0x0d, 1]); // if cur == 0 { break }
        self.field(2, 8);
        self.int(GC_SIZE_MASK);
        self.byte(0x83); // i64.and
        self.tee(3);
        self.get(0);
        self.byte(0x59); // cap >= req
        self.get(3);
        self.get(4);
        self.byte(0x57); // cap <= max_cap
        self.bytes(&[0x71, 0x04, EMPTY]); // i32.and; if fits
        // Unlink cur from free_head.
        self.get(1);
        self.bytes(&[0x50, 0x04, EMPTY]); // if prev == 0
        self.field(2, 0);
        self.bytes(&[0x24, 4]); // free_head = cur.next
        self.byte(0x05);
        self.addr(1);
        self.field(2, 0);
        self.store(0); // prev.next = cur.next
        self.byte(END);
        // Mark live and push onto alloc_head.
        self.addr(2);
        self.int(GC_MAGIC_LIVE);
        self.get(3);
        self.byte(0x84);
        self.store(8);
        self.addr(2);
        self.bytes(&[0x23, 2]);
        self.store(0);
        self.get(2);
        self.bytes(&[0x24, 2]);
        self.get(2);
        self.int(16);
        self.byte(ADD);
        self.byte(0x0f); // return cur + 16
        self.byte(END);

        self.get(2);
        self.set(1);
        self.field(2, 0);
        self.set(2);
        self.bytes(&[0x0c, 0, END, END]);
        self.int(0);
    }

    // If candidate is a payload pointer of a LIVE block on alloc_head, mark it GRAY and return 1.
    fn gc_mark_gray(&mut self, heap_start: i64) {
        // Param 0: candidate
        // Locals: 1 = hdr, 2 = meta, 3 = cur
        self.locals(3, false);
        // Fast reject non-pointers before ever reading memory or walking alloc_head.
        self.get(0);
        self.int(heap_start + 16);
        self.bytes(&[0x53, 0x04, EMPTY]); // candidate < heap_start + 16
        self.int(0);
        self.bytes(&[0x0f, END]);
        self.get(0);
        self.bytes(&[0x23, 0, 0x59, 0x04, EMPTY]); // candidate >= heap_ptr
        self.int(0);
        self.bytes(&[0x0f, END]);
        self.get(0);
        self.int(7);
        self.byte(0x83);
        self.int(0);
        self.bytes(&[0x52, 0x04, EMPTY]); // (candidate & 7) != 0
        self.int(0);
        self.bytes(&[0x0f, END]);

        self.get(0);
        self.int(16);
        self.byte(SUB);
        self.set(1);
        self.field(1, 8);
        self.tee(2);
        self.int(GC_MAGIC_MASK);
        self.byte(0x83);
        self.int(GC_MAGIC_LIVE);
        self.bytes(&[0x52, 0x04, EMPTY]); // header magic != LIVE
        self.int(0);
        self.bytes(&[0x0f, END]);

        // Confirm hdr is genuinely a node in alloc_head (prevents any false-positive corruption).
        self.bytes(&[0x23, 2]);
        self.set(3);
        self.bytes(&[0x02, EMPTY, 0x03, EMPTY]);
        self.get(3);
        self.bytes(&[0x50, 0x0d, 1]); // cur == 0 => not found
        self.get(3);
        self.get(1);
        self.bytes(&[0x51, 0x04, EMPTY]); // cur == hdr => found!
        self.addr(1);
        self.int(GC_MAGIC_GRAY);
        self.get(2);
        self.int(GC_SIZE_MASK);
        self.byte(0x83);
        self.byte(0x84);
        self.store(8);
        self.int(1);
        self.byte(0x0f);
        self.byte(END);
        self.field(3, 0);
        self.set(3);
        self.bytes(&[0x0c, 0, END, END]);
        self.int(0);
    }

    // Precise-root mark-sweep collector over shadow stack + alloc_head.
    fn gc_collect(&mut self, hb: &HelperTable, shadow_base: i64) {
        // Locals: 0 = cursor, 1 = changed, 2 = meta, 3 = off/next, 4 = cap/new_live
        self.locals(5, false);

        // 1. Seed GRAY set from shadow stack [shadow_base .. shadow_sp).
        self.int(shadow_base);
        self.set(0);
        self.bytes(&[0x02, EMPTY, 0x03, EMPTY]);
        self.get(0);
        self.bytes(&[0x23, 1, 0x59, 0x0d, 1]); // if cursor >= shadow_sp { break }
        self.field(0, 0);
        self.call_helper(hb, Helper::GcMarkGray);
        self.byte(0x1a); // drop
        self.increment(0, 8);
        self.bytes(&[0x0c, 0, END, END]);

        // 2. Fixpoint mark loop: expand GRAY blocks to BLACK and gray their referenced children.
        self.int(1);
        self.set(1);
        self.bytes(&[0x02, EMPTY, 0x03, EMPTY]);
        self.get(1);
        self.bytes(&[0x50, 0x0d, 1]); // while changed != 0
        self.int(0);
        self.set(1);
        self.bytes(&[0x23, 2]); // cursor = alloc_head
        self.set(0);
        self.bytes(&[0x02, EMPTY, 0x03, EMPTY]);
        self.get(0);
        self.bytes(&[0x50, 0x0d, 1]);
        self.field(0, 8);
        self.tee(2);
        self.int(GC_MAGIC_MASK);
        self.byte(0x83);
        self.int(GC_MAGIC_GRAY);
        self.bytes(&[0x51, 0x04, EMPTY]); // if GRAY
        // Extract cap and promote to MARK (BLACK).
        self.get(2);
        self.int(GC_SIZE_MASK);
        self.byte(0x83);
        self.set(4);
        self.addr(0);
        self.int(GC_MAGIC_MARK);
        self.get(4);
        self.byte(0x84);
        self.store(8);
        // Scan payload words [0..cap) step 8.
        self.int(0);
        self.set(3);
        self.bytes(&[0x02, EMPTY, 0x03, EMPTY]);
        self.get(3);
        self.get(4);
        self.bytes(&[0x59, 0x0d, 1]); // if off >= cap { break }
        self.get(0);
        self.int(16);
        self.byte(ADD);
        self.get(3);
        self.bytes(&[ADD, WRAP]);
        self.load(0);
        self.call_helper(hb, Helper::GcMarkGray);
        self.get(1);
        self.byte(0x84); // changed |= marked
        self.set(1);
        self.increment(3, 8);
        self.bytes(&[0x0c, 0, END, END]);
        self.byte(END);
        self.field(0, 0);
        self.set(0);
        self.bytes(&[0x0c, 0, END, END]);
        self.bytes(&[0x0c, 0, END, END]);

        // 3. Sweep alloc_head: keep MARK blocks as LIVE, move unreachable blocks to free_head.
        self.int(0);
        self.set(4); // new_live = 0
        self.bytes(&[0x23, 2]); // cursor = alloc_head
        self.set(0);
        self.bytes(&[0x02, EMPTY, 0x03, EMPTY]);
        self.get(0);
        self.bytes(&[0x50, 0x0d, 1]);
        self.field(0, 0);
        self.set(3); // next = cursor.next
        self.field(0, 8);
        self.tee(2);
        self.int(GC_MAGIC_MASK);
        self.byte(0x83);
        self.int(GC_MAGIC_MARK);
        self.bytes(&[0x51, 0x04, EMPTY]); // if MARK
        // Reset magic to LIVE and keep on new_live list.
        self.addr(0);
        self.int(GC_MAGIC_LIVE);
        self.get(2);
        self.int(GC_SIZE_MASK);
        self.byte(0x83);
        self.byte(0x84);
        self.store(8);
        self.addr(0);
        self.get(4);
        self.store(0);
        self.get(0);
        self.set(4);
        self.byte(0x05);
        // Unreachable: mark FREE and push onto free_head (global 4).
        self.addr(0);
        self.int(GC_MAGIC_FREE);
        self.get(2);
        self.int(GC_SIZE_MASK);
        self.byte(0x83);
        self.byte(0x84);
        self.store(8);
        self.addr(0);
        self.bytes(&[0x23, 4]);
        self.store(0);
        self.get(0);
        self.bytes(&[0x24, 4]);
        self.byte(END);
        self.get(3);
        self.set(0);
        self.bytes(&[0x0c, 0, END, END]);

        self.get(4);
        self.bytes(&[0x24, 2]); // alloc_head = new_live
    }

    // WebAssembly 1.0 has no bulk memory instructions. Copy forward from src to dst.
    fn copy_bytes(&mut self) {
        self.locals(0, false);
        self.bytes(&[0x02, EMPTY, 0x03, EMPTY]);
        self.get(2);
        self.bytes(&[0x50, 0x0d, 1]);
        self.addr(0);
        self.addr(1);
        self.bytes(&[0x2d, 0, 0, 0x3a, 0, 0]); // i32.load8_u, i32.store8
        self.increment(0, 1);
        self.increment(1, 1);
        self.increment(2, -1);
        self.bytes(&[0x0c, 0, END, END]);
    }

    fn integer_string(&mut self, hb: &HelperTable) {
        // Locals hold the string, unsigned magnitude and backwards write cursor.
        self.locals(3, false);
        self.int(32);
        self.call_helper(hb, Helper::Alloc);
        self.tee(1);
        self.int(32);
        self.byte(ADD);
        self.set(3);
        self.prepend_integer(0, 2, 3);
        self.finish_backwards_string(1, 3, hb);
    }

    /// Prints an integer through a fixed buffer that ends at `buffer_end`.
    fn print_integer(&mut self, buffer_end: i64, print_str: u32) {
        const VALUE: u32 = 0;
        const MAGNITUDE: u32 = 1;
        const CURSOR: u32 = 2;
        self.locals(2, false);
        self.int(buffer_end);
        self.set(CURSOR);
        self.prepend_integer(VALUE, MAGNITUDE, CURSOR);
        self.print_buffer(CURSOR, buffer_end, print_str);
    }

    /// Prints the bytes from `cursor` to `buffer_end`.
    fn print_buffer(&mut self, cursor: u32, buffer_end: i64, print_str: u32) {
        self.addr(cursor);
        self.int(buffer_end);
        self.get(cursor);
        self.bytes(&[SUB, WRAP]);
        self.indexed(0x10, print_str);
    }

    /// Writes `value` before `cursor`. `magnitude` is a scratch local.
    fn prepend_integer(&mut self, value: u32, magnitude: u32, cursor: u32) {
        self.int(0);
        self.get(value);
        self.byte(SUB);
        self.get(value);
        self.get(value);
        self.int(0);
        self.bytes(&[0x53, SELECT]);
        self.set(magnitude);
        self.prepend_decimal(magnitude, cursor);
        self.get(value);
        self.int(0);
        self.bytes(&[0x53, 0x04, EMPTY]);
        self.prepend_byte(cursor, b'-');
        self.byte(END);
    }

    fn prepend_byte(&mut self, cursor: u32, value: u8) {
        self.increment(cursor, -1);
        self.addr(cursor);
        self.i32(u32::from(value));
        self.bytes(&[0x3a, 0, 0]);
    }

    /// Writes the last decimal digit of `value` before `cursor` and leaves `value / 10` on the stack.
    fn prepend_digit(&mut self, value: u32, cursor: u32) {
        self.increment(cursor, -1);
        self.addr(cursor);
        self.get(value);
        self.int(10);
        self.byte(0x82); // i64.rem_u
        self.int(48);
        self.bytes(&[ADD, WRAP, 0x3a, 0, 0]);
        self.get(value);
        self.int(10);
        self.byte(0x80); // i64.div_u
    }

    fn prepend_decimal(&mut self, value: u32, cursor: u32) {
        self.bytes(&[0x03, EMPTY]);
        self.prepend_digit(value, cursor);
        self.tee(value);
        self.bytes(&[0x50, 0x45, 0x0d, 0, END]);
    }

    /// Moves text written backwards from `string + 32` into place, sets its length and returns it.
    fn finish_backwards_string(&mut self, string: u32, cursor: u32, hb: &HelperTable) {
        self.addr(string);
        self.get(string);
        self.int(32);
        self.byte(ADD);
        self.get(cursor);
        self.byte(SUB);
        self.store(0);
        self.get(string);
        self.int(8);
        self.byte(ADD);
        self.get(cursor);
        self.field(string, 0);
        self.call_helper(hb, Helper::Copy);
        self.get(string);
    }

    fn float_string(&mut self, hb: &HelperTable) {
        const VALUE: u32 = 0;
        const STRING: u32 = 1;
        const CURSOR: u32 = 2;
        self.locals(2, false);
        self.int(32);
        self.call_helper(hb, Helper::Alloc);
        self.set(STRING);
        self.get(VALUE);
        self.get(STRING);
        self.int(32);
        self.byte(ADD);
        self.call_helper(hb, Helper::WriteFloat);
        self.set(CURSOR);
        self.finish_backwards_string(STRING, CURSOR, hb);
    }

    /// Prints a float through a fixed buffer that ends at `buffer_end`.
    fn print_float(&mut self, buffer_end: i64, print_str: u32, hb: &HelperTable) {
        const VALUE: u32 = 0;
        self.locals(0, false);
        self.get(VALUE);
        self.int(buffer_end);
        self.call_helper(hb, Helper::WriteFloat);
        self.set(VALUE); // now the start of the text
        self.print_buffer(VALUE, buffer_end, print_str);
    }

    /// Writes the text of `VALUE` so that it ends at `CURSOR`, and returns where it starts.
    fn write_float(&mut self) {
        const VALUE: u32 = 0;
        const CURSOR: u32 = 1;
        const WHOLE: u32 = 2;
        const FRACTION: u32 = 3;
        const DIGITS: u32 = 4;
        self.locals(3, false);

        self.get_float(VALUE);
        self.byte(F64_ABS);
        self.float(f64::INFINITY);
        self.bytes(&[F64_LT, 0x45, 0x04, EMPTY]); // not finite
        self.increment(CURSOR, -4);
        self.addr(CURSOR);
        self.i32(u32::from_le_bytes(*b"-Inf"));
        self.i32(u32::from_le_bytes(*b" NaN"));
        self.get_float(VALUE);
        self.get_float(VALUE);
        self.bytes(&[0x61, SELECT, 0x36, 0, 0]); // value == value, i32.store
        self.get(CURSOR);
        self.get_float(VALUE);
        self.float(0.0);
        self.bytes(&[F64_LT, 0x45, EXTEND, ADD, 0x0f]); // skip the first byte without a sign
        self.byte(END);

        self.get_float(VALUE);
        self.byte(F64_ABS);
        self.float(FLOAT_FRACTION_LIMIT);
        self.bytes(&[F64_LT, 0x04, EMPTY]);
        self.get_float(VALUE);
        self.byte(F64_ABS);
        self.float(1_000_000.0);
        self.byte(F64_MUL);
        self.float(0.5);
        self.bytes(&[F64_ADD, F64_TRUNC_TO_INT]);
        self.tee(WHOLE);
        self.int(1_000_000);
        self.byte(REM);
        self.set(FRACTION);
        self.get(WHOLE);
        self.int(1_000_000);
        self.byte(DIV);
        self.set(WHOLE);
        self.byte(0x05);
        // i64.trunc_f64_s traps outside i64, so larger magnitudes saturate.
        self.get_float(VALUE);
        self.byte(F64_ABS);
        self.float(9_223_372_036_854_775_808.0);
        self.bytes(&[F64_LT, 0x04, I64]);
        self.get_float(VALUE);
        self.bytes(&[F64_ABS, F64_TRUNC_TO_INT, 0x05]);
        self.int(i64::MAX);
        self.get_float(VALUE);
        self.float(0.0);
        self.bytes(&[F64_LT, EXTEND, ADD, END]); // |i64::MIN| is i64::MAX + 1, printed as unsigned
        self.set(WHOLE);
        self.byte(END);

        self.get(FRACTION);
        self.bytes(&[0x50, 0x45, 0x04, EMPTY]); // fraction != 0
        self.int(6);
        self.set(DIGITS);
        self.bytes(&[0x02, EMPTY, 0x03, EMPTY]); // trim trailing zeros
        self.get(FRACTION);
        self.int(10);
        self.bytes(&[REM, 0x50, 0x45, 0x0d, 1]);
        self.get(FRACTION);
        self.int(10);
        self.byte(DIV);
        self.set(FRACTION);
        self.increment(DIGITS, -1);
        self.bytes(&[0x0c, 0, END, END]);
        self.bytes(&[0x03, EMPTY]); // zero-padded digits
        self.prepend_digit(FRACTION, CURSOR);
        self.set(FRACTION);
        self.increment(DIGITS, -1);
        self.get(DIGITS);
        self.bytes(&[0x50, 0x45, 0x0d, 0, END]);
        self.prepend_byte(CURSOR, b'.');
        self.byte(END);

        self.prepend_decimal(WHOLE, CURSOR);
        self.get_float(VALUE);
        self.float(0.0);
        self.bytes(&[F64_LT, 0x04, EMPTY]);
        self.prepend_byte(CURSOR, b'-');
        self.byte(END);
        self.get(CURSOR);
    }

    /// Sums the integers of `[len, cap, data_ptr]`, 8 at a time and then one by one. Wrapping
    /// addition gives the same total in any order.
    fn list_sum_int(&mut self) {
        const LIST: u32 = 0;
        const REMAINING: u32 = 1;
        const CURSOR: u32 = 2;
        const SUM: u32 = 3;
        self.typed_locals(&[(3, I64), (4, V128)]);
        self.field(LIST, 0);
        self.set(REMAINING);
        self.field(LIST, 16);
        self.set(CURSOR);
        self.vector_reduction(Number::Int, &[CURSOR], REMAINING, SUM);
    }

    /// Sums like `list_sum_int`. Rounding depends on the order, so the program has to allow it.
    fn list_sum_float_fast(&mut self) {
        const LIST: u32 = 0;
        const REMAINING: u32 = 1;
        const CURSOR: u32 = 2;
        const SUM: u32 = 3;
        self.typed_locals(&[(2, I64), (1, F64), (4, V128)]);
        self.field(LIST, 0);
        self.set(REMAINING);
        self.field(LIST, 16);
        self.set(CURSOR);
        self.vector_reduction(Number::Float, &[CURSOR], REMAINING, SUM);
    }

    fn list_sum_prefix_int(&mut self) {
        const LIST: u32 = 0;
        const REMAINING: u32 = 1;
        const CURSOR: u32 = 2;
        const SUM: u32 = 3;
        self.typed_locals(&[(2, I64), (4, V128)]);
        self.field(LIST, 16);
        self.set(CURSOR);
        self.vector_reduction(Number::Int, &[CURSOR], REMAINING, SUM);
    }

    fn list_dot(&mut self, number: Number) {
        const LHS: u32 = 0;
        const RHS: u32 = 1;
        const REMAINING: u32 = 2;
        const SUM: u32 = 3;
        let sum_type = if number == Number::Int { I64 } else { F64 };
        self.typed_locals(&[(1, sum_type), (4, V128)]);
        self.start_dot(LHS, RHS, REMAINING);
        self.vector_reduction(number, &[LHS, RHS], REMAINING, SUM);
    }

    fn list_dot_strict(&mut self) {
        const LHS: u32 = 0;
        const RHS: u32 = 1;
        const REMAINING: u32 = 2;
        const SUM: u32 = 3;
        self.typed_locals(&[(1, F64)]);
        self.start_dot(LHS, RHS, REMAINING);
        for lanes in [4, 1] {
            self.reduction_loop(REMAINING, &[LHS, RHS], lanes, |b| {
                b.get(SUM);
                for lane in 0..lanes {
                    b.scalar_term(Number::Float, &[LHS, RHS], lane * 8);
                    b.byte(F64_ADD);
                }
                b.set(SUM);
            });
        }
        self.get(SUM);
        self.byte(F64_TO_BITS);
    }

    /// Limits `remaining` to both lengths, then replaces each list by the address of its data.
    fn start_dot(&mut self, lhs: u32, rhs: u32, remaining: u32) {
        for list in [lhs, rhs] {
            self.get(remaining);
            self.field(list, 0);
            self.get(remaining);
            self.field(list, 0);
            self.bytes(&[0x53, SELECT]); // min(remaining, length)
            self.set(remaining);
            self.field(list, 16);
            self.set(list);
        }
    }

    /// Pushes the element at the cursor, or the product of the elements at two cursors.
    fn scalar_term(&mut self, number: Number, cursors: &[u32], offset: u32) {
        for (i, &cursor) in cursors.iter().enumerate() {
            self.addr(cursor);
            self.bytes(&[number.load(), 3]);
            self.uint(offset);
            if i > 0 {
                self.byte(number.mul().0);
            }
        }
    }

    /// Adds the terms of `remaining` elements, 8 at a time and then one by one, and leaves the bits
    /// of the total on the stack. `sum` and the 4 vector locals after it start at zero.
    fn vector_reduction(&mut self, number: Number, cursors: &[u32], remaining: u32, sum: u32) {
        const VECTORS: u32 = 4;
        let first_vector = sum + 1;
        let (add, vector_add) = number.add();
        self.reduction_loop(remaining, cursors, 2 * VECTORS, |b| {
            for vector in 0..VECTORS {
                b.get(first_vector + vector);
                for (i, &cursor) in cursors.iter().enumerate() {
                    b.addr(cursor);
                    b.load_vector(vector * 16);
                    if i > 0 {
                        b.simd(number.mul().1);
                    }
                }
                b.simd(vector_add);
                b.set(first_vector + vector);
            }
        });
        self.get(first_vector);
        for vector in 1..VECTORS {
            self.get(first_vector + vector);
            self.simd(vector_add);
        }
        self.tee(first_vector);
        self.simd_lane(number.extract_lane(), 0);
        self.get(first_vector);
        self.simd_lane(number.extract_lane(), 1);
        self.byte(add);
        self.set(sum);
        self.reduction_loop(remaining, cursors, 1, |b| {
            b.get(sum);
            b.scalar_term(number, cursors, 0);
            b.byte(add);
            b.set(sum);
        });
        self.get(sum);
        if number == Number::Float {
            self.byte(F64_TO_BITS);
        }
    }

    /// Sums the floats of `[len, cap, data_ptr]` strictly left to right, so unrolling never changes
    /// the rounded result.
    fn list_sum_float(&mut self) {
        const LIST: u32 = 0;
        const REMAINING: u32 = 1;
        const CURSOR: u32 = 2;
        const SUM: u32 = 3;
        // Locals start at zero, which is also the bit pattern of 0.0.
        self.locals(3, false);
        self.field(LIST, 0);
        self.set(REMAINING);
        self.field(LIST, 16);
        self.set(CURSOR);
        for lanes in [4, 1] {
            self.reduction_loop(REMAINING, &[CURSOR], lanes, |b| {
                b.get_float(SUM);
                for lane in 0..lanes {
                    b.addr(CURSOR);
                    b.bytes(&[F64_LOAD, 3]);
                    b.uint(lane * 8);
                    b.byte(F64_ADD);
                }
                b.byte(F64_TO_BITS);
                b.set(SUM);
            });
        }
        self.get(SUM);
    }

    /// Runs `body` while at least `lanes` elements remain, and moves past them after each run.
    fn reduction_loop(
        &mut self,
        remaining: u32,
        cursors: &[u32],
        lanes: u32,
        body: impl FnOnce(&mut Self),
    ) {
        self.bytes(&[0x02, EMPTY, 0x03, EMPTY]);
        self.get(remaining);
        self.int(i64::from(lanes));
        self.bytes(&[0x53, 0x0d, 1]); // remaining < lanes
        body(self);
        for &cursor in cursors {
            self.increment(cursor, i64::from(lanes) * 8);
        }
        self.increment(remaining, -i64::from(lanes));
        self.bytes(&[0x0c, 0, END, END]);
    }

    /// Replaces the integer on the stack by its successor under `step`.
    fn advance(&mut self, step: Recurrence) {
        self.int(step.mul);
        self.byte(MUL);
        self.int(step.add);
        self.byte(ADD);
        self.int(step.modulus);
        self.byte(REM_U);
    }

    /// Sums the states after 1 to `STEPS` steps from `STATE`, one chunk at a time.
    fn mod_linear_sum(&mut self, step: Recurrence, hb: &HelperTable) {
        const STATE: u32 = 0;
        const STEPS: u32 = 1;
        const SUM: u32 = 2;
        self.locals(1, false);
        self.bytes(&[0x02, EMPTY, 0x03, EMPTY]);
        self.get(STEPS);
        self.int(MOD_LINEAR_CHUNK_STEPS);
        self.bytes(&[0x57, 0x0d, 1]); // steps <= chunk
        self.get(STATE);
        self.int(MOD_LINEAR_CHUNK_STEPS);
        self.call_helper(hb, Helper::ModLinearChunk(step));
        self.get(SUM);
        self.byte(ADD);
        self.set(SUM);
        self.get(STATE);
        self.advance(step.repeated(MOD_LINEAR_CHUNK_STEPS));
        self.set(STATE);
        self.increment(STEPS, -MOD_LINEAR_CHUNK_STEPS);
        self.bytes(&[0x0c, 0, END, END]);
        self.get(STATE);
        self.get(STEPS);
        self.call_helper(hb, Helper::ModLinearChunk(step));
        self.get(SUM);
        self.byte(ADD);
    }

    /// Sums up to `MOD_LINEAR_CHUNK_STEPS` states. Lane `i` holds every `lanes`-th state from state
    /// `i + 1`, so the lanes advance independently. The states after the last full round run one by
    /// one.
    fn mod_linear_chunk(&mut self, step: Recurrence) {
        const STATE: u32 = 0;
        const STEPS: u32 = 1;
        const SUM: u32 = 2;
        const ROUNDS: u32 = 3;
        const FIRST_LANE: u32 = 4;
        if step.modulus <= FLOAT_MODULUS_LIMIT {
            self.vector_rounds(step, [STATE, STEPS, SUM, ROUNDS, FIRST_LANE]);
        } else {
            self.integer_rounds(step, [STATE, STEPS, SUM, ROUNDS, FIRST_LANE]);
        }
        self.bytes(&[0x02, EMPTY, 0x03, EMPTY]);
        self.get(STEPS);
        self.int(0);
        self.bytes(&[0x57, 0x0d, 1]); // steps <= 0
        self.get(STATE);
        self.advance(step);
        self.tee(STATE);
        self.get(SUM);
        self.byte(ADD);
        self.set(SUM);
        self.increment(STEPS, -1);
        self.bytes(&[0x0c, 0, END, END]);
        self.get(SUM);
    }

    /// Runs the full rounds of `mod_linear_chunk` in 8 vectors of 2 `f64` lanes.
    ///
    /// Eight states, one shared sum and four constants fit in the 15 vector registers that V8
    /// allocates on x86-64. A sum per vector would spill. The constants are locals because V8
    /// builds a `v128.const` again in every round, which makes the loop twice as slow.
    fn vector_rounds(&mut self, step: Recurrence, locals: [u32; 5]) {
        const VECTORS: u32 = 8;
        const LANES: u32 = 2 * VECTORS;
        let [state, steps, sum, rounds, first_vector] = locals;
        let vectors = first_vector..first_vector + VECTORS;
        let total = vectors.end;
        let scratch = total + 1;
        let [mul, add, inverse, modulus] = [2, 3, 4, 5].map(|i| total + i);
        let round = step.repeated(i64::from(LANES));
        self.typed_locals(&[(2, I64), (VECTORS + 6, V128)]);

        self.start_rounds(steps, LANES);
        for (local, value) in [
            (mul, round.mul as f64),
            (add, round.add as f64),
            (inverse, upper_inverse(step.modulus)),
            (modulus, step.modulus as f64),
        ] {
            self.float_pair(value);
            self.set(local);
        }
        for vector in vectors.clone() {
            self.get(state);
            self.advance(step);
            self.tee(state);
            self.byte(F64_FROM_INT);
            self.simd(F64X2_SPLAT);
            self.get(state);
            self.advance(step);
            self.tee(state);
            self.byte(F64_FROM_INT);
            self.simd_lane(F64X2_REPLACE_LANE, 1);
            self.tee(vector);
            self.get(total);
            self.simd(F64X2_ADD);
            self.set(total);
        }
        self.repeat_rounds(steps, rounds, LANES, |b| {
            for vector in vectors.clone() {
                // t = state * mul + add; state = t - floor(t * inverse) * modulus
                b.get(vector);
                b.get(mul);
                b.simd(F64X2_MUL);
                b.get(add);
                b.simd(F64X2_ADD);
                b.tee(scratch);
                b.get(scratch);
                b.get(inverse);
                b.simd(F64X2_MUL);
                b.simd(F64X2_FLOOR);
                b.get(modulus);
                b.simd(F64X2_MUL);
                b.simd(F64X2_SUB);
                b.tee(vector);
                if vector != first_vector {
                    b.simd(F64X2_ADD);
                }
            }
            // The total joins last, so rounds depend on each other through one addition only.
            b.get(total);
            b.simd(F64X2_ADD);
            b.set(total);
        });
        self.get(total);
        self.simd_lane(F64X2_EXTRACT_LANE, 0);
        self.get(total);
        self.simd_lane(F64X2_EXTRACT_LANE, 1);
        self.bytes(&[F64_ADD, F64_TRUNC_TO_INT]);
        self.set(sum);
        self.get(vectors.end - 1);
        self.simd_lane(F64X2_EXTRACT_LANE, 1);
        self.byte(F64_TRUNC_TO_INT);
        self.set(state);
        self.finish_rounds(steps, LANES);
    }

    /// Runs the full rounds of `mod_linear_chunk` in 4 `i64` lanes, for a modulus whose products
    /// `f64` cannot hold.
    fn integer_rounds(&mut self, step: Recurrence, locals: [u32; 5]) {
        const LANES: u32 = 4;
        let [state, steps, sum, rounds, first_lane] = locals;
        let first_sum = first_lane + LANES;
        let round = step.repeated(i64::from(LANES));
        self.locals(2 + 2 * LANES, false);

        self.start_rounds(steps, LANES);
        for lane in 0..LANES {
            self.get(state);
            self.advance(step);
            self.tee(state);
            self.tee(first_lane + lane);
            self.set(first_sum + lane);
        }
        self.repeat_rounds(steps, rounds, LANES, |b| {
            for lane in 0..LANES {
                b.get(first_lane + lane);
                b.advance(round);
                b.tee(first_lane + lane);
                b.get(first_sum + lane);
                b.byte(ADD);
                b.set(first_sum + lane);
            }
        });
        self.get(first_sum);
        for lane in 1..LANES {
            self.get(first_sum + lane);
            self.byte(ADD);
        }
        self.set(sum);
        self.get(first_lane + LANES - 1);
        self.set(state);
        self.finish_rounds(steps, LANES);
    }

    /// Opens the block that runs only when `steps` fills at least one round.
    fn start_rounds(&mut self, steps: u32, lanes: u32) {
        self.get(steps);
        self.int(i64::from(lanes));
        self.bytes(&[0x59, 0x04, EMPTY]); // steps >= lanes
    }

    /// Runs `body` for every full round after the first. `lanes` is a power of two.
    fn repeat_rounds(&mut self, steps: u32, rounds: u32, lanes: u32, body: impl FnOnce(&mut Self)) {
        self.get(steps);
        self.int(i64::from(lanes.ilog2()));
        self.byte(0x88); // i64.shr_u
        self.int(1);
        self.byte(SUB);
        self.tee(rounds);
        self.bytes(&[0x50, 0x45, 0x04, EMPTY, 0x03, EMPTY]); // if rounds != 0, loop
        body(self);
        self.get(rounds);
        self.int(1);
        self.byte(SUB);
        self.tee(rounds);
        self.bytes(&[0x50, 0x45, 0x0d, 0, END, END]);
    }

    /// Leaves the steps of the last partial round in `steps` and closes `start_rounds`.
    fn finish_rounds(&mut self, steps: u32, lanes: u32) {
        self.get(steps);
        self.int(i64::from(lanes - 1));
        self.byte(0x83); // i64.and
        self.set(steps);
        self.byte(END);
    }

    /// Adds the cells of the product of two row-major matrices to one total, row by row.
    fn mat_mul_sum(&mut self, hb: &HelperTable) {
        const A: u32 = 0;
        const B: u32 = 1;
        const ROWS: u32 = 2;
        const INNER: u32 = 3;
        const COLS: u32 = 4;
        const TOTAL: u32 = 5;
        self.locals(1, false);
        for size in [ROWS, INNER, COLS] {
            self.get(size);
            self.int(0);
            self.byte(0x57); // size <= 0
            self.return_zero_if();
        }
        // Compare each factor first. Lengths are under 2^29, so the products cannot wrap.
        for (list, rows, cols) in [(A, ROWS, INNER), (B, INNER, COLS)] {
            for size in [rows, cols] {
                self.get(size);
                self.field(list, 0);
                self.byte(0x55); // size > length
                self.return_zero_if();
            }
            self.get(rows);
            self.get(cols);
            self.byte(MUL);
            self.field(list, 0);
            self.byte(0x55);
            self.return_zero_if();
            self.field(list, 16);
            self.set(list);
        }
        // One call for each row lets V8 replace the baseline code while the product runs.
        self.bytes(&[0x03, EMPTY]);
        for argument in [TOTAL, A, B, INNER, COLS] {
            self.get(argument);
        }
        self.call_helper(hb, Helper::MatMulRow);
        self.set(TOTAL);
        self.get(A);
        self.get(INNER);
        self.int(3);
        self.bytes(&[SHL, ADD]);
        self.set(A);
        self.countdown(ROWS);
        self.byte(END);
        self.get(TOTAL);
    }

    fn return_zero_if(&mut self) {
        self.bytes(&[0x04, EMPTY]);
        self.int(0);
        self.bytes(&[0x0f, END]);
    }

    /// Subtracts one from `count` and repeats the innermost loop unless it is zero.
    fn countdown(&mut self, count: u32) {
        self.get(count);
        self.int(1);
        self.byte(SUB);
        self.tee(count);
        self.bytes(&[0x50, 0x45, 0x0d, 0]);
    }

    /// Adds the cells of one result row to `TOTAL` in column order. Each lane computes one cell, with
    /// the same operations in the same order as a scalar loop.
    fn mat_mul_row(&mut self) {
        const TOTAL: u32 = 0;
        const ROW: u32 = 1;
        const B: u32 = 2;
        const INNER: u32 = 3;
        const COLS: u32 = 4;
        const STRIDE: u32 = 5;
        const LEFT: u32 = 6;
        const RIGHT: u32 = 7;
        const COUNT: u32 = 8;
        const CELL: u32 = 9;
        const FACTOR: u32 = 10;
        const FIRST_VECTOR: u32 = 11;
        self.typed_locals(&[(4, I64), (1, F64), (5, V128)]);
        self.get(COLS);
        self.int(3);
        self.byte(SHL);
        self.set(STRIDE);
        for lanes in [8, 2, 1] {
            let vectors = lanes / 2;
            self.reduction_loop(COLS, &[B], lanes, |b| {
                if vectors == 0 {
                    b.float(0.0);
                    b.set(CELL);
                }
                for vector in 0..vectors {
                    b.float_pair(0.0);
                    b.set(FIRST_VECTOR + vector);
                }
                for (from, to) in [(ROW, LEFT), (B, RIGHT), (INNER, COUNT)] {
                    b.get(from);
                    b.set(to);
                }
                b.bytes(&[0x03, EMPTY]);
                if vectors == 0 {
                    b.get(CELL);
                    b.scalar_term(Number::Float, &[LEFT, RIGHT], 0);
                    b.byte(F64_ADD);
                    b.set(CELL);
                } else {
                    b.addr(LEFT);
                    b.simd(V128_LOAD64_SPLAT);
                    b.bytes(&[3, 0]);
                    b.set(FACTOR);
                }
                for vector in 0..vectors {
                    b.get(FIRST_VECTOR + vector);
                    b.get(FACTOR);
                    b.addr(RIGHT);
                    b.load_vector(vector * 16);
                    b.simd(F64X2_MUL);
                    b.simd(F64X2_ADD);
                    b.set(FIRST_VECTOR + vector);
                }
                b.increment(LEFT, 8);
                b.get(RIGHT);
                b.get(STRIDE);
                b.byte(ADD);
                b.set(RIGHT);
                b.countdown(COUNT);
                b.byte(END);
                b.get_float(TOTAL);
                if vectors == 0 {
                    b.get(CELL);
                    b.byte(F64_ADD);
                }
                for vector in 0..vectors {
                    b.add_lanes(FIRST_VECTOR + vector);
                }
                b.byte(F64_TO_BITS);
                b.set(TOTAL);
            });
        }
        self.get(TOTAL);
    }

    /// Adds lane 0 and then lane 1 of `vector` to the `f64` on the stack.
    fn add_lanes(&mut self, vector: u32) {
        for lane in [0, 1] {
            self.get(vector);
            self.simd_lane(F64X2_EXTRACT_LANE, lane);
            self.byte(F64_ADD);
        }
    }

    /// Runs every chain of a `SimdFloatBatch`, as many at a time as fit in the vector registers.
    fn float_batch(&mut self, kernel: &FloatKernel, hb: &HelperTable) {
        const CHAINS: u32 = 0;
        const STEPS: u32 = 1;
        const FIRST_INPUT: u32 = 2;
        let total = FIRST_INPUT + kernel.inputs;
        let chain = total + 1;
        self.locals(2, false);
        for width in kernel.widths() {
            self.bytes(&[0x02, EMPTY, 0x03, EMPTY]);
            self.get(CHAINS);
            self.int(i64::from(width));
            self.bytes(&[0x53, 0x0d, 1]); // remaining chains < width
            self.get(total);
            self.get(chain);
            self.get(STEPS);
            for input in 0..kernel.inputs {
                self.get(FIRST_INPUT + input);
            }
            self.call_helper(hb, Helper::SimdFloatLanes(kernel.clone(), width));
            self.set(total);
            self.increment(chain, i64::from(width));
            self.increment(CHAINS, -i64::from(width));
            self.bytes(&[0x0c, 0, END, END]);
        }
        self.get(total);
    }

    /// Runs `width` chains from `CHAIN` and adds their results to `TOTAL` in chain order.
    fn float_lanes(&mut self, kernel: &FloatKernel, width: u32) {
        const TOTAL: u32 = 0;
        const CHAIN: u32 = 1;
        const STEPS: u32 = 2;
        const FIRST_INPUT: u32 = 3;
        let vector = width > 1;
        let groups = width.div_ceil(2);
        let first_shared = FIRST_INPUT + kernel.inputs;
        let shared: Vec<u8> = kernel
            .constants
            .iter()
            .map(|&(r, _)| r)
            .chain(kernel.uniform_inputs.iter().copied())
            .collect();
        let varying = kernel.varying.len() as u32;
        let first_varying = first_shared + shared.len() as u32;
        let local = |group: u32, r: u8| match shared.iter().position(|&s| s == r) {
            Some(i) => first_shared + i as u32,
            None => {
                let i = kernel.varying.iter().position(|&s| s == r).unwrap();
                first_varying + group * varying + i as u32
            }
        };
        let count = shared.len() as u32 + groups * varying;
        self.typed_locals(&[(count, if vector { V128 } else { F64 })]);

        for &(r, bits) in &kernel.constants {
            self.float_constant(f64::from_bits(bits), vector);
            self.set(local(0, r));
        }
        let broadcast_input = |b: &mut Self, r: u8| {
            b.get_float(FIRST_INPUT + u32::from(r) - 1);
            if vector {
                b.simd(F64X2_SPLAT);
            }
        };
        for &r in &kernel.uniform_inputs {
            broadcast_input(self, r);
            self.set(local(0, r));
        }
        for group in 0..groups {
            for &r in &kernel.varying {
                if r == 0 {
                    self.chain_number(CHAIN, 2 * group);
                    if vector {
                        self.simd(F64X2_SPLAT);
                        self.chain_number(CHAIN, 2 * group + 1);
                        self.simd_lane(F64X2_REPLACE_LANE, 1);
                    }
                } else if u32::from(r) <= kernel.inputs {
                    broadcast_input(self, r);
                } else {
                    continue; // locals start at zero
                }
                self.set(local(group, r));
            }
            self.float_ops(&kernel.init_ops, vector, |r| local(group, r));
        }
        self.get(STEPS);
        self.int(0);
        self.bytes(&[0x55, 0x04, EMPTY, 0x03, EMPTY]); // if steps > 0, loop
        for group in 0..groups {
            self.float_ops(&kernel.body_ops, vector, |r| local(group, r));
        }
        self.countdown(STEPS);
        self.bytes(&[END, END]);
        self.get_float(TOTAL);
        for group in 0..groups {
            let result = local(group, kernel.result_reg);
            if vector {
                self.add_lanes(result);
            } else {
                self.get(result);
                self.byte(F64_ADD);
            }
        }
        self.byte(F64_TO_BITS);
    }

    fn float_constant(&mut self, value: f64, vector: bool) {
        if vector {
            self.float_pair(value);
        } else {
            self.float(value);
        }
    }

    /// Pushes `chain + offset` as an `f64`.
    fn chain_number(&mut self, chain: u32, offset: u32) {
        self.get(chain);
        self.int(i64::from(offset));
        self.bytes(&[ADD, F64_FROM_INT]);
    }

    fn float_ops(&mut self, ops: &[SimdFloatOp], vector: bool, local: impl Fn(u8) -> u32) {
        use SimdFloatOp::*;
        let apply = |b: &mut Self, (scalar, simd): (u8, u32)| {
            if vector {
                b.simd(simd);
            } else {
                b.byte(scalar);
            }
        };
        for op in ops {
            let (dst, reads) = float_op_registers(op);
            match *op {
                Const { bits, .. } => self.float_constant(f64::from_bits(bits), vector),
                SelectCmp {
                    cmp,
                    lhs,
                    rhs,
                    then_v,
                    else_v,
                    ..
                } => {
                    for r in [then_v, else_v, lhs, rhs] {
                        self.get(local(r));
                    }
                    apply(self, FLOAT_COMPARISONS[usize::from(cmp)]);
                    apply(self, (SELECT, V128_BITSELECT));
                }
                _ => {
                    for r in reads {
                        self.get(local(r));
                    }
                }
            }
            match op {
                Const { .. } | Copy { .. } | SelectCmp { .. } => {}
                Add { .. } => apply(self, (F64_ADD, F64X2_ADD)),
                Sub { .. } => apply(self, (F64_SUB, F64X2_SUB)),
                Mul { .. } => apply(self, (F64_MUL, F64X2_MUL)),
                Div { .. } => apply(self, (F64_DIV, F64X2_DIV)),
                Neg { .. } => apply(self, (F64_NEG, F64X2_NEG)),
            }
            self.set(local(dst));
        }
    }

    /// Runs whole chunks while the state allows it, and the remaining steps one by one.
    fn coupled_sum(&mut self, kernel: &CoupledKernel, step: &AffineMap, hb: &HelperTable) {
        const STEPS: u32 = 0;
        const FIRST_STATE: u32 = 1;
        let size = kernel.variables.len() as u32;
        let states = FIRST_STATE..FIRST_STATE + size;
        let sum = states.end;
        self.locals(1, false);
        self.bytes(&[0x02, EMPTY]);
        for state in states.clone() {
            self.get(state);
            self.int(kernel.modulus);
            self.bytes(&[0x5a, 0x0d, 0]); // state < 0 || state >= modulus
        }
        // Without vectors, chunks only give V8 the chance to replace the baseline code.
        let chunks = if kernel.uses_vectors() {
            &COUPLED_CHUNKS[..]
        } else {
            &COUPLED_CHUNKS[..1]
        };
        for &chunk in chunks {
            self.bytes(&[0x02, EMPTY, 0x03, EMPTY]);
            self.get(STEPS);
            self.int(chunk);
            self.bytes(&[0x53, 0x0d, 1]); // steps < chunk
            if !kernel.uses_vectors() {
                self.int(chunk);
            }
            for state in states.clone() {
                self.get(state);
            }
            self.call_helper(
                hb,
                if kernel.uses_vectors() {
                    Helper::CoupledModChunk(kernel.clone(), step.clone(), chunk)
                } else {
                    Helper::CoupledModSteps(kernel.clone())
                },
            );
            self.get(sum);
            self.byte(ADD);
            self.set(sum);
            self.apply_affine(&step.repeated(chunk), FIRST_STATE);
            self.increment(STEPS, -chunk);
            self.bytes(&[0x0c, 0, END, END]);
        }
        self.byte(END);
        self.get(STEPS);
        for state in states {
            self.get(state);
        }
        self.call_helper(hb, Helper::CoupledModSteps(kernel.clone()));
        self.get(sum);
        self.byte(ADD);
    }

    /// Replaces the states, each in `0..modulus`, by their image under `map`.
    fn apply_affine(&mut self, map: &AffineMap, first_state: u32) {
        let largest_state = map.modulus as u128 - 1;
        let size = map.rows.len();
        for row in &map.rows {
            // Largest value on the stack. Reduce early only when the next term could wrap.
            let mut largest: Option<u128> = None;
            for (column, &factor) in row.iter().enumerate().filter(|&(_, &factor)| factor != 0) {
                let is_constant = column == size;
                let term = if is_constant { 1 } else { largest_state } * factor as u128;
                if largest.is_some_and(|sum| sum + term > u128::from(u64::MAX)) {
                    self.int(map.modulus);
                    self.byte(REM_U);
                    largest = Some(largest_state);
                }
                if is_constant {
                    self.int(factor);
                } else {
                    self.get(first_state + column as u32);
                    if factor != 1 {
                        self.int(factor);
                        self.byte(MUL);
                    }
                }
                if largest.is_some() {
                    self.byte(ADD);
                }
                largest = Some(largest.unwrap_or(0) + term);
            }
            match largest {
                None => self.int(0),
                Some(sum) if sum > largest_state => {
                    self.int(map.modulus);
                    self.byte(REM_U);
                }
                Some(_) => {}
            }
        }
        for state in (0..size as u32).rev() {
            self.set(first_state + state);
        }
    }

    /// Runs `STEPS` steps with the wrapping arithmetic and signed remainder of the source program.
    fn coupled_steps(&mut self, kernel: &CoupledKernel) {
        const STEPS: u32 = 0;
        const FIRST_STATE: u32 = 1;
        let size = kernel.variables.len() as u32;
        let sum = FIRST_STATE + size;
        let first_old = sum + 1;
        self.locals(1 + size, false);
        self.bytes(&[0x02, EMPTY, 0x03, EMPTY]);
        self.get(STEPS);
        self.int(0);
        self.bytes(&[0x57, 0x0d, 1]); // steps <= 0
        for (i, v) in kernel.variables.iter().enumerate() {
            let state = FIRST_STATE + i as u32;
            self.get(state);
            if kernel.keeps_old_value(i) {
                self.tee(first_old + i as u32);
            }
            self.int(v.mul);
            self.byte(MUL);
            if let Some((other, coeff, is_new)) = v.other {
                let was_replaced = !is_new && usize::from(other) < i;
                let first = if was_replaced { first_old } else { FIRST_STATE };
                self.get(first + u32::from(other));
                self.int(coeff);
                self.bytes(&[MUL, ADD]);
            }
            self.int(v.add);
            self.byte(ADD);
            self.int(kernel.modulus);
            self.byte(REM);
            self.set(state);
        }
        for (i, v) in kernel.variables.iter().enumerate() {
            self.get(FIRST_STATE + i as u32);
            self.int(v.weight);
            self.byte(MUL);
            self.get(sum);
            self.byte(ADD);
            self.set(sum);
        }
        self.increment(STEPS, -1);
        self.bytes(&[0x0c, 0, END, END]);
        self.get(sum);
    }

    /// Runs exactly `steps` steps. Each lane runs its own consecutive segment of them, from a state
    /// that `step` reaches in one jump, so the lanes advance independently.
    ///
    /// A reduced state, factor and constant are below the modulus, so every value to reduce is below
    /// `2 * modulus * modulus`, as `upper_inverse` needs.
    fn coupled_chunk(&mut self, kernel: &CoupledKernel, step: &AffineMap, steps: i64) {
        const FIRST_STATE: u32 = 0;
        let modulus = kernel.modulus;
        let size = kernel.variables.len() as u32;
        let vectors: u32 = if size <= 2 { 4 } else { 2 };
        let segment = steps / i64::from(2 * vectors);
        let count = FIRST_STATE + size;
        let first_vector = count + 1;
        let state = |vector: u32, i: usize| first_vector + vector * size + i as u32;
        let first_old = first_vector + vectors * size;
        let scratch = first_old + size;

        // One total for each distinct weight. Weights apply after the exact `f64` sums.
        let mut totals: BTreeMap<i64, Vec<usize>> = BTreeMap::new();
        for (i, v) in kernel
            .variables
            .iter()
            .enumerate()
            .filter(|(_, v)| v.weight != 0)
        {
            totals.entry(v.weight).or_default().push(i);
        }
        let first_total = scratch + 1;

        // Constants are locals for the reason that `vector_rounds` gives.
        let mut constants = vec![modulus as f64, upper_inverse(modulus)];
        for v in &kernel.variables {
            let coeff = v.other.map_or(0, |(_, coeff, _)| coeff % modulus);
            for value in [v.mul % modulus, coeff, v.add % modulus] {
                if !constants.contains(&(value as f64)) {
                    constants.push(value as f64);
                }
            }
        }
        let first_constant = first_total + totals.len() as u32;
        let constant = |value: f64| {
            first_constant + constants.iter().position(|&c| c == value).unwrap() as u32
        };
        let vector_locals = first_constant + constants.len() as u32 - first_vector;
        self.typed_locals(&[(1, I64), (vector_locals, V128)]);

        for &value in &constants {
            self.float_pair(value);
            self.set(constant(value));
        }
        let jump = step.repeated(segment);
        for lane in 0..2 * vectors {
            for i in 0..size as usize {
                let vector = state(lane / 2, i);
                if lane % 2 == 1 {
                    self.get(vector);
                }
                self.get(FIRST_STATE + i as u32);
                self.byte(F64_FROM_INT);
                if lane % 2 == 1 {
                    self.simd_lane(F64X2_REPLACE_LANE, 1);
                } else {
                    self.simd(F64X2_SPLAT);
                }
                self.set(vector);
            }
            if lane + 1 < 2 * vectors {
                self.apply_affine(&jump, FIRST_STATE);
            }
        }

        self.int(segment);
        self.set(count);
        self.bytes(&[0x03, EMPTY]);
        for vector in 0..vectors {
            for (i, v) in kernel.variables.iter().enumerate() {
                if kernel.keeps_old_value(i) {
                    self.get(state(vector, i));
                    self.set(first_old + i as u32);
                }
                let mut terms = vec![(state(vector, i), v.mul % modulus)];
                if let Some((other, coeff, is_new)) = v.other {
                    let was_replaced = !is_new && usize::from(other) < i;
                    let source = if was_replaced {
                        first_old + u32::from(other)
                    } else {
                        state(vector, usize::from(other))
                    };
                    terms.push((source, coeff % modulus));
                }
                terms.retain(|&(_, factor)| factor != 0);
                let add = v.add % modulus;
                let largest = (modulus - 1) * terms.iter().map(|t| t.1).sum::<i64>() + add;
                for (n, &(source, factor)) in terms.iter().enumerate() {
                    self.get(source);
                    if factor != 1 {
                        self.get(constant(factor as f64));
                        self.simd(F64X2_MUL);
                    }
                    if n > 0 {
                        self.simd(F64X2_ADD);
                    }
                }
                if add != 0 || terms.is_empty() {
                    self.get(constant(add as f64));
                    if !terms.is_empty() {
                        self.simd(F64X2_ADD);
                    }
                }
                if largest >= modulus {
                    self.tee(scratch);
                    self.get(scratch);
                    self.get(constant(upper_inverse(modulus)));
                    self.simd(F64X2_MUL);
                    self.simd(F64X2_FLOOR);
                    self.get(constant(modulus as f64));
                    self.simd(F64X2_MUL);
                    self.simd(F64X2_SUB);
                }
                self.set(state(vector, i));
            }
        }
        for (total, members) in (first_total..).zip(totals.values()) {
            let mut sources = members
                .iter()
                .flat_map(|&i| (0..vectors).map(move |v| state(v, i)));
            self.get(sources.next().unwrap());
            for source in sources {
                self.get(source);
                self.simd(F64X2_ADD);
            }
            self.get(total);
            self.simd(F64X2_ADD);
            self.set(total);
        }
        self.countdown(count);
        self.byte(END);

        self.int(0);
        for (total, &weight) in (first_total..).zip(totals.keys()) {
            self.float(0.0);
            self.add_lanes(total);
            self.byte(F64_TRUNC_TO_INT);
            self.int(weight);
            self.bytes(&[MUL, ADD]);
        }
    }

    fn map_new(&mut self, hb: &HelperTable) {
        const MAP: u32 = 0;
        self.locals(1, false);
        self.int(MAP_HEADER_BYTES + MAP_MIN_CAPACITY * (1 + MAP_ENTRY_BYTES));
        self.call_helper(hb, Helper::Alloc);
        self.set(MAP);
        for (offset, value) in [
            (MAP_LEN, 0),
            (MAP_CAPACITY, MAP_MIN_CAPACITY),
            (MAP_USED, 0),
        ] {
            self.addr(MAP);
            self.int(value);
            self.store(offset);
        }
        self.addr(MAP);
        self.get(MAP);
        self.int(MAP_HEADER_BYTES);
        self.byte(ADD);
        self.store(MAP_TABLE);
        // Reused memory is not zero.
        for word in 0..MAP_MIN_CAPACITY / 8 {
            self.addr(MAP);
            self.int(0);
            self.store((MAP_HEADER_BYTES + word * 8) as u32);
        }
        self.get(MAP);
    }

    /// Pushes the hash of `key`. Integers use the SplitMix64 mixer, strings FNV-1a over the bytes.
    /// `scratch` may be `key`, which then loses its value.
    fn map_hash(&mut self, key: u32, scratch: u32, key_is_str: bool, hb: &HelperTable) {
        self.get(key);
        if key_is_str {
            self.call_helper(hb, Helper::HashStr);
            return;
        }
        self.int(0x9e37_79b9_7f4a_7c15_u64 as i64);
        self.byte(ADD);
        for (shift, factor) in [
            (30, Some(0xbf58_476d_1ce4_e5b9_u64)),
            (27, Some(0x94d0_49bb_1331_11eb_u64)),
            (31, None),
        ] {
            self.tee(scratch);
            self.get(scratch);
            self.int(shift);
            self.bytes(&[SHR_U, XOR]);
            if let Some(factor) = factor {
                self.int(factor as i64);
                self.byte(MUL);
            }
        }
    }

    fn hash_str(&mut self) {
        const CURSOR: u32 = 0;
        const REMAINING: u32 = 1;
        const HASH: u32 = 2;
        self.locals(2, false);
        self.field(CURSOR, 0);
        self.set(REMAINING);
        self.int(0xcbf2_9ce4_8422_2325_u64 as i64);
        self.set(HASH);
        self.bytes(&[0x02, EMPTY, 0x03, EMPTY]);
        self.get(REMAINING);
        self.bytes(&[0x50, 0x0d, 1]);
        self.get(HASH);
        self.addr(CURSOR);
        self.bytes(&[0x31, 0, 8, XOR]); // the bytes follow the length
        self.int(0x100_0000_01b3);
        self.byte(MUL);
        self.set(HASH);
        self.increment(CURSOR, 1);
        self.increment(REMAINING, -1);
        self.bytes(&[0x0c, 0, END, END]);
        self.get(HASH);
    }

    /// Pushes the address of the control byte of `slot`, as i32.
    fn map_control(&mut self, table: u32, slot: u32) {
        self.get(table);
        self.get(slot);
        self.bytes(&[ADD, WRAP]);
    }

    fn load_control(&mut self, table: u32, slot: u32) {
        self.map_control(table, slot);
        self.bytes(&[0x31, 0, 0]); // i64.load8_u
    }

    fn store_control(&mut self, table: u32, slot: u32, value: i64) {
        self.map_control(table, slot);
        self.int(value);
        self.bytes(&[0x3c, 0, 0]); // i64.store8
    }

    /// Pushes the address of the entry of `slot`. The entries follow `capacity` control bytes.
    fn map_entry(&mut self, table: u32, capacity: u32, slot: u32) {
        self.get(table);
        self.get(capacity);
        self.byte(ADD);
        self.get(slot);
        self.int(i64::from(MAP_ENTRY_BYTES.ilog2()));
        self.bytes(&[SHL, ADD]);
    }

    /// Moves `slot` to the next one, back to 0 after the last.
    fn next_slot(&mut self, slot: u32, capacity: u32) {
        self.get(slot);
        self.int(1);
        self.byte(ADD);
        self.get(capacity);
        self.int(1);
        self.bytes(&[SUB, AND]);
        self.set(slot);
    }

    /// Sets `slot` to the slot where the probe for `key` starts.
    fn first_slot(&mut self, key: u32, slot: u32, capacity: u32, is_str: bool, hb: &HelperTable) {
        self.map_hash(key, slot, is_str, hb);
        self.get(capacity);
        self.int(1);
        self.bytes(&[SUB, AND]);
        self.set(slot);
    }

    /// Probes until the key or an empty slot. A quarter of the slots stays empty, so this ends.
    fn map_find(&mut self, key_is_str: bool, hb: &HelperTable) {
        const MAP: u32 = 0;
        const KEY: u32 = 1;
        const CAPACITY: u32 = 2;
        const TABLE: u32 = 3;
        const SLOT: u32 = 4;
        const DELETED: u32 = 5;
        const CONTROL: u32 = 6;
        const ENTRY: u32 = 7;
        self.locals(6, false);
        self.field(MAP, MAP_CAPACITY);
        self.set(CAPACITY);
        self.field(MAP, MAP_TABLE);
        self.set(TABLE);
        self.first_slot(KEY, SLOT, CAPACITY, key_is_str, hb);
        self.int(-1);
        self.set(DELETED);
        self.bytes(&[0x03, EMPTY]);
        self.load_control(TABLE, SLOT);
        self.tee(CONTROL);
        self.bytes(&[0x50, 0x04, EMPTY]); // empty: the key is absent
        self.get(SLOT);
        self.get(DELETED);
        self.get(DELETED);
        self.int(0);
        self.bytes(&[0x53, SELECT]); // the first deleted slot, if any
        self.int(-1);
        self.bytes(&[XOR, 0x0f, END]);
        self.get(CONTROL);
        self.int(MAP_SLOT_OCCUPIED);
        self.bytes(&[0x51, 0x04, EMPTY]);
        self.map_entry(TABLE, CAPACITY, SLOT);
        self.tee(ENTRY);
        self.byte(WRAP);
        self.load(0);
        self.get(KEY);
        if key_is_str {
            self.call_helper(hb, Helper::StrEq);
            self.byte(WRAP);
        } else {
            self.byte(0x51);
        }
        self.bytes(&[0x04, EMPTY]);
        self.get(ENTRY);
        self.bytes(&[0x0f, END]);
        self.byte(0x05); // deleted
        self.get(DELETED);
        self.int(0);
        self.bytes(&[0x53, 0x04, EMPTY]);
        self.get(SLOT);
        self.set(DELETED);
        self.bytes(&[END, END]);
        self.next_slot(SLOT, CAPACITY);
        self.bytes(&[0x0c, 0, END, 0x00]);
    }

    fn map_set(&mut self, key_is_str: bool, hb: &HelperTable) {
        const MAP: u32 = 0;
        const KEY: u32 = 1;
        const VALUE: u32 = 2;
        const SLOT: u32 = 3;
        const TABLE: u32 = 4;
        const ENTRY: u32 = 5;
        const CAPACITY: u32 = 6;
        self.locals(4, false);
        let find = |b: &mut Self, result: u32| {
            b.get(MAP);
            b.get(KEY);
            b.call_helper(hb, Helper::MapFind { key_is_str });
            b.tee(result);
        };
        find(self, ENTRY);
        self.int(0);
        self.bytes(&[0x59, 0x04, EMPTY]); // the key exists
        self.addr(ENTRY);
        self.get(VALUE);
        self.store(8);
        self.bytes(&[0x0f, END]);
        self.get(ENTRY);
        self.int(-1);
        self.byte(XOR);
        self.set(SLOT);
        self.field(MAP, MAP_TABLE);
        self.set(TABLE);
        self.load_control(TABLE, SLOT);
        self.bytes(&[0x50, 0x04, EMPTY]); // an empty slot becomes used
        self.field(MAP, MAP_USED);
        self.int(1);
        self.byte(ADD);
        self.int(4);
        self.byte(MUL);
        self.field(MAP, MAP_CAPACITY);
        self.int(3);
        self.bytes(&[MUL, 0x55, 0x04, EMPTY]); // more than 75% used
        self.get(MAP);
        self.call_helper(hb, Helper::MapGrow { key_is_str });
        find(self, SLOT);
        self.int(-1);
        self.byte(XOR);
        self.set(SLOT);
        self.field(MAP, MAP_TABLE);
        self.set(TABLE);
        self.byte(END);
        self.add_to_field(MAP, MAP_USED, 1);
        self.byte(END);
        self.field(MAP, MAP_CAPACITY);
        self.set(CAPACITY);
        self.store_control(TABLE, SLOT, MAP_SLOT_OCCUPIED);
        self.map_entry(TABLE, CAPACITY, SLOT);
        self.set(ENTRY);
        self.store_entry(ENTRY, KEY, VALUE);
        self.add_to_field(MAP, MAP_LEN, 1);
    }

    fn store_entry(&mut self, entry: u32, key: u32, value: u32) {
        for (offset, local) in [(0, key), (8, value)] {
            self.addr(entry);
            self.get(local);
            self.store(offset);
        }
    }

    fn add_to_field(&mut self, base: u32, offset: u32, delta: i64) {
        self.addr(base);
        self.field(base, offset);
        self.int(delta);
        self.byte(ADD);
        self.store(offset);
    }

    /// Moves every entry to a new table without deleted slots. The capacity doubles when at least
    /// half of it holds entries, otherwise removing the deleted slots makes enough room.
    fn map_grow(&mut self, key_is_str: bool, hb: &HelperTable) {
        const MAP: u32 = 0;
        const OLD_CAPACITY: u32 = 1;
        const OLD_TABLE: u32 = 2;
        const OLD_SLOT: u32 = 3;
        const CAPACITY: u32 = 4;
        const TABLE: u32 = 5;
        const SLOT: u32 = 6;
        const KEY: u32 = 7;
        const VALUE: u32 = 8;
        const ENTRY: u32 = 9;
        self.locals(9, false);
        self.field(MAP, MAP_CAPACITY);
        self.tee(OLD_CAPACITY);
        self.field(MAP, MAP_LEN);
        self.int(2);
        self.byte(MUL);
        self.get(OLD_CAPACITY);
        self.bytes(&[0x59, EXTEND, SHL]);
        self.tee(CAPACITY);
        self.int(1 + MAP_ENTRY_BYTES);
        self.byte(MUL);
        self.call_helper(hb, Helper::Alloc);
        self.set(TABLE);
        // Reused memory is not zero.
        self.bytes(&[0x03, EMPTY]);
        self.map_control(TABLE, SLOT);
        self.int(MAP_SLOT_EMPTY);
        self.store(0);
        self.increment(SLOT, 8);
        self.get(SLOT);
        self.get(CAPACITY);
        self.bytes(&[0x53, 0x0d, 0, END]);
        self.field(MAP, MAP_TABLE);
        self.set(OLD_TABLE);

        self.bytes(&[0x03, EMPTY]);
        self.load_control(OLD_TABLE, OLD_SLOT);
        self.int(MAP_SLOT_OCCUPIED);
        self.bytes(&[0x51, 0x04, EMPTY]);
        self.map_entry(OLD_TABLE, OLD_CAPACITY, OLD_SLOT);
        self.set(ENTRY);
        self.field(ENTRY, 0);
        self.set(KEY);
        self.field(ENTRY, 8);
        self.set(VALUE);
        self.first_slot(KEY, SLOT, CAPACITY, key_is_str, hb);
        self.bytes(&[0x02, EMPTY, 0x03, EMPTY]); // find an empty slot
        self.load_control(TABLE, SLOT);
        self.bytes(&[0x50, 0x0d, 1]);
        self.next_slot(SLOT, CAPACITY);
        self.bytes(&[0x0c, 0, END, END]);
        self.store_control(TABLE, SLOT, MAP_SLOT_OCCUPIED);
        self.map_entry(TABLE, CAPACITY, SLOT);
        self.set(ENTRY);
        self.store_entry(ENTRY, KEY, VALUE);
        self.byte(END);
        self.increment(OLD_SLOT, 1);
        self.get(OLD_SLOT);
        self.get(OLD_CAPACITY);
        self.bytes(&[0x53, 0x0d, 0, END]);

        for (offset, local) in [(MAP_CAPACITY, CAPACITY), (MAP_TABLE, TABLE)] {
            self.addr(MAP);
            self.get(local);
            self.store(offset);
        }
        self.addr(MAP);
        self.field(MAP, MAP_LEN);
        self.store(MAP_USED);
    }

    fn map_remove(&mut self, key_is_str: bool, hb: &HelperTable) {
        const MAP: u32 = 0;
        const KEY: u32 = 1;
        const ENTRY: u32 = 2;
        const TABLE: u32 = 3;
        const SLOT: u32 = 4;
        self.locals(3, false);
        self.get(MAP);
        self.get(KEY);
        self.call_helper(hb, Helper::MapFind { key_is_str });
        self.tee(ENTRY);
        self.int(0);
        self.bytes(&[0x53, 0x04, EMPTY, 0x0f, END]); // the key is absent
        self.field(MAP, MAP_TABLE);
        self.tee(TABLE);
        self.field(MAP, MAP_CAPACITY);
        self.byte(ADD);
        self.set(SLOT); // start of the entries
        self.get(ENTRY);
        self.get(SLOT);
        self.byte(SUB);
        self.int(i64::from(MAP_ENTRY_BYTES.ilog2()));
        self.byte(SHR_U);
        self.set(SLOT);
        self.store_control(TABLE, SLOT, MAP_SLOT_DELETED);
        // The collector scans the table, so a stale pointer would keep its object alive.
        for offset in [0, 8] {
            self.addr(ENTRY);
            self.int(0);
            self.store(offset);
        }
        self.add_to_field(MAP, MAP_LEN, -1);
    }

    fn concat(&mut self, hb: &HelperTable) {
        self.locals(2, false);
        self.field(0, 0);
        self.field(1, 0);
        self.byte(ADD);
        self.tee(2);
        self.int(8);
        self.byte(ADD);
        self.call_helper(hb, Helper::Alloc);
        self.tee(3);
        self.byte(WRAP);
        self.get(2);
        self.store(0);
        for src in [0, 1] {
            self.get(3);
            self.int(8);
            self.byte(ADD);
            if src == 1 {
                self.field(0, 0);
                self.byte(ADD);
            }
            self.get(src);
            self.int(8);
            self.byte(ADD);
            self.field(src, 0);
            self.call_helper(hb, Helper::Copy);
        }
        self.get(3);
    }

    fn str_eq(&mut self) {
        self.locals(1, false);
        self.field(0, 0);
        self.tee(2);
        self.field(1, 0);
        self.bytes(&[0x52, 0x04, EMPTY]);
        self.int(0);
        self.bytes(&[0x0f, END, 0x02, EMPTY, 0x03, EMPTY]);
        self.get(2);
        self.bytes(&[0x50, 0x0d, 1]);
        for src in [0, 1] {
            self.addr(src);
            self.bytes(&[0x2d, 0, 8]);
            self.increment(src, 1);
        }
        self.bytes(&[0x47, 0x04, EMPTY]);
        self.int(0);
        self.bytes(&[0x0f, END]);
        self.increment(2, -1);
        self.bytes(&[0x0c, 0, END, END]);
        self.int(1);
    }

    fn str_contains(&mut self) {
        // params: 0 = haystack, 1 = needle; locals: 2 = limit, 3 = n_len, 4 = i, 5 = j
        self.locals(4, false);
        self.field(1, 0);
        self.tee(3);
        self.bytes(&[0x50, 0x04, EMPTY]); // if n_len == 0 -> return 1
        self.int(1);
        self.bytes(&[0x0f, END]);
        self.field(0, 0);
        self.tee(2);
        self.get(3);
        self.bytes(&[0x54, 0x04, EMPTY]); // if h_len <u n_len -> return 0
        self.int(0);
        self.bytes(&[0x0f, END]);
        self.get(2);
        self.get(3);
        self.byte(SUB);
        self.set(2); // limit = h_len - n_len
        self.bytes(&[0x02, EMPTY, 0x03, EMPTY]); // outer block / loop
        self.int(0);
        self.set(5); // j = 0
        self.bytes(&[0x02, EMPTY, 0x03, EMPTY]); // inner block / loop
        self.get(5);
        self.get(3);
        self.bytes(&[0x51, 0x04, EMPTY]); // if j == n_len -> return 1
        self.int(1);
        self.bytes(&[0x0f, END]);
        self.get(0);
        self.get(4);
        self.byte(ADD);
        self.get(5);
        self.byte(ADD);
        self.byte(WRAP);
        self.bytes(&[0x2d, 0, 8]); // hay[8 + i + j]
        self.get(1);
        self.get(5);
        self.byte(ADD);
        self.byte(WRAP);
        self.bytes(&[0x2d, 0, 8]); // needle[8 + j]
        self.bytes(&[0x47, 0x0d, 1]); // if b1 != b2 -> break inner block
        self.increment(5, 1);
        self.bytes(&[0x0c, 0, END, END]); // continue inner loop; end inner loop/block
        self.get(4);
        self.get(2);
        self.bytes(&[0x51, 0x0d, 1]); // if i == limit -> break outer block
        self.increment(4, 1);
        self.bytes(&[0x0c, 0, END, END]); // continue outer loop; end outer loop/block
        self.int(0);
    }

    fn percent(&mut self) {
        // For v=100a+b and r=100c+d, v*r/100 = a*r + b*c + b*d/100.
        // Only b*d needs rounding. This avoids overflow in the full product.
        self.locals(2, false);
        self.get(0);
        self.get(0);
        self.int(100);
        self.byte(DIV);
        self.get(1);
        self.byte(MUL);
        self.get(0);
        self.int(100);
        self.byte(REM);
        self.tee(3);
        self.get(1);
        self.int(100);
        self.bytes(&[DIV, MUL, ADD]);
        self.get(2);
        self.bytes(&[MUL, ADD]);
        self.get(3);
        self.get(1);
        self.int(100);
        self.bytes(&[REM, MUL]);
        self.get(2);
        self.byte(MUL);
        self.int(50);
        self.byte(ADD);
        self.tee(4);
        self.int(100);
        self.bytes(&[DIV, ADD]);
        self.get(4);
        self.int(100);
        self.byte(REM);
        self.int(0);
        self.bytes(&[0x53, EXTEND, SUB]); // subtract one if the remainder is negative
    }

    fn list_new(&mut self, hb: &HelperTable) {
        self.locals(1, false);
        self.get(0);
        self.int(8);
        self.byte(MUL);
        self.int(24);
        self.byte(ADD);
        self.call_helper(hb, Helper::Alloc);
        self.set(1);
        for offset in [0, 8] {
            self.addr(1);
            self.get(0);
            self.store(offset);
        }
        self.addr(1);
        self.get(1);
        self.int(24);
        self.byte(ADD);
        self.store(16);
        self.get(1);
    }

    fn list_address(&mut self, index: u32) {
        self.field(0, 16);
        self.get(index);
        self.int(8);
        self.bytes(&[MUL, ADD, WRAP]);
    }

    fn list_append(&mut self, hb: &HelperTable) {
        self.locals(2, false);
        self.field(0, 0);
        self.tee(2);
        self.field(0, 8);
        self.bytes(&[0x51, 0x04, EMPTY]);
        // Capacity doubles, and an empty list starts at the minimum.
        self.get(2);
        self.int(2);
        self.byte(MUL);
        self.int(LIST_MIN_CAPACITY);
        self.get(2);
        self.int(LIST_MIN_CAPACITY / 2);
        self.bytes(&[0x59, SELECT]); // length >= minimum / 2
        self.tee(3);
        self.int(8);
        self.byte(MUL);
        self.call_helper(hb, Helper::Alloc);
        self.addr(0);
        self.get(3);
        self.store(8);
        self.tee(3);
        self.field(0, 16);
        self.get(2);
        self.int(8);
        self.byte(MUL);
        self.call_helper(hb, Helper::Copy);
        self.addr(0);
        self.get(3);
        self.store(16);
        self.byte(END);
        self.list_address(2);
        self.get(1);
        self.store(0);
        self.addr(0);
        self.get(2);
        self.int(1);
        self.byte(ADD);
        self.store(0);
    }

    fn list_get(&mut self) {
        self.locals(0, false);
        self.get(1);
        self.field(0, 0);
        self.bytes(&[0x54, 0x04, I64]); // unsigned index < length
        self.list_address(1);
        self.load(0);
        self.byte(0x05);
        self.get(2);
        self.byte(END);
    }

    fn list_take(&mut self, hb: &HelperTable) {
        self.locals(3, false);
        self.field(0, 0);
        self.set(2);
        self.clamp(1, 3, 2, 4, false); // local 3 starts at zero
        self.call_helper(hb, Helper::ListNew);
        self.tee(4);
        self.field(4, 16);
        self.field(0, 16);
        self.field(4, 0);
        self.int(8);
        self.byte(MUL);
        self.call_helper(hb, Helper::Copy);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::backend::x86_64::tests::{EXPECTED, SPAWN, example};
    use std::io::Write;
    use std::process::{Command, Stdio};

    fn run(bytes: &[u8], ir: &IrProgram, proof: &str) -> std::process::Output {
        let js = r#"
const bytes = require('node:fs').readFileSync(0);
const mod = new WebAssembly.Module(bytes);
const assert = require('node:assert/strict');
const [proof, prints, ...names] = process.argv.slice(1);
const printImport = {module:'env', name:'print_str', kind:'function'};
assert.deepEqual(WebAssembly.Module.imports(mod), prints === 'true' ? [printImport] : []);
const sections = WebAssembly.Module.customSections(mod, 'clarity.proof');
assert.deepEqual(sections.map(s => Buffer.from(s).toString()), proof ? [proof] : []);
assert.deepEqual(WebAssembly.Module.exports(mod).map(e => e.name).sort(), ['memory', ...names].sort());
let instance;
WebAssembly.instantiate(mod, {env: {
    print_str(ptr, len) {
        process.stdout.write(new Uint8Array(instance.exports.memory.buffer, ptr, len));
        process.stdout.write('\n');
    }
}}).then(value => {
    instance = value;
    instance.exports.main();
});
"#;
        let prints = ir
            .functions
            .iter()
            .flat_map(|f| &f.blocks)
            .flat_map(|block| &block.insts)
            .any(|inst| matches!(inst, IrInst::Print { .. }));
        let guard = SPAWN.lock().unwrap();
        let mut child = Command::new("node")
            .args(["-e", js, proof, &prints.to_string()])
            .args(
                ir.functions
                    .iter()
                    .filter(|f| !f.is_handler_thunk)
                    .map(|f| &f.name),
            )
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        drop(guard);
        child.stdin.take().unwrap().write_all(bytes).unwrap();
        child.wait_with_output().unwrap()
    }

    #[test]
    fn wasm_runtime_cases() {
        use crate::backend::x86_64::tests::{RUNTIME_OUTPUT, runtime_cases};
        let ir = runtime_cases();
        let bytes = compile_wasm(&ir, None).unwrap();
        let output = run(&bytes, &ir, "");
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(String::from_utf8(output.stdout).unwrap(), RUNTIME_OUTPUT);
    }

    #[test]
    fn wasm_bounds() {
        use crate::backend::x86_64::tests::checked_index;
        for index in [-1, 0, 1] {
            let ir = checked_index(index);
            let bytes = compile_wasm(&ir, None).unwrap();
            let output = run(&bytes, &ir, "");
            assert_eq!(output.status.success(), index == 0, "{output:?}");
            if index != 0 {
                assert!(
                    String::from_utf8_lossy(&output.stderr).contains("RuntimeError: unreachable")
                );
            }
        }
    }

    #[test]
    fn malformed_custom_sections() {
        for tail in [
            &[0, 0x80][..],
            &[0, 0xff, 0xff, 0xff, 0xff, 16],
            &[0, 2, 3, 1],
        ] {
            let bytes = [MAGIC, tail].concat();
            assert_eq!(read_wasm_proof_certificate(&bytes), None);
        }
    }

    #[test]
    fn wasm_example_with_proof() {
        let ir = example();
        let bytes = compile_wasm(&ir, Some(b"wasm-proof")).unwrap();
        eprintln!("Wasm with proof {} bytes", bytes.len());
        assert_eq!(
            read_wasm_proof_certificate(&bytes),
            Some(b"wasm-proof".to_vec())
        );
        let plain = compile_wasm(&ir, None).unwrap();
        eprintln!("Wasm {} bytes", plain.len());
        assert_eq!(read_wasm_proof_certificate(&plain), None);
        let output = run(&bytes, &ir, "wasm-proof");
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(output.stdout, EXPECTED.as_bytes());
    }

    #[test]
    fn wasm_structured_loops_and_arena_reclamation() {
        use crate::backend::x86_64::tests::source;
        let ir = source(
            r#"
record Pair {
    x: Integer
    y: Integer
}

pure function allocTemp(i: Integer) returns Integer {
    let p = Pair { x: i, y: i * 2 }
    return p.x + p.y
}

pure function spin(n: Integer) returns Integer {
    mutable a = 1
    mutable b = 2
    mutable c = 3
    mutable i = 0
    while i < n {
        set a to a + b * 3 - c
        set b to b + a - i
        set c to c + 1
        set i to i + 1
    }
    return a + b + c
}

pure function fib(n: Integer) returns Integer {
    if n <= 1 {
        return n
    }
    return fib(n - 1) + fib(n - 2)
}

function main() {
    mutable total = 0
    mutable k = 0
    while k < 200000 {
        set total to total + allocTemp(k)
        set k to k + 1
    }
    print("{total} {spin(1000)} {fib(25)}")
}
"#,
        );
        // Verify structured fast-path AND arena reclamation triggered on these functions!
        let alloc_fn = ir.functions.iter().find(|f| f.name == "allocTemp").unwrap();
        assert!(
            can_reclaim_arena(alloc_fn),
            "allocTemp should reclaim arena"
        );
        let spin_fn = ir.functions.iter().find(|f| f.name == "spin").unwrap();
        assert!(
            try_structure_function(spin_fn).is_some(),
            "spin should use structured loop"
        );
        let fib_fn = ir.functions.iter().find(|f| f.name == "fib").unwrap();
        assert!(
            try_structure_function(fib_fn).is_some(),
            "fib should use structured if/else"
        );

        let bytes = compile_wasm(&ir, None).unwrap();
        let output = run(&bytes, &ir, "");
        assert!(
            output.status.success(),
            "wasm failed:\n{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let stdout = String::from_utf8(output.stdout).unwrap();
        // sum_{k=0}^{199999} 3*k = 3 * 199999 * 200000 / 2 = 59999700000, fib(25) = 75025
        assert!(
            stdout.starts_with("59999700000 ") && stdout.ends_with(" 75025\n"),
            "unexpected wasm stdout: {stdout}"
        );
    }

    #[test]
    fn wasm_escaping_heap_gc_reclaims_long_lived_loop() {
        use crate::backend::x86_64::tests::source;
        let ir = source(
            r#"
record Pair {
    x: Integer
    y: Integer
}

function makePair(i: Integer) returns Pair {
    return Pair { x: i, y: i * 2 }
}

function main() {
    let kept = Pair { x: 42, y: 84 }
    mutable latest = Pair { x: 0, y: 0 }
    mutable label = "init"
    mutable i = 0
    while i < 80000 {
        set latest to makePair(i)
        set label to "k:{i}"
        set i to i + 1
    }
    print("{kept.x}:{latest.x}:{latest.y}:{label}")
}
"#,
        );
        let bytes = compile_wasm(&ir, None).unwrap();
        let js = r#"
const bytes = require('node:fs').readFileSync(0);
const mod = new WebAssembly.Module(bytes);
let instance;
let out = '';
WebAssembly.instantiate(mod, {env: {
    print_str(ptr, len) {
        out += Buffer.from(instance.exports.memory.buffer, ptr, len).toString('utf8') + '\n';
    }
}}).then(v => {
    instance = v;
    instance.exports.main();
    const memBytes = instance.exports.memory.buffer.byteLength;
    process.stdout.write(out + 'MEM=' + memBytes + '\n');
});
"#;
        let guard = SPAWN.lock().unwrap();
        let mut child = Command::new("node")
            .args(["-e", js])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        drop(guard);
        child.stdin.take().unwrap().write_all(&bytes).unwrap();
        let output = child.wait_with_output().unwrap();
        assert!(
            output.status.success(),
            "wasm GC test failed:\n{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let stdout = String::from_utf8(output.stdout).unwrap();
        let mut lines = stdout.lines();
        assert_eq!(lines.next(), Some("42:79999:159998:k:79999"));
        let mem_line = lines.next().expect("MEM line");
        let mem_bytes: usize = mem_line.strip_prefix("MEM=").unwrap().parse().unwrap();
        // 80,000 escaping Pairs + 80,000 Strings + 80,000 IntToStr buffers (~10+ MiB without GC)
        // must stay well under 2 MiB with mark-sweep reclamation active.
        assert!(
            mem_bytes <= 2 * 1024 * 1024,
            "Wasm linear memory grew to {mem_bytes} bytes; GC did not reclaim escaping heap"
        );
    }

    #[test]
    fn wasm_stdlib_host_imports_work_end_to_end() {
        use crate::backend::x86_64::tests::source;
        let ir = source(
            r#"
function main() {
    let t1 = clockMs()
    writeFile("demo.txt", "hello from wasm stdlib")
    let data = readFile("demo.txt")
    let served = serveHttpOnce(8080, data)
    let t2 = clockMs()
    print("{data}|{served}|{t2 >= t1}")
}
"#,
        );
        let bytes = compile_wasm(&ir, None).unwrap();
        let js = r#"
const bytes = require('node:fs').readFileSync(0);
const mod = new WebAssembly.Module(bytes);
const assert = require('node:assert/strict');
const impNames = WebAssembly.Module.imports(mod).map(i => i.name).sort();
assert.deepEqual(impNames, ['clock_ms', 'print_str', 'read_file', 'serve_http_once', 'write_file']);
let instance;
const vfs = new Map();
let tick = 1000n;
WebAssembly.instantiate(mod, {env: {
    print_str(ptr, len) {
        process.stdout.write(Buffer.from(instance.exports.memory.buffer, ptr, len).toString('utf8') + '\n');
    },
    write_file(pp, pl, dp, dl) {
        const mem = new Uint8Array(instance.exports.memory.buffer);
        const path = Buffer.from(mem.subarray(pp, pp + pl)).toString('utf8');
        const data = Buffer.from(mem.subarray(dp, dp + dl));
        vfs.set(path, data);
    },
    read_file(pp, pl, bp, cap) {
        const mem = new Uint8Array(instance.exports.memory.buffer);
        const path = Buffer.from(mem.subarray(pp, pp + pl)).toString('utf8');
        const data = vfs.get(path) || Buffer.alloc(0);
        const n = Math.min(data.length, cap);
        mem.set(data.subarray(0, n), bp);
        return n;
    },
    clock_ms() {
        tick += 5n;
        return tick;
    },
    serve_http_once(port, bp, bl) {
        const mem = new Uint8Array(instance.exports.memory.buffer);
        const body = Buffer.from(mem.subarray(bp, bp + bl)).toString('utf8');
        return port + BigInt(body.length);
    }
}}).then(v => {
    instance = v;
    instance.exports.main();
});
"#;
        let guard = SPAWN.lock().unwrap();
        let mut child = Command::new("node")
            .args(["-e", js])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        drop(guard);
        child.stdin.take().unwrap().write_all(&bytes).unwrap();
        let output = child.wait_with_output().unwrap();
        assert!(
            output.status.success(),
            "wasm stdlib test failed:\n{}",
            String::from_utf8_lossy(&output.stderr)
        );
        // 8080 + len("hello from wasm stdlib") (22) = 8102
        assert_eq!(
            String::from_utf8(output.stdout).unwrap(),
            "hello from wasm stdlib|8102|true\n"
        );
    }

    fn run_foreign(ir: &IrProgram, js: &str) {
        let bytes = compile_wasm(ir, None).unwrap();
        let guard = SPAWN.lock().unwrap();
        let mut child = Command::new("node")
            .args(["-e", js])
            .stdin(Stdio::piped())
            .spawn()
            .unwrap();
        drop(guard);
        child.stdin.take().unwrap().write_all(&bytes).unwrap();
        assert!(child.wait().unwrap().success());
    }

    #[test]
    fn wasm_structs_and_callbacks() {
        let point = C::Struct(vec![C::Int, C::Int]);
        let flagged = C::Struct(vec![C::Bool, C::Int, C::Str]);
        let vector = C::Struct(vec![C::Float; 3]);
        let identity = |ty| {
            (
                vec![ty],
                Body {
                    types: vec![ty],
                    insts: vec![],
                },
                VReg(0),
            )
        };
        let mut ir = exporting(vec![
            identity(INT),
            identity(PTR),
            one(&[INT], PTR, |dst| IrInst::AllocRecord {
                dst,
                fields: vec![VReg(0); 2],
            }),
        ]);
        let mut body = Body::default();
        for (name, ty) in [
            ("point", point.clone()),
            ("flagged", flagged.clone()),
            ("vector", vector),
            ("nested", C::Struct(vec![C::Ptr, point.clone(), C::Bool])),
        ] {
            let input = body.emit(PTR, |dst| IrInst::CCall {
                dst: Some(dst),
                library: "demo".into(),
                symbol: name.into(),
                arg_types: vec![],
                args: vec![],
                ret_type: PTR,
                c_arg_types: vec![],
                c_ret_type: Some(ty.clone()),
                variadic_fixed: None,
            });
            let output = body.emit(PTR, |dst| IrInst::CCall {
                dst: Some(dst),
                library: "demo".into(),
                symbol: format!("copy_{name}"),
                arg_types: vec![PTR],
                args: vec![input],
                ret_type: PTR,
                c_arg_types: vec![ty.clone()],
                c_ret_type: Some(ty),
                variadic_fixed: None,
            });
            body.insts.push(IrInst::CCall {
                dst: None,
                library: "demo".into(),
                symbol: format!("check_{name}"),
                arg_types: vec![PTR],
                args: vec![output],
                ret_type: IrType::Void,
                c_arg_types: vec![],
                c_ret_type: None,
                variadic_fixed: None,
            });
        }
        let mut args = vec![];
        let mut types = vec![];
        for (id, arg, ret) in [
            (0, C::Int, C::Int),
            (1, flagged.clone(), flagged),
            (2, C::Int, point),
            (0, C::Int, C::Int),
        ] {
            let params = vec![arg];
            args.push(body.emit(PTR, |dst| IrInst::CCallbackPtr {
                dst,
                func: FuncId(id),
                param_types: params.clone(),
                ret_type: ret.clone(),
            }));
            types.push(C::Callback {
                params,
                ret: Box::new(ret),
            });
        }
        body.insts.push(IrInst::CCall {
            dst: None,
            library: "demo".into(),
            symbol: "callbacks".into(),
            arg_types: vec![PTR; 4],
            args,
            ret_type: IrType::Void,
            c_arg_types: types,
            c_ret_type: None,
            variadic_fixed: None,
        });
        let main = &mut ir.functions[ir.entry.unwrap().0 as usize];
        main.vreg_types = body.types;
        main.blocks[0].insts = body.insts;
        run_foreign(
            &ir,
            r#"
const assert=require('node:assert/strict');
const mod=new WebAssembly.Module(require('node:fs').readFileSync(0));
const buf=()=>Buffer.from(e.memory.buffer);
const ints=p=>[buf().readBigInt64LE(p),buf().readBigInt64LE(p+8)];
const flag=p=>{
    assert.equal(buf()[p],1);
    assert.deepEqual(buf().subarray(p+1,p+8),Buffer.alloc(7));
    assert.equal(buf().readBigInt64LE(p+8),-17n);
    const q=buf().readUInt32LE(p+16);
    assert.equal(buf().toString('utf8',q,q+3),'ok\0');
};
let checks=0;
const demo={
    point(p){buf().writeBigInt64LE(8n,p);buf().writeBigInt64LE(-3n,p+8)},
    flagged(p){const q=e.clarity_alloc(3);buf().write('ok\0',q);buf()[p]=7;
        buf().writeBigInt64LE(-17n,p+8);buf().writeUInt32LE(q,p+16)},
    vector(p){[1.25,-2,3].forEach((x,i)=>buf().writeDoubleLE(x,p+i*8))},
    nested(p){buf().writeUInt32LE(0xf0123456,p);demo.point(p+8);buf()[p+24]=2},
    copy_nested(r,p){
        assert.equal(buf().readUInt32LE(p),0xf0123456);
        assert.deepEqual(ints(p+8),[8n,-3n]);
        assert.equal(buf()[p+24],1);
        buf().copy(buf(),r,p,p+32);
    },
    check_nested(p){
        assert.equal(buf().readBigUInt64LE(p),0xf0123456n);
        assert.deepEqual(ints(Number(buf().readBigUInt64LE(p+8))),[8n,-3n]);
        checks++;
    },
    copy_point(r,p){assert.deepEqual(ints(p),[8n,-3n]);buf().copy(buf(),r,p,p+16)},
    copy_flagged(r,p){flag(p);buf().copy(buf(),r,p,p+24)},
    copy_vector(r,p){assert.deepEqual([0,8,16].map(i=>buf().readDoubleLE(p+i)),[1.25,-2,3]);buf().copy(buf(),r,p,p+24)},
    check_point(p){assert.deepEqual(ints(p),[8n,-3n]);checks++},
    check_vector(p){assert.equal(buf().readDoubleLE(p),1.25);checks++},
    check_flagged(p){assert.equal(buf().readBigInt64LE(p+8),-17n);checks++},
    callbacks(a,b,c,d){
        const t=e.__indirect_function_table;
        assert.equal(t.get(0),null);assert.equal(a,d);assert.equal(t.get(a)(19n),19n);
        const p=e.clarity_alloc(24),r=e.clarity_alloc(24);
        demo.flagged(p);buf().fill(255,r,r+24);
        t.get(b)(r,p);flag(r);
        t.get(c)(r,42n);assert.deepEqual(ints(r),[42n,42n]);checks++;
    }
};
const e=new WebAssembly.Instance(mod,{demo}).exports;
e.main();assert.equal(checks,5);
"#,
        );
    }

    #[test]
    fn wasm_variadic_memory() {
        use IrType::{Float, Int, Ptr, Str};
        let mut b = Body::default();
        let tag = b.int(42);
        let call = |b: &mut Body, tail: &[(VReg, C)]| {
            let args: Vec<_> = std::iter::once(tag)
                .chain(tail.iter().map(|x| x.0))
                .collect();
            let arg_types = args.iter().map(|v| b.types[v.0 as usize]).collect();
            b.emit(Ptr, |dst| IrInst::CCall {
                library: "demo".into(),
                symbol: "probe".into(),
                dst: Some(dst),
                args,
                arg_types,
                ret_type: Ptr,
                c_arg_types: std::iter::once(C::Int)
                    .chain(tail.iter().map(|x| x.1.clone()))
                    .collect(),
                c_ret_type: None,
                variadic_fixed: Some(1),
            })
        };
        let ptr = call(&mut b, &[]);
        let float = b.float(-3.25);
        let word = b.int(0x636261);
        let byte = b.int(0x1ff);
        let mut roundtrip = |val, ty, width| {
            b.insts.push(IrInst::CMemWrite { ptr, val, width });
            b.emit(ty, |dst| IrInst::CMemRead { dst, ptr, width })
        };
        let f = roundtrip(float, Float, CMemWidth::F64);
        let i = roundtrip(word, Int, CMemWidth::I64);
        let text = b.emit(Str, |dst| IrInst::CReadCStr { dst, ptr });
        call(&mut b, &[(i, C::Int), (text, C::Str)]);
        b.insts.push(IrInst::CMemWrite {
            ptr,
            val: byte,
            width: CMemWidth::U8,
        });
        let u = b.emit(Int, |dst| IrInst::CMemRead {
            dst,
            ptr,
            width: CMemWidth::U8,
        });
        let record = b.emit(Ptr, |dst| IrInst::AllocRecord {
            dst,
            fields: vec![ptr, u],
        });
        call(
            &mut b,
            &[
                (ptr, C::Ptr),
                (f, C::Float),
                (ptr, C::Struct(vec![])),
                (record, C::Struct(vec![C::Ptr, C::Int])),
            ],
        );
        run_foreign(
            &main_with(b.types, b.insts),
            r#"
const assert = require('node:assert/strict');
const mod = new WebAssembly.Module(require('node:fs').readFileSync(0));
assert.deepEqual(WebAssembly.Module.imports(mod).map(x=>x.name), ['probe']);
let count = 0, ptr;
const e = new WebAssembly.Instance(mod, {demo: {probe(tag, p) {
    assert.equal(arguments.length, 2);
    assert.equal(tag, 42n);
    if (++count === 1) {
        assert.equal(p, 0);
        ptr = e.clarity_alloc(16) + 1;
        return ptr;
    }
    const m = Buffer.from(e.memory.buffer);
    assert.equal(p % 8, 0);
    if (count === 2) {
        assert.equal(m.readBigInt64LE(p), 0x636261n);
        const s = m.readUInt32LE(p+8);
        assert.equal(m.toString('utf8', s, s+4), 'abc\0');
    } else {
        assert.equal(m.readBigInt64LE(ptr), 0x6362ffn);
        assert.equal(m.readUInt32LE(p), ptr);
        assert.equal(m.readDoubleLE(p+8), -3.25);
        assert.equal(m.readUInt32LE(p+16), ptr);
        assert.equal(m.readBigInt64LE(p+24), 255n);
    }
    return ptr;
}}}).exports;
e.main();
assert.equal(count, 3);
"#,
        );
    }

    #[test]
    fn wasm_foreign_c_abi() {
        use IrType::*;
        let mut body = Body::default();
        let mut values = vec![
            body.int(-42),
            body.emit(Float, |dst| IrInst::ConstFloat {
                dst,
                bits: 2.5f64.to_bits(),
            }),
            body.int(3),
            body.emit(Str, |dst| IrInst::ConstStr { dst, str_id: 0 }),
            body.int(123),
        ];
        let types = vec![Int, Float, Bool, Str, Ptr];
        for (i, symbol) in ["whole", "decimal", "flag", "text", "pointer"]
            .into_iter()
            .enumerate()
        {
            let ty = types[i];
            let arg = values[i];
            values[i] = body.emit(ty, |dst| IrInst::CCall {
                library: "demo".into(),
                symbol: symbol.into(),
                arg_types: vec![ty],
                ret_type: ty,
                c_arg_types: Vec::new(),
                c_ret_type: None,
                variadic_fixed: None,
                args: vec![arg],
                dst: Some(dst),
            });
        }
        for _ in 0..2 {
            body.insts.push(IrInst::CCall {
                library: "demo".into(),
                symbol: "sink".into(),
                arg_types: types.clone(),
                ret_type: Void,
                c_arg_types: Vec::new(),
                c_ret_type: None,
                variadic_fixed: None,
                args: values.clone(),
                dst: None,
            });
        }
        let mut ir = main_with(body.types, body.insts);
        ir.strings = vec!["café".into()];
        run_foreign(
            &ir,
            r#"
const assert = require('node:assert/strict');
const mod = new WebAssembly.Module(require('node:fs').readFileSync(0));
assert.equal(WebAssembly.Module.imports(mod).length,6);
let count=0;
function text(p) {
    const b=Buffer.from(e.memory.buffer);
    return b.toString('utf8',p,b.indexOf(0,p));
}
const e=new WebAssembly.Instance(mod,{demo:{
    whole:x=>x+1n, decimal:x=>x/2, flag(x){assert.equal(x,1n);return -3n},
    pointer:x=>x+2,
    text(p){
        assert.equal(text(p),'café');
        const q=e.clarity_alloc(90000);
        Buffer.from(e.memory.buffer).write('世界\0',q);
        return q;
    },
    sink(i,f,b,p,a){
        assert.deepEqual([i,f,b,text(p),a],[-41n,1.25,1n,'世界',125]);
        count++;
    }
}}).exports;
e.main();
assert.equal(count,2);
"#,
        );
    }

    #[test]
    fn wasm_foreign_host_packets() {
        let mut body = Body::default();
        for n in 0..=17 {
            let kind = HostValKind::from_u8(n).unwrap();
            let (module, func) = match kind {
                HostValKind::ResultStr => ("clarity:json", "compact"),
                HostValKind::Str => ("clarity:data", "blake3"),
                HostValKind::Int => ("clarity:sql", "openMemory"),
                _ => ("fixture", "read"),
            };
            let args = if module == "clarity:data" || module == "clarity:json" {
                vec![body.emit(IrType::Str, |dst| IrInst::ConstStr { dst, str_id: 0 })]
            } else {
                vec![]
            };
            let v = body.emit(IrType::Ptr, |dst| IrInst::HostStdCall {
                dst: Some(dst),
                module: module.into(),
                func: func.into(),
                arg_kinds: vec![HostValKind::Str; args.len()],
                ret_kind: kind,
                args,
            });
            let compress = kind == HostValKind::Str;
            body.insts.push(IrInst::HostStdCall {
                dst: None,
                module: if compress {
                    "clarity:compress"
                } else {
                    "fixture"
                }
                .into(),
                func: if compress { "zstdText" } else { "write" }.into(),
                arg_kinds: vec![kind],
                ret_kind: if compress { kind } else { HostValKind::Void },
                args: vec![v],
            });
        }
        let mut ir = main_with(body.types, body.insts);
        ir.strings = vec!["{}".into()];
        run_foreign(
            &ir,
            r#"
const assert=require('node:assert/strict');
const mod=new WebAssembly.Module(require('node:fs').readFileSync(0));
assert.deepEqual(WebAssembly.Module.imports(mod),[{module:'clarity_host',name:'call',kind:'function'}]);
const cat=(...parts)=>Buffer.concat(parts.map(p=>Buffer.from(p)));
function u32(n){const b=Buffer.alloc(4);b.writeUInt32LE(n);return b}
function str(s){return cat(u32(Buffer.byteLength(s)),Buffer.from(s))}
const strVal=str('é\0x'), list=cat(u32(2),strVal,str(''));
const int=Buffer.alloc(8,255), flag=Buffer.from([1,0,0,0,0,0,0,0]);
const float=Buffer.alloc(8);float.writeDoubleLE(-1.25);
const values=[[],int,float,flag,strVal,list,cat(u32(1),int),int,cat(u32(1),int),
    cat(u32(1),list),cat([0],strVal),[1],cat([0],int),cat([0],float),cat([0],flag),
    cat([0],strVal),cat([0],list),cat([0,0],strVal)];
let calls=0,fail=false;
const e=new WebAssembly.Instance(mod,{clarity_host:{call(p,n){
    const k=calls>>1,write=calls++%2;
    const [m,f]=write?(k===4?['clarity:compress','zstdText']:['fixture','write']):
        ({1:['clarity:sql','openMemory'],4:['clarity:data','blake3'],15:['clarity:json','compact']}[k]||['fixture','read']);
    const args=write?cat([1,k],values[k]):[4,15].includes(k)?cat([1,4],str('{}')):[0];
    const expected=cat(str(m),str(f),[write&&k!==4?0:k],args);
    assert.deepEqual(Buffer.from(e.memory.buffer,p,n),expected);
    const reply=cat([fail?1:0],write&&k!==4?[]:values[k]);
    const q=e.clarity_alloc(reply.length);
    Buffer.from(e.memory.buffer).set(reply,q);
    return q;
}}}).exports;
e.main();
assert.equal(calls,36);
calls=0;
values[10]=[1];
values[17]=cat([1],str('oops'));
e.main();
assert.equal(calls,36);
calls=0;fail=true;
assert.throws(()=>e.main(),WebAssembly.RuntimeError);
"#,
        );
    }

    fn run_ok(ir: &IrProgram) -> String {
        let output = run(&compile_wasm(ir, None).unwrap(), ir, "");
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        String::from_utf8(output.stdout).unwrap()
    }

    /// Replaces the body of `main` with straight-line instructions.
    fn main_with(vreg_types: Vec<IrType>, insts: Vec<IrInst>) -> IrProgram {
        let mut ir = crate::backend::x86_64::tests::source("function main() {}");
        let f = &mut ir.functions[ir.entry.unwrap().0 as usize];
        f.vreg_types = vreg_types;
        f.blocks[0].insts = insts;
        ir
    }

    #[derive(Default)]
    struct Body {
        types: Vec<IrType>,
        insts: Vec<IrInst>,
    }

    impl Body {
        fn emit(&mut self, ty: IrType, inst: impl FnOnce(VReg) -> IrInst) -> VReg {
            let dst = VReg(self.types.len() as u32);
            self.types.push(ty);
            self.insts.push(inst(dst));
            dst
        }
        fn int(&mut self, value: i64) -> VReg {
            self.emit(IrType::Int, |dst| IrInst::ConstInt { dst, value })
        }
        fn float(&mut self, value: f64) -> VReg {
            let bits = value.to_bits();
            self.emit(IrType::Float, |dst| IrInst::ConstFloat { dst, bits })
        }
        fn compare(&mut self, op: IrBinOp, lhs: VReg, rhs: VReg) -> VReg {
            self.emit(IrType::Bool, |dst| IrInst::BinOp { dst, op, lhs, rhs })
        }
        fn select(&mut self, cond: VReg, then_val: VReg, else_val: VReg) -> VReg {
            self.emit(IrType::Int, |dst| IrInst::Select {
                dst,
                cond,
                then_val,
                else_val,
            })
        }
        fn print_int(&mut self, val: VReg) {
            let val = self.emit(IrType::Str, |dst| IrInst::IntToStr { dst, val });
            self.insts.push(IrInst::Print { val });
        }
        fn print_float(&mut self, val: VReg) {
            let val = self.emit(IrType::Str, |dst| IrInst::FloatToStr { dst, val });
            self.insts.push(IrInst::Print { val });
        }
        /// Prints twice, so the text needs a string.
        fn print_float_string(&mut self, val: VReg) {
            let val = self.emit(IrType::Str, |dst| IrInst::FloatToStr { dst, val });
            self.insts
                .extend([IrInst::Print { val }, IrInst::Print { val }]);
        }
        fn program(self) -> IrProgram {
            main_with(self.types, self.insts)
        }
    }

    #[test]
    fn wasm_select_fuses_single_use_comparisons() {
        const INT_GE: u8 = 0x59;
        let mut body = Body::default();
        for lhs in [4, 5, 6] {
            let (lhs, rhs) = (body.int(lhs), body.int(5));
            let cond = body.compare(IrBinOp::Gte, lhs, rhs);
            let (yes, no) = (body.int(100), body.int(-100));
            let picked = body.select(cond, yes, no);
            body.print_int(picked);
        }
        for lhs in [1.5, 2.5, f64::NAN] {
            let (lhs, rhs) = (body.float(lhs), body.float(2.0));
            let cond = body.compare(IrBinOp::Lt, lhs, rhs);
            let (yes, no) = (body.int(1), body.int(0));
            let picked = body.select(cond, yes, no);
            body.print_int(picked);
        }
        let ir = body.program();
        let bytes = compile_wasm(&ir, None).unwrap();
        for opcode in [INT_GE, F64_LT] {
            assert!(bytes.windows(2).any(|w| w == [opcode, SELECT]));
            assert!(!bytes.windows(3).any(|w| w == [opcode, EXTEND, WRAP]));
        }
        assert_eq!(run_ok(&ir), "-100\n100\n100\n1\n0\n0\n");
    }

    #[test]
    fn wasm_select_reuses_shared_conditions() {
        let mut body = Body::default();
        let (one, two) = (body.int(1), body.int(2));
        let cond = body.compare(IrBinOp::Lt, one, two);
        let first = body.select(cond, one, two);
        let second = body.select(cond, two, one);
        body.print_int(first);
        body.print_int(second);
        assert_eq!(run_ok(&body.program()), "1\n2\n");
    }

    /// The fused comparison is evaluated later, so a slot write in between must not leak into it.
    #[test]
    fn wasm_select_comparison_keeps_the_slot_value_it_read() {
        let mut body = Body::default();
        let slot = SlotId(0);
        let old = body.int(1);
        body.insts.push(IrInst::StoreSlot { slot, val: old });
        let loaded = body.emit(IrType::Int, |dst| IrInst::LoadSlot { dst, slot });
        let limit = body.int(5);
        let cond = body.compare(IrBinOp::Lt, loaded, limit);
        let new = body.int(99);
        body.insts.push(IrInst::StoreSlot { slot, val: new });
        let (yes, no) = (body.int(10), body.int(20));
        let picked = body.select(cond, yes, no);
        body.print_int(picked);
        let mut ir = body.program();
        ir.functions[ir.entry.unwrap().0 as usize].slots = vec![("x".into(), IrType::Int)];
        assert_eq!(run_ok(&ir), "10\n");
    }

    #[test]
    fn wasm_float_programs() {
        let ir = crate::backend::x86_64::tests::source(
            r#"
pure function area(r: Float) returns Float {
    return 3.14 * r * r
}

pure function label(x: Float) returns Text {
    if x < 1.0 {
        return "below"
    }
    return "not below"
}

function main() {
    let half = 0.5
    print("{3.14} {-half} {42.0} {0.0} {-0.0}")
    print("{1.5 + 2.25} {1.5 - 2.25} {1.5 * 2.25} {4.5 / 1.5} {1.0 / 3.0}")
    print("{1.0 < 2.0} {1.0 > 2.0} {2.0 <= 2.0} {2.0 >= 2.5} {-1.0 == 1.0} {-1.0 != 1.0}")
    print("{area(2.0)} {clamp -2.5 between -1.5 and 3.0} {clamp -1.0 between -1.5 and 3.0}")
    let nan = 0.0 / 0.0
    print("{nan} {nan == nan} {nan != nan} {label(nan)} {label(0.5)}")
    mutable x = nan
    while x < 1.0 {
        print("a NaN comparison entered the loop")
        set x to 2.0
    }
    mutable steps = 0
    mutable y = 0.0
    while y < 1.0 {
        set y to y + 0.25
        set steps to steps + 1
    }
    print("{steps} {y}")
}
"#,
        );
        assert_eq!(
            run_ok(&ir),
            concat!(
                "3.14 -0.5 42 0 0\n",
                "3.75 -0.75 3.375 3 0.333333\n",
                "true false true false false true\n",
                "12.56 -1.5 -1\n",
                "NaN false true not below below\n",
                "4 1\n"
            )
        );
    }

    /// Independent model of the cross-backend `FloatToStr` contract.
    fn expected_float_text(x: f64) -> String {
        if x.is_nan() {
            return "NaN".into();
        }
        if x.is_infinite() {
            return if x > 0.0 { "Inf" } else { "-Inf" }.into();
        }
        let sign = if x < 0.0 { "-" } else { "" };
        if x.abs() >= FLOAT_FRACTION_LIMIT {
            return (x as i64).to_string();
        }
        let scaled = (x.abs() * 1_000_000.0 + 0.5) as i64;
        let text = format!("{sign}{}.{:06}", scaled / 1_000_000, scaled % 1_000_000);
        text.trim_end_matches('0').trim_end_matches('.').to_string()
    }

    #[test]
    fn wasm_float_to_str_matches_the_contract() {
        let mut values = vec![
            0.1,
            0.000001,
            0.0000004,
            0.0000005,
            -0.0000001,
            0.999_999_9,
            1.000001,
            100.25,
            1_000_000.0,
            1e15,
            1e300,
            f64::MIN_POSITIVE,
            f64::MAX,
            FLOAT_FRACTION_LIMIT,
            FLOAT_FRACTION_LIMIT.next_down(),
            8_999_999_999_999.123,
            9_223_372_036_854_775_808.0,
            f64::INFINITY,
            f64::NAN,
        ];
        // Deterministic spread over magnitudes from 2^-30 to 2^70.
        let mut state = 7u64;
        for i in 0..200 {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1);
            values
                .push((1.0 + (state >> 12) as f64 / (1u64 << 52) as f64) * 2f64.powi(i % 100 - 30));
        }
        let mut body = Body::default();
        let mut expected = String::new();
        for value in values.into_iter().flat_map(|v| [v, -v]) {
            let val = body.float(value);
            body.print_float(val);
            body.print_float_string(val);
            expected += &format!("{0}\n{0}\n{0}\n", expected_float_text(value));
        }
        assert_eq!(run_ok(&body.program()), expected);
    }

    #[test]
    fn wasm_prints_floats_from_the_fixed_buffer_without_a_heap() {
        let cases = [
            (0.0, "0"),
            (-0.0, "0"),
            (1.0, "1"),
            (-1.0, "-1"),
            (44113775.723905, "44113775.723905"),
            (-0.000001, "-0.000001"),
            (1234567890123.5, "1234567890123.500032"), // scaling by 10^6 rounds above 2^53
            (-8_999_999_999_999.123, "-8999999999999.123456"), // longest text with decimals
            (9e15, "9000000000000000"),
            (f64::MIN, "-9223372036854775808"),
            (f64::NAN, "NaN"),
            (f64::INFINITY, "Inf"),
            (f64::NEG_INFINITY, "-Inf"),
        ];
        let mut direct = Body::default();
        let mut through_string = Body::default();
        for (value, _) in cases {
            let val = direct.float(value);
            direct.print_float(val);
            let val = through_string.float(value);
            through_string.print_float_string(val);
        }
        let (direct, through_string) = (direct.program(), through_string.program());
        let expected: String = cases.iter().map(|(_, text)| format!("{text}\n")).collect();
        let twice: String = cases
            .iter()
            .map(|(_, text)| format!("{text}\n{text}\n"))
            .collect();
        assert_eq!(run_ok(&direct), expected);
        assert_eq!(run_ok(&through_string), twice);

        let mut one = Body::default();
        let val = one.float(44113775.723905);
        one.print_float(val);
        let bytes = compile_wasm(&one.program(), None).unwrap();
        eprintln!("float print Wasm {} bytes", bytes.len());
        assert!(bytes.len() < 1800, "{} bytes", bytes.len());
        // No globals, so no allocator or collector. The functions are main, PrintFloat, WriteFloat.
        assert_eq!(sections(&bytes), [1, 2, 3, 5, 7, 10]);
        assert_eq!(function_count(&bytes), 3);
        assert!(sections(&compile_wasm(&through_string, None).unwrap()).contains(&6));
    }

    /// The text is written at the `Print`, so a slot write in between must not leak into it.
    #[test]
    fn wasm_direct_float_print_keeps_the_value_it_converted() {
        let mut body = Body::default();
        let slot = SlotId(0);
        let old = body.float(1.5);
        body.insts.push(IrInst::StoreSlot { slot, val: old });
        let loaded = body.emit(IrType::Float, |dst| IrInst::LoadSlot { dst, slot });
        let text = body.emit(IrType::Str, |dst| IrInst::FloatToStr { dst, val: loaded });
        let new = body.float(99.0);
        body.insts.push(IrInst::StoreSlot { slot, val: new });
        body.insts.push(IrInst::Print { val: text });
        // Here the register itself changes, so the pair must keep its string.
        let number = body.float(2.5);
        let text = body.emit(IrType::Str, |dst| IrInst::FloatToStr { dst, val: number });
        body.insts.push(IrInst::Copy {
            dst: number,
            src: new,
        });
        body.insts.push(IrInst::Print { val: text });
        let mut ir = body.program();
        ir.functions[ir.entry.unwrap().0 as usize].slots = vec![("x".into(), IrType::Float)];
        assert_eq!(run_ok(&ir), "1.5\n2.5\n");
    }

    impl Recurrence {
        fn next(self, state: i64) -> i64 {
            (state * self.mul + self.add) % self.modulus
        }

        fn sum(self, mut state: i64, steps: i64) -> i64 {
            (0..steps).fold(0i64, |sum, _| {
                state = self.next(state);
                sum.wrapping_add(state)
            })
        }

        /// The state from which `count` steps lead to `target`. Needs an invertible `mul`.
        fn state_before(self, target: i64, count: i64) -> i64 {
            let round = self.repeated(count);
            let m = i128::from(self.modulus);
            // Extended Euclid keeps `x * round.mul = r (mod m)` for both pairs.
            let (mut old, mut new) = ((i128::from(round.mul), 1), (m, 0));
            while new.0 != 0 {
                let q = old.0 / new.0;
                (old, new) = (new, (old.0 - q * new.0, old.1 - q * new.1));
            }
            assert_eq!(old.0, 1, "{self:?} is not invertible");
            let state = (i128::from(target - round.add) * old.1).rem_euclid(m) as i64;
            assert_eq!(round.next(state), target);
            state
        }
    }

    #[test]
    fn wasm_mod_linear_sum_matches_the_scalar_recurrence() {
        const CHUNK: i64 = MOD_LINEAR_CHUNK_STEPS;
        let steps: Vec<i64> = (-1..=35)
            .chain([
                CHUNK - 1,
                CHUNK,
                CHUNK + 1,
                CHUNK + 15,
                CHUNK + 16,
                CHUNK + 17,
            ])
            .chain([2 * CHUNK - 1, 2 * CHUNK, 2 * CHUNK + 1, 100_000])
            .collect();
        let moduli = [
            2,
            3,
            97,
            1_000_003,
            33_554_393,
            33_554_431,
            33_554_432, // f64
            33_554_433,
            1_000_000_007,
            2_147_483_647, // i64
        ];
        let check = |modulus: i64| {
            let mut body = Body::default();
            let mut expected = String::new();
            let coprime = 48_271 % modulus | 1;
            let invertible = Recurrence {
                mul: coprime,
                add: 12_345 % modulus,
                modulus,
            };
            let mut cases = vec![];
            // A round computes `k * modulus` to reach state 0 and `k * modulus - 1` to reach
            // `modulus - 1`. Step 32 is the second round of the last lane, step CHUNK + 32 the same in
            // the second chunk.
            for count in [32, CHUNK + 32] {
                for target in [0, modulus - 1] {
                    cases.push((invertible, invertible.state_before(target, count)));
                }
            }
            for (mul, add) in [
                (modulus - 1, modulus - 1),
                (modulus - 1, modulus - 2),
                (0, modulus - 1),
                (1, 0),
            ] {
                let extreme = Recurrence { mul, add, modulus };
                cases.extend([(extreme, 0), (extreme, modulus - 1)]);
            }
            let mut distinct: Vec<Recurrence> = Vec::new();
            for (recurrence, state) in cases {
                if !distinct.contains(&recurrence) {
                    distinct.push(recurrence);
                }
                for &count in &steps {
                    let (init, steps) = (body.int(state), body.int(count));
                    let Recurrence { mul, add, modulus } = recurrence;
                    let sum = body.emit(IrType::Int, |dst| IrInst::ModLinearSum {
                        dst,
                        init,
                        mul,
                        add,
                        modulus,
                        steps,
                    });
                    body.print_int(sum);
                    expected += &format!("{}\n", recurrence.sum(state, count));
                }
            }
            let ir = body.program();
            // main and PrintInt, then one pair of helpers for each distinct recurrence.
            assert_eq!(
                function_count(&compile_wasm(&ir, None).unwrap()),
                2 + 2 * distinct.len()
            );
            assert_eq!(run_ok(&ir), expected, "modulus {modulus}");
        };
        std::thread::scope(|scope| {
            for modulus in moduli {
                scope.spawn(move || check(modulus));
            }
        });
    }

    /// `f64` operations are the same in Rust and Wasm, so this checks the reduction at far more
    /// moduli than the modules above.
    #[test]
    fn wasm_float_reduction_is_exact_at_every_multiple_it_can_reach() {
        let limit = FLOAT_MODULUS_LIMIT;
        for modulus in (2..5000)
            .chain((5000..limit).step_by(997))
            .chain(limit - 5000..=limit)
        {
            let (m, inverse) = (modulus as f64, upper_inverse(modulus));
            let near_two = 2 * modulus - 2;
            for k in [
                0,
                1,
                2,
                modulus / 3,
                modulus / 2,
                modulus - 2,
                modulus - 1,
                modulus,
                near_two,
                near_two + 1,
            ] {
                for t in [
                    k * modulus - 1,
                    k * modulus,
                    k * modulus + 1,
                    (k + 1) * modulus - 1,
                ] {
                    if (0..2 * modulus * modulus).contains(&t) {
                        let quotient = (t as f64 * inverse).floor();
                        assert_eq!(
                            t as f64 - quotient * m,
                            (t % modulus) as f64,
                            "{t} % {modulus}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn wasm_list_sum_covers_unrolled_body_and_tail() {
        let ints = |n: i64| (1..=n).map(|i| i * i - 20).collect::<Vec<_>>();
        // Mixed magnitudes: any reordering of the additions changes the result.
        let floats = |n: i32| {
            (0..n)
                .map(|i| {
                    if i % 3 == 0 {
                        1e16
                    } else {
                        0.1 - f64::from(i) * 1e15
                    }
                })
                .collect::<Vec<_>>()
        };
        let mut body = Body::default();
        let mut expected = String::new();
        for n in 0..=20 {
            let mut cases = vec![(ints(n), false)];
            if n == 10 {
                // Wraps, in the vectors and in the tail.
                cases.push((vec![i64::MAX, 1, i64::MAX, 5], false));
                cases.push(([i64::MAX, i64::MIN, -1, i64::MAX, 7].repeat(4), false));
            }
            for data in [floats(n as i32), vec![0.5; n as usize]] {
                cases.push((data.iter().map(|x| x.to_bits() as i64).collect(), true));
            }
            for (words, is_float) in cases {
                let elems = words.iter().map(|&w| body.int(w)).collect();
                let list = body.emit(IrType::Ptr, |dst| IrInst::ListNew { dst, elems });
                let ty = if is_float { IrType::Float } else { IrType::Int };
                let sum = body.emit(ty, |dst| IrInst::ListSum {
                    dst,
                    list,
                    is_float,
                    associative: false,
                });
                let total = if is_float {
                    let total = words
                        .iter()
                        .fold(0.0, |acc, &w| acc + f64::from_bits(w as u64));
                    body.print_float(sum);
                    // Compare every bit, not only the six printed decimals.
                    let bits = body.emit(IrType::Int, |dst| IrInst::Copy { dst, src: sum });
                    body.print_int(bits);
                    format!("{}\n{}", expected_float_text(total), total.to_bits() as i64)
                } else {
                    body.print_int(sum);
                    words
                        .iter()
                        .fold(0i64, |acc, &w| acc.wrapping_add(w))
                        .to_string()
                };
                expected += &total;
                expected.push('\n');
            }
        }
        assert_eq!(run_ok(&body.program()), expected);
    }

    /// Calls `sum` with a list that the host writes, for lengths no literal can reach.
    #[test]
    fn wasm_integer_list_sum_is_exact_for_large_lists() {
        let sum = IrInst::ListSum {
            dst: VReg(1),
            list: VReg(0),
            is_float: false,
            associative: false,
        };
        let blocks = vec![block(0, vec![sum], IrTerminator::Return(Some(VReg(1))))];
        let ir = main_calling(vec![integer_function(0, 2, &[], blocks)], &[]);
        let output = run_js(
            &compile_wasm(&ir, None).unwrap(),
            r#"
const mod = new WebAssembly.Module(require('node:fs').readFileSync(0));
const {exports} = new WebAssembly.Instance(mod, {env: {print_str() {}}});
const sum = Object.entries(exports).find(([name]) => !['main', 'memory'].includes(name))[1];
const list = exports.memory.buffer.byteLength;
exports.memory.grow(16);
for (const length of [99_992, 99_999, 100_000, 100_001, 100_007]) {
    const words = new BigInt64Array(exports.memory.buffer, list, length + 3);
    words.set([BigInt(length), BigInt(length), BigInt(list + 24)]);
    let expected = 0n, value = 1n;
    for (let i = 0; i < length; i++) {
        value = BigInt.asIntN(64, value * 6364136223846793005n + 1442695040888963407n);
        words[i + 3] = value;
        expected = BigInt.asIntN(64, expected + value);
    }
    if (sum(BigInt(list)) !== expected) throw Error(`length ${length}`);
}
console.log('exact');
"#,
        );
        assert_eq!(output, "exact\n");
    }

    /// Whether any function declares a `v128` local, which every vector helper does.
    fn uses_vectors(bytes: &[u8]) -> bool {
        let mut rest = bytes.strip_prefix(MAGIC).unwrap();
        while let Some((&id, tail)) = rest.split_first() {
            rest = tail;
            let mut section = read_vec(&mut rest).unwrap();
            if id != 10 {
                continue;
            }
            return (0..read_uint(&mut section).unwrap()).any(|_| {
                let mut body = read_vec(&mut section).unwrap();
                (0..read_uint(&mut body).unwrap()).fold(false, |found, _| {
                    read_uint(&mut body).unwrap();
                    let (&ty, tail) = body.split_first().unwrap();
                    body = tail;
                    found | (ty == V128)
                })
            });
        }
        false
    }

    #[test]
    fn wasm_uses_vectors_only_for_bulk_numeric_instructions() {
        let modular = |modulus: i64| {
            let mut body = Body::default();
            let (init, steps) = (body.int(1), body.int(100));
            let sum = body.emit(IrType::Int, |dst| IrInst::ModLinearSum {
                dst,
                init,
                mul: 1,
                add: 1,
                modulus,
                steps,
            });
            body.print_int(sum);
            body.program()
        };
        let list = |is_float: bool| {
            let mut body = Body::default();
            let list = body.integers();
            let sum = body.emit(IrType::Int, |dst| IrInst::ListSum {
                dst,
                list,
                is_float,
                associative: false,
            });
            body.print_int(sum);
            body.program()
        };
        let dot = |is_float: bool, associative: bool| {
            let (lhs, rhs, len) = (VReg(0), VReg(1), VReg(2));
            exporting(vec![one(&[PTR, PTR, INT], INT, |dst| IrInst::ListDot {
                dst,
                lhs,
                rhs,
                len,
                is_float,
                associative,
            })])
        };
        let scalar = crate::backend::x86_64::tests::runtime_cases();
        for (ir, vectors) in [
            (dot(false, false), true),
            (dot(true, false), false),
            (dot(true, true), true),
            (map_functions(true), false),
            (modular(FLOAT_MODULUS_LIMIT), true),
            (modular(FLOAT_MODULUS_LIMIT + 1), false),
            (list(false), true),
            (list(true), false),
            (scalar, false),
        ] {
            assert_eq!(uses_vectors(&compile_wasm(&ir, None).unwrap()), vectors);
        }
    }

    #[test]
    fn wasm_sums_source_lists() {
        let ir = crate::backend::x86_64::tests::source(
            r#"
function main() {
    let emptyInts: List of Integer = []
    let noFloats: List of Float = []
    let ints = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
    let floats = [0.5, 1.5, 2.25]
    print("{sum of emptyInts} {sum of noFloats} {sum of ints} {sum of floats}")
}
"#,
        );
        assert_eq!(run_ok(&ir), "0 0 55 4.25\n");
    }

    #[test]
    fn wasm_float_returning_functions_reclaim_their_arena() {
        let ir = crate::backend::x86_64::tests::source(
            r#"
pure function widthOf(x: Float) returns Float {
    let text = "{x}"
    if text == "2.5" {
        return x * 2.0
    }
    return x
}

function main() {
    print("{widthOf(2.5)} {widthOf(1.0)}")
}
"#,
        );
        let width = ir.functions.iter().find(|f| f.name == "widthOf").unwrap();
        assert!(can_reclaim_arena(width));
        assert_eq!(run_ok(&ir), "5 1\n");
    }

    /// Compiles `functions` next to a `main` that prints the result of `func(arg)` for each call.
    fn main_calling(mut functions: Vec<IrFunction>, calls: &[(u32, i64)]) -> IrProgram {
        let mut body = Body::default();
        for &(func, arg) in calls {
            let arg = body.int(arg);
            let result = body.emit(IrType::Int, |dst| IrInst::Call {
                dst: Some(dst),
                func: FuncId(func),
                args: vec![arg],
            });
            body.print_int(result);
        }
        let mut ir = body.program();
        let mut main = ir.functions.remove(ir.entry.unwrap().0 as usize);
        main.id = FuncId(functions.len() as u32);
        ir.entry = Some(main.id);
        functions.push(main);
        ir.functions = functions;
        ir
    }

    fn block(id: u32, insts: Vec<IrInst>, term: IrTerminator) -> IrBlock {
        IrBlock {
            id: BlockId(id),
            label: format!("b{id}"),
            insts,
            term,
        }
    }

    fn integer_function(id: u32, vregs: usize, bools: &[u32], blocks: Vec<IrBlock>) -> IrFunction {
        let mut vreg_types = vec![IrType::Int; vregs];
        for &v in bools {
            vreg_types[v as usize] = IrType::Bool;
        }
        IrFunction {
            id: FuncId(id),
            name: format!("f{id}"),
            params: vec![("n".into(), IrType::Int)],
            param_vregs: vec![VReg(0)],
            return_type: IrType::Int,
            slots: vec![("fuel".into(), IrType::Int), ("acc".into(), IrType::Int)],
            vreg_types,
            blocks,
            hints: Default::default(),
            is_handler_thunk: false,
        }
    }

    /// Whether every loop in `region` ends in a conditional branch back to its own header.
    fn loop_latches(region: &WasmRegion, out: &mut Vec<bool>) {
        fn last(region: &WasmRegion) -> &WasmRegion {
            match region {
                WasmRegion::Seq(items) => items
                    .iter()
                    .rev()
                    .find(|r| !matches!(r, WasmRegion::Seq(inner) if inner.is_empty()))
                    .map_or(region, last),
                other => other,
            }
        }
        match region {
            WasmRegion::Seq(items) => items.iter().for_each(|r| loop_latches(r, out)),
            WasmRegion::If { then_r, else_r, .. } => {
                loop_latches(then_r, out);
                loop_latches(else_r, out);
            }
            WasmRegion::Loop { header, body } => {
                out.push(matches!(
                    last(body), WasmRegion::BranchTo { target, .. } if target == header
                ));
                loop_latches(body, out);
            }
            WasmRegion::Scope { body, .. } => loop_latches(body, out),
            WasmRegion::Block(_) | WasmRegion::BranchTo { .. } | WasmRegion::Jump(_) => {}
        }
    }

    fn bottom_tested_loops(f: &IrFunction) -> Vec<bool> {
        let mut latches = Vec::new();
        loop_latches(
            &try_structure_function(f).expect("structured"),
            &mut latches,
        );
        latches
    }

    const FUEL: SlotId = SlotId(0);
    const ACC: SlotId = SlotId(1);

    /// `acc = acc * 31 + tag; fuel = fuel - 1; v7 = fuel > 0`, with virtual registers 1..=7.
    fn work(tag: i64) -> Vec<IrInst> {
        use IrInst::*;
        let int = |dst, value| ConstInt {
            dst: VReg(dst),
            value,
        };
        let op = |dst, op, lhs, rhs| BinOp {
            dst: VReg(dst),
            op,
            lhs: VReg(lhs),
            rhs: VReg(rhs),
        };
        vec![
            LoadSlot {
                dst: VReg(1),
                slot: ACC,
            },
            int(2, 31),
            op(3, IrBinOp::Mul, 1, 2),
            int(4, tag),
            op(5, IrBinOp::Add, 3, 4),
            StoreSlot {
                slot: ACC,
                val: VReg(5),
            },
            LoadSlot {
                dst: VReg(6),
                slot: FUEL,
            },
            int(8, 1),
            op(9, IrBinOp::Sub, 6, 8),
            StoreSlot {
                slot: FUEL,
                val: VReg(9),
            },
            int(10, 0),
            op(7, IrBinOp::Gt, 9, 10),
        ]
    }

    fn return_acc(id: u32) -> IrBlock {
        let load = IrInst::LoadSlot {
            dst: VReg(11),
            slot: ACC,
        };
        block(id, vec![load], IrTerminator::Return(Some(VReg(11))))
    }

    /// Stores the parameter as fuel and tests it, like the guard that loop rotation leaves behind.
    fn guard(then_bb: u32, else_bb: u32) -> IrBlock {
        let insts = vec![
            IrInst::StoreSlot {
                slot: FUEL,
                val: VReg(0),
            },
            IrInst::ConstInt {
                dst: VReg(12),
                value: 0,
            },
            IrInst::BinOp {
                dst: VReg(13),
                op: IrBinOp::Gt,
                lhs: VReg(0),
                rhs: VReg(12),
            },
        ];
        let cond = VReg(13);
        block(0, insts, branch(cond, then_bb, else_bb))
    }

    fn branch(cond: VReg, then_bb: u32, else_bb: u32) -> IrTerminator {
        IrTerminator::Branch {
            cond,
            then_bb: BlockId(then_bb),
            else_bb: BlockId(else_bb),
        }
    }

    /// What `work` computes over the given tags.
    fn folded(tags: impl IntoIterator<Item = i64>) -> i64 {
        tags.into_iter()
            .fold(0i64, |acc, tag| acc.wrapping_mul(31).wrapping_add(tag))
    }

    #[test]
    fn wasm_rotated_loops_become_native_bottom_tested_loops() {
        let jump = |to| IrTerminator::Jump(BlockId(to));
        let single = vec![
            guard(1, 2),
            block(1, work(5), branch(VReg(7), 1, 2)),
            return_acc(2),
        ];
        let latch_exits_on_true = vec![
            guard(1, 3),
            block(
                1,
                [
                    work(5),
                    vec![IrInst::UnaryOp {
                        dst: VReg(14),
                        op: IrUnaryOp::Not,
                        src: VReg(7),
                    }],
                ]
                .concat(),
                branch(VReg(14), 3, 1),
            ),
            return_acc(3),
        ];
        let multi_block = vec![
            guard(1, 5),
            block(1, work(1), branch(VReg(7), 2, 3)),
            block(2, work(2), jump(4)),
            block(3, work(3), jump(4)),
            block(4, work(4), branch(VReg(7), 1, 5)),
            return_acc(5),
        ];
        // The inner loop 2 is rotated and the outer latch 3 goes back to block 1.
        let nested = vec![
            guard(1, 4),
            block(1, work(1), jump(2)),
            block(2, work(2), branch(VReg(7), 2, 3)),
            block(3, work(3), branch(VReg(7), 1, 4)),
            return_acc(4),
        ];
        let functions: Vec<IrFunction> = [single, latch_exits_on_true, multi_block, nested]
            .into_iter()
            .enumerate()
            .map(|(id, blocks)| integer_function(id as u32, 15, &[7, 13, 14], blocks))
            .collect();
        assert_eq!(bottom_tested_loops(&functions[0]), [true]);
        assert_eq!(bottom_tested_loops(&functions[1]), [true]);
        assert_eq!(bottom_tested_loops(&functions[2]), [true]);
        assert_eq!(bottom_tested_loops(&functions[3]), [true, true]);

        let calls = [(0, 0), (0, 1), (0, 4), (1, 4), (2, 6), (2, 7), (3, 4)];
        let expected = [
            folded([]),
            folded([5]),
            folded([5; 4]),
            folded([5; 4]),
            folded([1, 2, 4, 1, 2, 4]),
            folded([1, 2, 4, 1, 2, 4, 1, 3, 4]),
            folded([1, 2, 2, 2, 3]),
        ];
        let printed: String = expected.iter().map(|v| format!("{v}\n")).collect();
        assert_eq!(run_ok(&main_calling(functions, &calls)), printed);
    }

    #[test]
    fn wasm_nested_source_loops_are_structured_after_optimization() {
        let mut ir = crate::backend::x86_64::tests::source(
            r#"
function nested(n: Integer) returns Integer {
    mutable acc = 7
    mutable i = 0
    while i < n {
        mutable j = 0
        while j < 10 {
            if (acc + j) % 3 == 0 { set acc to (acc * 31 + j) % 1003 } else { set acc to acc + j }
            if acc > 900 { set j to j + 2 }
            set j to j + 1
        }
        set i to i + 1
    }
    return acc
}
function main() { print("{nested(50)}") }
"#,
        );
        let expected = {
            let mut acc = 7i64;
            for _ in 0..50 {
                let mut j = 0;
                while j < 10 {
                    acc = if (acc + j) % 3 == 0 {
                        (acc * 31 + j) % 1003
                    } else {
                        acc + j
                    };
                    j += if acc > 900 { 3 } else { 1 };
                }
            }
            format!("{acc}\n")
        };
        assert!(
            ir.functions
                .iter()
                .all(|f| try_structure_function(f).is_some())
        );
        assert_eq!(run_ok(&ir), expected);
        crate::ir::opt::optimize_program(&mut ir, crate::formal::smt::SolverMode::Builtin);
        assert!(
            ir.functions
                .iter()
                .all(|f| try_structure_function(f).is_some())
        );
        assert_eq!(run_ok(&ir), expected);
    }

    #[test]
    fn wasm_long_functions_stay_structured() {
        let steps: String = (0..300)
            .map(|k| format!("    if n > {k} {{ set acc to acc * 3 % 1009 + {k} }}\n"))
            .collect();
        let ir = crate::backend::x86_64::tests::source(&format!(
            "function f(n: Integer) returns Integer {{\n    mutable acc = 1\n{steps}    return acc\n}}\n\
             function main() {{ print(\"{{f(200)}}\") }}\n"
        ));
        assert!(
            ir.functions
                .iter()
                .all(|f| try_structure_function(f).is_some())
        );
        let expected = (0..200).fold(1i64, |acc, k| acc * 3 % 1009 + k);
        assert_eq!(run_ok(&ir), format!("{expected}\n"));
    }

    /// Runs random control flow graphs, reducible and irreducible, and compares each result with a
    /// direct walk of the graph.
    #[test]
    fn wasm_control_flow_matches_a_direct_walk_of_random_graphs() {
        const EXIT: u32 = 100;
        let mut state = 0x1234_5678_9abc_def1u64;
        let mut random = |bound: u64| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state >> 20) % bound
        };
        let mut functions = Vec::new();
        let mut calls = Vec::new();
        let mut expected = String::new();
        for id in 0..400u32 {
            // Block k works, then goes to its first target while `acc % 3 != 0`, else the second.
            let count = 2 + random(7) as u32;
            let targets: Vec<[u32; 2]> = (0..count)
                .map(|_| {
                    [0; 2].map(|_| match random(5) {
                        0 => EXIT,
                        _ => 1 + random(u64::from(count)) as u32,
                    })
                })
                .collect();
            let mut blocks = vec![guard(1, EXIT)];
            for (k, &[first, second]) in (1u32..).zip(&targets) {
                blocks.push(block(k, work(i64::from(k)), branch(VReg(7), k + 50, EXIT)));
                let test = vec![
                    IrInst::LoadSlot {
                        dst: VReg(14),
                        slot: ACC,
                    },
                    IrInst::ConstInt {
                        dst: VReg(15),
                        value: 3,
                    },
                    IrInst::BinOp {
                        dst: VReg(16),
                        op: IrBinOp::Mod,
                        lhs: VReg(14),
                        rhs: VReg(15),
                    },
                ];
                blocks.push(block(k + 50, test, branch(VReg(16), first, second)));
            }
            blocks.push(return_acc(EXIT));
            functions.push(integer_function(id, 17, &[7, 13], blocks));
            for fuel in [3, 40] {
                calls.push((id, fuel));
                let mut acc = 0i64;
                let mut at = 1;
                for _ in 0..fuel {
                    if at == EXIT {
                        break;
                    }
                    acc = acc.wrapping_mul(31).wrapping_add(i64::from(at));
                    at = targets[at as usize - 1][usize::from(acc % 3 == 0)];
                }
                expected.push_str(&format!("{acc}\n"));
            }
        }
        let structured = functions
            .iter()
            .filter(|f| try_structure_function(f).is_some())
            .count();
        let looping = functions.iter().filter(|f| has_loop(f)).count();
        eprintln!("{structured} of 400 graphs structured, {looping} with loops");
        assert!((150..400).contains(&structured), "{structured} structured");
        assert!(looping > 200, "{looping} with loops");
        assert_eq!(run_ok(&main_calling(functions, &calls)), expected);
    }

    fn run_js(bytes: &[u8], js: &str) -> String {
        let guard = SPAWN.lock().unwrap();
        let mut child = Command::new("node")
            .args(["-e", js])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        drop(guard);
        child.stdin.take().unwrap().write_all(bytes).unwrap();
        let output = child.wait_with_output().unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        String::from_utf8(output.stdout).unwrap()
    }

    #[test]
    fn wasm_memoizes_branching_recursion() {
        let ir = crate::backend::x86_64::tests::source(
            r#"
function fib(n: Integer) returns Integer {
    if n <= 1 { return n }
    return fib(n - 1) + fib(n - 2)
}
function main() { print("{fib(36)}") }
"#,
        );
        assert!(branching_recursion(&ir.functions[0]));
        let mut optimized = ir.clone();
        crate::ir::opt::optimize_program(&mut optimized, crate::formal::smt::SolverMode::Builtin);
        for ir in [ir, optimized] {
            // Plain recursion takes about 80 ms for fib(36) and years for fib(90).
            let output = run_js(
                &compile_wasm(&ir, None).unwrap(),
                r#"
const mod = new WebAssembly.Module(require('node:fs').readFileSync(0));
let best = Infinity, out, instance;
for (let i = 0; i < 5; i++) {
    out = '';
    instance = new WebAssembly.Instance(mod, {env: {print_str(ptr, len) {
        out += Buffer.from(instance.exports.memory.buffer, ptr, len).toString();
    }}});
    const start = performance.now();
    instance.exports.main();
    best = Math.min(best, performance.now() - start);
}
console.log(out, best < 10, instance.exports.fib(90n));
"#,
            );
            assert_eq!(output, "14930352 true 2880067194370816120n\n");
        }
    }

    #[test]
    fn wasm_memo_table_is_private_to_each_outer_call() {
        let ir = crate::backend::x86_64::tests::source(
            r#"
function fib(n: Integer) returns Integer {
    if n <= 1 { return n }
    return fib(n - 1) + fib(n - 2)
}
function tree(n: Integer) returns Integer {
    if n <= 0 { return n }
    return tree(n - 128) + tree(n - 1)
}
function fragile(n: Integer) returns Integer {
    if n <= 0 { return 100 / (n + 1) }
    return fragile(n - 1) + fragile(n - 2)
}
function noisy(n: Integer) returns Integer {
    print("{n}")
    if n <= 0 { return n }
    return noisy(n - 1) + noisy(n - 1)
}
function main() {}
"#,
        );
        let memoized: Vec<bool> = ir.functions.iter().map(branching_recursion).collect();
        assert_eq!(memoized, [true, true, true, false, false]);
        let output = run_js(
            &compile_wasm(&ir, None).unwrap(),
            r#"
const mod = new WebAssembly.Module(require('node:fs').readFileSync(0));
let prints = 0;
const {exports} = new WebAssembly.Instance(mod, {env: {print_str() { prints++; }}});
const {fib, tree, fragile, noisy} = exports;
const plainTree = n => n <= 0 ? n : plainTree(n - 128) + plainTree(n - 1);
const pages = exports.memory.buffer.byteLength;
let trapped = 0, wrong = 0;
for (let i = 0; i < 2000; i++) {
    // `fragile(1)` divides by zero at n = -1 while the table holds entries.
    try { fragile(1n); } catch (e) { trapped++; }
    const n = i % 140;
    if (fib(30n) !== 832040n || tree(BigInt(n)) !== BigInt(plainTree(n))) wrong++;
}
noisy(3n);
console.log(wrong, trapped, prints, exports.memory.buffer.byteLength === pages, fib(-5n));
"#,
        );
        assert_eq!(output, "0 2000 15 true -5n\n");
    }

    #[test]
    fn wasm_append_keeps_values_across_growth() {
        let ir = crate::backend::x86_64::tests::source(
            r#"
function fill(n: Integer) returns Integer {
    mutable xs: List of Integer = []
    mutable i = 0
    while i < n {
        append i * i to xs
        set i to i + 1
    }
    return sum of xs
}
function main() {
    mutable literal = [5, 6, 7]
    append 8 to literal
    append 9 to literal
    print("{sum of literal}|{size of literal}")
    print("{fill(0)}|{fill(1)}|{fill(16)}|{fill(17)}|{fill(33)}|{fill(5000)}")
}
"#,
        );
        let squares = |n: i64| (0..n).map(|i| i * i).sum::<i64>();
        let sums = [0, 1, 16, 17, 33, 5000].map(|n| squares(n).to_string());
        assert_eq!(run_ok(&ir), format!("35|5\n{}\n", sums.join("|")));
    }

    /// Section ids of a module, in order.
    fn sections(bytes: &[u8]) -> Vec<u8> {
        let mut rest = bytes.strip_prefix(MAGIC).unwrap();
        let mut ids = Vec::new();
        while let Some((&id, tail)) = rest.split_first() {
            ids.push(id);
            rest = tail;
            read_vec(&mut rest).unwrap();
        }
        ids
    }

    fn function_count(bytes: &[u8]) -> usize {
        let mut rest = bytes.strip_prefix(MAGIC).unwrap();
        while let Some((&id, tail)) = rest.split_first() {
            rest = tail;
            let mut section = read_vec(&mut rest).unwrap();
            if id == 3 {
                return read_uint(&mut section).unwrap();
            }
        }
        0
    }

    #[test]
    fn wasm_numeric_programs_carry_no_heap_and_stay_small() {
        const GLOBALS: u8 = 6;
        let mut ir = crate::backend::x86_64::tests::source(
            r#"
function collatz(n: Integer) returns Integer {
    mutable x = n
    mutable steps = 0
    while x != 1 {
        if x % 2 == 0 { set x to x / 2 } else { set x to 3 * x + 1 }
        set steps to steps + 1
    }
    return steps
}
function main() {
    print("{collatz(27)}")
    print("{0 - 42}")
}
"#,
        );
        crate::ir::opt::optimize_program(&mut ir, crate::formal::smt::SolverMode::Builtin);
        let bytes = compile_wasm(&ir, None).unwrap();
        eprintln!("numeric Wasm {} bytes", bytes.len());
        assert!(bytes.len() < 600, "{} bytes", bytes.len());
        // Types, import, functions, memory, exports, code. No table, globals, elements, or data.
        assert_eq!(sections(&bytes), [1, 2, 3, 5, 7, 10]);
        assert_eq!(run_ok(&ir), "111\n-42\n");

        // One value that needs a string brings the heap back.
        let text =
            crate::backend::x86_64::tests::source("function main() { print(\"n={0 - 42}\") }\n");
        assert!(sections(&compile_wasm(&text, None).unwrap()).contains(&GLOBALS));
        assert_eq!(run_ok(&text), "n=-42\n");
    }

    #[test]
    fn wasm_prints_integers_exactly_from_the_fixed_buffer() {
        let values = [0, 1, -1, 9, 10, -10, 1_000_000_007, i64::MAX, i64::MIN];
        let mut body = Body::default();
        for value in values {
            let value = body.int(value);
            body.print_int(value);
        }
        let expected: String = values.iter().map(|v| format!("{v}\n")).collect();
        assert_eq!(run_ok(&body.program()), expected);
    }

    /// The digits are written at the `Print`, so a slot write in between must not leak into them.
    #[test]
    fn wasm_direct_integer_print_keeps_the_value_it_converted() {
        let mut body = Body::default();
        let slot = SlotId(0);
        let old = body.int(1);
        body.insts.push(IrInst::StoreSlot { slot, val: old });
        let loaded = body.emit(IrType::Int, |dst| IrInst::LoadSlot { dst, slot });
        let text = body.emit(IrType::Str, |dst| IrInst::IntToStr { dst, val: loaded });
        let new = body.int(99);
        body.insts.push(IrInst::StoreSlot { slot, val: new });
        body.insts.push(IrInst::Print { val: text });
        let mut ir = body.program();
        ir.functions[ir.entry.unwrap().0 as usize].slots = vec![("x".into(), IrType::Int)];
        assert_eq!(
            sections(&compile_wasm(&ir, None).unwrap()),
            [1, 2, 3, 5, 7, 10]
        );
        assert_eq!(run_ok(&ir), "1\n");
    }

    #[test]
    fn wasm_omits_what_no_function_uses() {
        let mut ir = main_with(Vec::new(), Vec::new());
        ir.strings = vec!["never loaded".into()];
        let bytes = compile_wasm(&ir, None).unwrap();
        assert_eq!(bytes.len(), 51);
        // Types, functions, memory, exports, code.
        assert_eq!(sections(&bytes), [1, 3, 5, 7, 10]);
        assert_eq!(
            run_js(
                &bytes,
                "const m = new WebAssembly.Module(require('node:fs').readFileSync(0));\
            new WebAssembly.Instance(m).exports.main(); console.log('ran')"
            ),
            "ran\n"
        );

        let mut body = Body::default();
        let text = body.emit(IrType::Str, |dst| IrInst::ConstStr { dst, str_id: 1 });
        body.insts.push(IrInst::Print { val: text });
        let mut ir = body.program();
        ir.strings = vec!["never loaded".into(), "loaded".into()];
        let bytes = compile_wasm(&ir, None).unwrap();
        let holds = |text: &str| bytes.windows(text.len()).any(|w| w == text.as_bytes());
        assert!(holds("loaded") && !holds("never") && !holds("true") && !holds("false"));
        assert_eq!(run_ok(&ir), "loaded\n");
    }

    #[test]
    fn wasm_indirect_calls_validate_without_any_handler() {
        const TABLE: u8 = 4;
        const ELEMENTS: u8 = 9;
        let call = IrInst::CallCap {
            dst: Some(VReg(1)),
            cap: VReg(0),
            method_idx: 0,
            args: Vec::new(),
        };
        let blocks = vec![block(0, vec![call], IrTerminator::Return(Some(VReg(1))))];
        let ir = main_calling(vec![integer_function(0, 2, &[], blocks)], &[]);
        let ids = sections(&compile_wasm(&ir, None).unwrap());
        assert!(ids.contains(&TABLE) && !ids.contains(&ELEMENTS));
        assert_eq!(
            run_js(
                &compile_wasm(&ir, None).unwrap(),
                "new WebAssembly.Module(require('node:fs').readFileSync(0)); console.log('valid')"
            ),
            "valid\n"
        );
    }

    #[test]
    fn wasm_bitcasts_keep_every_bit() {
        let patterns = [
            0,
            1,
            -1,
            i64::MIN,
            i64::MAX,
            (-0.0f64).to_bits() as i64,
            f64::NAN.to_bits() as i64,
            0x7ff0_0000_0000_0001, // signaling NaN
            0xfff8_dead_beef_cafe_u64 as i64,
            f64::INFINITY.to_bits() as i64,
            5e-324f64.to_bits() as i64,
        ];
        let mut body = Body::default();
        let mut expected = String::new();
        for bits in patterns {
            let int = body.int(bits);
            let float = body.emit(IrType::Float, |dst| IrInst::BitcastIntToFloat {
                dst,
                src: int,
            });
            let back = body.emit(IrType::Int, |dst| IrInst::BitcastFloatToInt {
                dst,
                src: float,
            });
            body.print_int(back);
            expected += &format!("{bits}\n");
        }
        for value in [1.5, -0.1] {
            let float = body.float(value);
            let bits = body.emit(IrType::Int, |dst| IrInst::BitcastFloatToInt {
                dst,
                src: float,
            });
            body.print_int(bits);
            let int = body.int(value.to_bits() as i64);
            let float = body.emit(IrType::Float, |dst| IrInst::BitcastIntToFloat {
                dst,
                src: int,
            });
            body.print_float(float);
            expected += &format!("{}\n{value}\n", value.to_bits() as i64);
        }
        assert_eq!(run_ok(&body.program()), expected);
    }

    const LEFT: u32 = 0;
    const RIGHT: u32 = 1;

    /// One use of each runtime helper that instructions call, with the output it must print.
    const HELPER_USES: [(fn(&mut Body), &str); 13] = [
        (
            |b| {
                let v = b.int(-7);
                b.print_int(v);
            },
            "-7\n",
        ),
        (
            |b| {
                let val = b.int(12);
                let text = b.emit(IrType::Str, |dst| IrInst::IntToStr { dst, val });
                b.insts
                    .extend([IrInst::Print { val: text }, IrInst::Print { val: text }]);
            },
            "12\n12\n",
        ),
        (
            |b| {
                let v = b.float(2.5);
                b.print_float(v);
            },
            "2.5\n",
        ),
        (
            |b| {
                let v = b.float(-0.75);
                b.print_float_string(v);
            },
            "-0.75\n-0.75\n",
        ),
        (
            |b| {
                let [lhs, rhs] = b.texts();
                let val = b.emit(IrType::Str, |dst| IrInst::StrConcat { dst, lhs, rhs });
                b.insts.push(IrInst::Print { val });
            },
            "leftright\n",
        ),
        (
            |b| {
                let [lhs, rhs] = b.texts();
                let equal = b.compare(IrBinOp::Eq, lhs, rhs);
                let (yes, no) = (b.int(1), b.int(0));
                let picked = b.select(equal, yes, no);
                b.print_int(picked);
            },
            "0\n",
        ),
        (
            |b| {
                let (one, two) = (b.int(1), b.int(2));
                let less = b.compare(IrBinOp::Lt, one, two);
                let val = b.emit(IrType::Str, |dst| IrInst::BoolToStr { dst, val: less });
                b.insts.push(IrInst::Print { val });
            },
            "true\n",
        ),
        (
            |b| {
                let (val, rate) = (b.int(250), b.int(20));
                let v = b.emit(IrType::Int, |dst| IrInst::PercentRound {
                    dst,
                    val,
                    rate,
                    subtract: true,
                });
                b.print_int(v);
            },
            "200\n",
        ),
        (
            |b| {
                let (list, idx, default) = (b.integers(), b.int(1), b.int(0));
                let v = b.emit(IrType::Int, |dst| IrInst::ListGetOrDefault {
                    dst,
                    list,
                    idx,
                    default,
                });
                b.print_int(v);
            },
            "20\n",
        ),
        (
            |b| {
                let (list, val) = (b.integers(), b.int(40));
                b.insts.push(IrInst::ListAppend { list, val });
                let length = b.emit(IrType::Int, |dst| IrInst::ListLen { dst, list });
                b.print_int(length);
            },
            "4\n",
        ),
        (
            |b| {
                let (list, count) = (b.integers(), b.int(2));
                let list = b.emit(IrType::Ptr, |dst| IrInst::ListTake { dst, list, count });
                let length = b.emit(IrType::Int, |dst| IrInst::ListLen { dst, list });
                b.print_int(length);
            },
            "2\n",
        ),
        (
            |b| {
                let list = b.integers();
                let v = b.emit(IrType::Int, |dst| IrInst::ListSum {
                    dst,
                    list,
                    is_float: false,
                    associative: false,
                });
                b.print_int(v);
            },
            "60\n",
        ),
        (
            |b| {
                let elems = vec![b.float(0.5), b.float(1.0)];
                let list = b.emit(IrType::Ptr, |dst| IrInst::ListNew { dst, elems });
                let sum = b.emit(IrType::Float, |dst| IrInst::ListSum {
                    dst,
                    list,
                    is_float: true,
                    associative: false,
                });
                let bits = b.emit(IrType::Int, |dst| IrInst::BitcastFloatToInt {
                    dst,
                    src: sum,
                });
                b.print_int(bits);
            },
            "4609434218613702656\n",
        ),
    ];

    impl Body {
        fn texts(&mut self) -> [VReg; 2] {
            [LEFT, RIGHT]
                .map(|str_id| self.emit(IrType::Str, |dst| IrInst::ConstStr { dst, str_id }))
        }
        fn integers(&mut self) -> VReg {
            let elems = [10, 20, 30].map(|v| self.int(v)).to_vec();
            self.emit(IrType::Ptr, |dst| IrInst::ListNew { dst, elems })
        }
    }

    #[test]
    fn wasm_every_combination_of_helpers_validates_and_runs() {
        let mut modules = Vec::new();
        let mut expected = String::new();
        for subset in 0..1u32 << HELPER_USES.len() {
            let mut body = Body::default();
            for (i, (emit, output)) in HELPER_USES.iter().enumerate() {
                if subset >> i & 1 == 1 {
                    emit(&mut body);
                    expected += output;
                }
            }
            let mut ir = body.program();
            ir.strings = vec!["left".into(), "right".into()];
            let bytes = compile_wasm(&ir, None).unwrap();
            modules.extend((bytes.len() as u32).to_le_bytes());
            modules.extend(bytes);
        }
        let output = run_js(
            &modules,
            r#"
const all = require('node:fs').readFileSync(0);
let out = '', at = 0;
while (at < all.length) {
    const length = all.readUInt32LE(at);
    const mod = new WebAssembly.Module(all.subarray(at + 4, at + 4 + length));
    at += 4 + length;
    const {exports} = new WebAssembly.Instance(mod, {env: {print_str(ptr, len) {
        out += Buffer.from(exports.memory.buffer, ptr, len).toString() + '\n';
    }}});
    exports.main();
}
process.stdout.write(out);
"#,
        );
        assert!(
            output == expected,
            "a helper combination printed something else"
        );
    }

    /// Instantiates the module and gives the script lists and strings beyond the Wasm heap.
    const HOST: &str = r#"
const mod = new WebAssembly.Module(require('node:fs').readFileSync(0));
const {exports} = new WebAssembly.Instance(mod, {env: {print_str() {}}});
exports.memory.grow(2048);
let top = exports.memory.buffer.byteLength - (1 << 26);
const memory = new DataView(exports.memory.buffer);
const scratch = new DataView(new ArrayBuffer(8));
const bits = x => (scratch.setFloat64(0, x), scratch.getBigInt64(0));
const wrap = x => BigInt.asIntN(64, x);
const list = words => {
    const at = top;
    [BigInt(words.length), BigInt(words.length), BigInt(at + 24), ...words]
        .forEach((word, i) => memory.setBigInt64(at + i * 8, word, true));
    top += 24 + words.length * 8;
    return BigInt(at);
};
const floats = values => list(values.map(bits));
const text = value => {
    const bytes = Buffer.from(value), at = top;
    memory.setBigInt64(at, BigInt(bytes.length), true);
    new Uint8Array(exports.memory.buffer).set(bytes, at + 8);
    top = at + 8 + Math.ceil(bytes.length / 8) * 8;
    return BigInt(at);
};
let seed = 1n;
const random = () => seed = wrap(seed * 6364136223846793005n + 1442695040888963407n);
const below = n => Number(BigInt.asUintN(31, random() >> 33n)) % n;
// Mixed magnitudes: any reordering of the additions changes the result.
const rough = () => (below(2000) - 1000) / 7 * 10 ** (below(18) - 2);
const same = (actual, expected, what) => {
    if (actual !== expected) throw Error(`${what}: ${actual} instead of ${expected}`);
};
"#;

    fn run_host(ir: &IrProgram, js: &str) {
        let script = format!("{HOST}{js}\nconsole.log('exact');");
        assert_eq!(run_js(&compile_wasm(ir, None).unwrap(), &script), "exact\n");
    }

    /// Exports one function per entry, as `f0`, `f1`, and so on. The parameters are the first
    /// registers of the body.
    fn exporting(functions: Vec<(Vec<IrType>, Body, VReg)>) -> IrProgram {
        let functions = (0..)
            .zip(functions)
            .map(|(id, (params, body, result))| {
                let ret = IrTerminator::Return(Some(result));
                IrFunction {
                    params: params.iter().map(|&ty| ("p".into(), ty)).collect(),
                    param_vregs: (0..params.len() as u32).map(VReg).collect(),
                    return_type: body.types[result.0 as usize],
                    slots: Vec::new(),
                    vreg_types: body.types,
                    ..integer_function(id, 0, &[], vec![block(0, body.insts, ret)])
                }
            })
            .collect();
        main_calling(functions, &[])
    }

    /// A function that returns the result of one instruction.
    fn one(
        params: &[IrType],
        ty: IrType,
        inst: impl FnOnce(VReg) -> IrInst,
    ) -> (Vec<IrType>, Body, VReg) {
        let mut body = Body {
            types: params.to_vec(),
            insts: Vec::new(),
        };
        let result = body.emit(ty, inst);
        (params.to_vec(), body, result)
    }

    const PTR: IrType = IrType::Ptr;
    const INT: IrType = IrType::Int;
    const FLOAT: IrType = IrType::Float;

    #[test]
    fn wasm_reads_and_writes_list_elements_in_place() {
        let get = one(&[PTR, INT], INT, |dst| IrInst::ListGet {
            dst,
            list: VReg(0),
            idx: VReg(1),
        });
        let mut set = one(&[PTR, INT, INT], INT, |dst| IrInst::ListLen {
            dst,
            list: VReg(0),
        });
        set.1.insts.insert(
            0,
            IrInst::ListSet {
                list: VReg(0),
                idx: VReg(1),
                val: VReg(2),
            },
        );
        let ir = exporting(vec![get, set]);
        // main, get, set: both are inline.
        assert_eq!(function_count(&compile_wasm(&ir, None).unwrap()), 3);
        run_host(
            &ir,
            r#"
const words = [5n, -1n, 2n ** 63n - 1n, bits(0.1), 9n];
const xs = list(words);
words.forEach((word, i) => same(exports.f0(xs, BigInt(i)), word, `get ${i}`));
for (const i of [0, 4, 2]) {
    words[i] = random();
    same(exports.f1(xs, BigInt(i), words[i]), 5n, 'length');
    words.forEach((word, j) => same(exports.f0(xs, BigInt(j)), word, `get ${j} after set ${i}`));
}
"#,
        );

        // Constant operands, and a constant float value.
        let mut body = Body::default();
        let (list, idx, val) = (body.integers(), body.int(1), body.float(2.5));
        body.insts.push(IrInst::ListSet { list, idx, val });
        for i in 0..3 {
            let idx = body.int(i);
            let word = body.emit(INT, |dst| IrInst::ListGet { dst, list, idx });
            body.print_int(word);
        }
        assert_eq!(
            run_ok(&body.program()),
            format!("10\n{}\n30\n", 2.5f64.to_bits())
        );
    }

    #[test]
    fn wasm_list_reductions_match_their_definition() {
        let dot = |is_float, associative| {
            let ty = if is_float { FLOAT } else { INT };
            let (lhs, rhs, len) = (VReg(0), VReg(1), VReg(2));
            one(&[PTR, PTR, INT], ty, |dst| IrInst::ListDot {
                dst,
                lhs,
                rhs,
                len,
                is_float,
                associative,
            })
        };
        let fast_sum = one(&[PTR], FLOAT, |dst| IrInst::ListSum {
            dst,
            list: VReg(0),
            is_float: true,
            associative: true,
        });
        let ir = exporting(vec![
            dot(false, false),
            dot(true, false),
            dot(true, true),
            fast_sum,
        ]);
        run_host(
            &ir,
            r#"
const [dotInt, dotStrict, dotFast, sumFast] = [exports.f0, exports.f1, exports.f2, exports.f3];
// 8 lanes in 4 vectors, joined vector by vector, then the tail.
const fast = terms => {
    const lanes = Array(8).fill(0), whole = terms.length - terms.length % 8;
    for (let i = 0; i < whole; i++) lanes[i % 8] += terms[i];
    const half = l => lanes[l] + lanes[l + 2] + lanes[l + 4] + lanes[l + 6];
    return terms.slice(whole).reduce((a, b) => a + b, half(0) + half(1));
};
const lengths = [...Array(35).keys(), 99, 1000, 1003, 4096];
for (const n of lengths) {
    for (const extra of [0, 3]) {
        const make = value => [Array.from({length: n + extra}, value), Array.from({length: n}, value)];
        const [a, b] = make(random), [x, y] = make(rough);
        const [as, bs, xs, ys] = [list(a), list(b), floats(x), floats(y)];
        same(sumFast(ys), bits(fast(y)), `fast sum ${n}`);
        for (const len of [-(2 ** 40), -1, 0, 1, n - 1, n, n + 1, 2 ** 40]) {
            const count = Math.min(Math.max(len, 0), n), what = `${n}+${extra}, len ${len}`;
            const products = y.slice(0, count).map((v, i) => x[i] * v);
            const ints = b.slice(0, count).reduce((acc, v, i) => wrap(acc + a[i] * v), 0n);
            const strict = bits(products.reduce((acc, v) => acc + v, 0));
            for (const [p, q, u, v] of [[as, bs, xs, ys], [bs, as, ys, xs]]) {
                same(dotInt(p, q, BigInt(len)), ints, `int ${what}`);
                same(dotStrict(u, v, BigInt(len)), strict, `strict ${what}`);
                same(dotFast(u, v, BigInt(len)), bits(fast(products)), `fast ${what}`);
            }
        }
    }
}
"#,
        );
    }

    #[test]
    fn wasm_weighted_sums_are_exact_and_stop_at_the_shortest_list() {
        let cases: [&[(u32, i64)]; 7] = [
            &[(0, 1)],
            &[(0, 3), (1, -7), (2, 1)],
            &[(0, i64::MAX), (1, i64::MIN), (0, 2), (2, -1)],
            &[(0, 5), (1, 2), (1, -2)], // the lengths of cancelled lists still count
            &[(1, 0), (2, 9)],
            &[(0, 0)],
            &[],
        ];
        let functions = cases.map(|case| {
            let terms = case
                .iter()
                .map(|&(list, weight)| (VReg(list), weight))
                .collect();
            one(&[PTR, PTR, PTR, INT], INT, |dst| IrInst::ListWeightedSum {
                dst,
                terms,
                len: VReg(3),
            })
        });
        let table = cases.map(|case| {
            let terms: Vec<_> = case
                .iter()
                .map(|(list, weight)| format!("[{list},{weight}n]"))
                .collect();
            format!("[{}]", terms.join(","))
        });
        run_host(
            &exporting(functions.into()),
            &format!(
                "const cases = [{}];{}",
                table.join(","),
                r#"
for (const lengths of [[0, 4, 9], [7, 8, 9], [40, 33, 35], [1000, 1001, 999], [5, 1, 1]]) {
    const words = lengths.map(length => Array.from({length}, random)), lists = words.map(list);
    cases.forEach((terms, c) => {
        for (const len of [-3, 0, 1, 8, 34, 1000, 2 ** 40]) {
            const n = Math.max(0, Math.min(len, ...terms.map(([l]) => lengths[l])));
            let expected = 0n;
            for (const [l, w] of terms) for (let j = 0; j < n; j++) expected += w * words[l][j];
            same(exports[`f${c}`](...lists, BigInt(len)), wrap(expected), `case ${c}, ${lengths}, len ${len}`);
        }
    });
}
"#
            ),
        );
    }

    #[test]
    fn wasm_matrix_product_sum_is_bit_exact() {
        let [a, b, rows, inner, cols] = [0, 1, 2, 3, 4].map(VReg);
        let ir = exporting(vec![one(&[PTR, PTR, INT, INT, INT], FLOAT, |dst| {
            IrInst::MatMulSum {
                dst,
                a,
                b,
                rows,
                inner,
                cols,
            }
        })]);
        run_host(
            &ir,
            r#"
const product = exports.f0;
for (let cols = 1; cols <= 19; cols++) {
    for (const [rows, inner] of [[1, 1], [2, 3], [3, 2], [5, 7], [4, 16]]) {
        const a = Array.from({length: rows * inner + cols % 2}, rough);
        const b = Array.from({length: inner * cols + cols % 3}, rough);
        let total = 0;
        for (let i = 0; i < rows; i++) for (let j = 0; j < cols; j++) {
            let cell = 0;
            for (let k = 0; k < inner; k++) cell += a[i * inner + k] * b[k * cols + j];
            total += cell;
        }
        const actual = product(floats(a), floats(b), BigInt(rows), BigInt(inner), BigInt(cols));
        same(actual, bits(total), `${rows}x${inner}x${cols}`);
    }
}
const ones = n => floats(Array(n).fill(1)), a = ones(6), b = ones(12);
same(product(a, b, 2n, 3n, 4n), bits(24), 'fits');
const huge = 2n ** 32n;
for (const [p, q, ...sizes] of [
    [a, b, 0n, 3n, 4n], [a, b, 2n, 0n, 4n], [a, b, 2n, 3n, 0n], [a, b, -2n, -3n, 4n], [a, b, 2n, -3n, -4n],
    [ones(5), b, 2n, 3n, 4n], [a, ones(11), 2n, 3n, 4n], [ones(0), ones(0), 1n, 1n, 1n],
    [a, b, huge, huge, 1n], [a, b, 1n, huge, huge], [a, b, 2n, 3n, 2n ** 63n - 1n],
]) same(product(p, q, ...sizes), 0n, `guard ${sizes}`);
"#,
        );
    }

    /// Runs one chain the way the `SimdFloatBatch` contract describes it.
    fn chain_result(inst: &IrInst, chain: i64, steps: i64, inputs: &[f64]) -> f64 {
        let IrInst::SimdFloatBatch {
            num_regs,
            init_ops,
            body_ops,
            result_reg,
            ..
        } = inst
        else {
            unreachable!()
        };
        let mut r = vec![0.0; usize::from(*num_regs)];
        r[0] = chain as f64;
        r[1..=inputs.len()].copy_from_slice(inputs);
        let mut run = |ops: &[SimdFloatOp]| {
            for op in ops {
                use SimdFloatOp::*;
                let at = |i: u8| r[usize::from(i)];
                let value = match *op {
                    Const { bits, .. } => f64::from_bits(bits),
                    Copy { src, .. } => at(src),
                    Add { lhs, rhs, .. } => at(lhs) + at(rhs),
                    Sub { lhs, rhs, .. } => at(lhs) - at(rhs),
                    Mul { lhs, rhs, .. } => at(lhs) * at(rhs),
                    Div { lhs, rhs, .. } => at(lhs) / at(rhs),
                    Neg { src, .. } => -at(src),
                    SelectCmp {
                        cmp,
                        lhs,
                        rhs,
                        then_v,
                        else_v,
                        ..
                    } => {
                        let (x, y) = (at(lhs), at(rhs));
                        if [x < y, x <= y, x > y, x >= y, x == y, x != y][usize::from(cmp)] {
                            at(then_v)
                        } else {
                            at(else_v)
                        }
                    }
                };
                r[usize::from(float_op_registers(op).0)] = value;
            }
        };
        run(init_ops);
        for _ in 0..steps {
            run(body_ops);
        }
        r[usize::from(*result_reg)]
    }

    fn next_random(seed: &mut u64) -> u64 {
        *seed = seed
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        *seed >> 33
    }

    /// Checks each kernel for every pair of chains and steps, bit by bit. A NaN may have any payload.
    /// Returns the share of results that are numbers.
    fn check_float_kernels(
        kernels: Vec<IrInst>,
        inputs: &[f64],
        chains: &[i64],
        steps: &[i64],
    ) -> f64 {
        let mut expected = String::new();
        let (mut numbers, mut results) = (0, 0);
        for inst in &kernels {
            for &steps in steps {
                let mut total = 0.0;
                let mut totals = vec![0.0];
                for chain in 0..*chains.iter().max().unwrap() {
                    total += chain_result(inst, chain, steps, inputs);
                    totals.push(total);
                }
                for &chains in chains {
                    let total: f64 = totals[chains.max(0) as usize];
                    results += 1;
                    numbers += u32::from(!total.is_nan());
                    expected += &if total.is_nan() {
                        "NaN\n".into()
                    } else {
                        format!("{}\n", total.to_bits() as i64)
                    };
                }
            }
        }
        let count = kernels.len();
        let params = [&[INT, INT][..], &vec![FLOAT; inputs.len()]].concat();
        let functions = kernels.into_iter().map(|mut inst| {
            one(&params, FLOAT, |to| {
                if let IrInst::SimdFloatBatch { dst, .. } = &mut inst {
                    *dst = to;
                }
                inst
            })
        });
        let ir = exporting(functions.collect());
        let words: Vec<_> = inputs
            .iter()
            .map(|x| format!("{}n", x.to_bits() as i64))
            .collect();
        let script = format!(
            "{HOST}
let out = '';
for (let f = 0; f < {count}; f++) for (const steps of {steps:?}) for (const chains of {chains:?}) {{
    const word = exports['f' + f](BigInt(chains), BigInt(steps), {});
    scratch.setBigInt64(0, word);
    out += (Number.isNaN(scratch.getFloat64(0)) ? 'NaN' : word) + '\\n';
}}
process.stdout.write(out);",
            words.join(",")
        );
        let actual = run_js(&compile_wasm(&ir, None).unwrap(), &script);
        assert!(actual == expected, "a kernel returned something else");
        f64::from(numbers) / f64::from(results)
    }

    fn float_batch(
        inputs: u32,
        num_regs: u8,
        init_ops: Vec<SimdFloatOp>,
        body_ops: Vec<SimdFloatOp>,
        result_reg: u8,
    ) -> IrInst {
        IrInst::SimdFloatBatch {
            dst: VReg(0),
            chains: VReg(0),
            steps: VReg(1),
            inputs: (2..2 + inputs).map(VReg).collect(),
            num_regs,
            init_ops,
            body_ops,
            result_reg,
        }
    }

    #[test]
    fn wasm_float_batch_selects_like_scalar_code_for_nan() {
        use SimdFloatOp::*;
        let values = [f64::NAN, -f64::NAN, 0.0, -0.0, 1.0, f64::INFINITY];
        let mut kernels = Vec::new();
        for cmp in 0..6 {
            for lhs in values {
                for rhs in values {
                    // Lane 0 compares `rhs` with itself, so the lanes of one vector can differ.
                    let init = vec![
                        Const {
                            dst: 1,
                            bits: lhs.to_bits(),
                        },
                        Const {
                            dst: 2,
                            bits: rhs.to_bits(),
                        },
                        Const {
                            dst: 3,
                            bits: 1.0f64.to_bits(),
                        },
                        Const {
                            dst: 4,
                            bits: 1000.0f64.to_bits(),
                        },
                        Const { dst: 5, bits: 0 },
                        SelectCmp {
                            dst: 6,
                            cmp: 4,
                            lhs: 0,
                            rhs: 5,
                            then_v: 2,
                            else_v: 1,
                        },
                    ];
                    let body = vec![SelectCmp {
                        dst: 7,
                        cmp,
                        lhs: 6,
                        rhs: 2,
                        then_v: 3,
                        else_v: 4,
                    }];
                    kernels.push(float_batch(0, 8, init, body, 7));
                }
            }
        }
        assert_eq!(
            check_float_kernels(kernels, &[], &[1, 2, 3, 9], &[0, 1, 2]),
            1.0
        );
    }

    #[test]
    fn wasm_float_batch_is_bit_exact_for_random_kernels() {
        use SimdFloatOp::*;
        let inputs = [0.3, -1.7];
        let mut seed = 7;
        let mut kernels = Vec::new();
        let mut widths = BTreeSet::new();
        for num_regs in 3..=14u8 {
            for _ in 0..12 {
                let mut ops = |count: u64| -> Vec<SimdFloatOp> {
                    (0..count)
                        .map(|_| {
                            let mut next = |n: u64| (next_random(&mut seed) % n) as u8;
                            let mut reg = || next(u64::from(num_regs));
                            let (dst, lhs, rhs, then_v, else_v) =
                                (reg(), reg(), reg(), reg(), reg());
                            let value: f64 = [0.5, -0.25, 1.0, -0.0, 3.0][usize::from(next(5))];
                            match next(12) {
                                0 | 1 => Const {
                                    dst,
                                    bits: value.to_bits(),
                                },
                                2 => Copy { dst, src: lhs },
                                3 | 4 => Add { dst, lhs, rhs },
                                5 | 6 => Sub { dst, lhs, rhs },
                                7 => Mul { dst, lhs, rhs },
                                8 => Div { dst, lhs, rhs },
                                9 => Neg { dst, src: lhs },
                                _ => SelectCmp {
                                    dst,
                                    cmp: next(6),
                                    lhs,
                                    rhs,
                                    then_v,
                                    else_v,
                                },
                            }
                        })
                        .collect()
                };
                let (init, body) = (ops(5), ops(8));
                let result = (next_random(&mut seed) % u64::from(num_regs)) as u8;
                widths.insert(
                    FloatKernel::new(2, num_regs, &init, &body, result)
                        .unwrap()
                        .widths()[0],
                );
                kernels.push(float_batch(2, num_regs, init, body, result));
            }
        }
        assert_eq!(Vec::from_iter(widths), [2, 4, 6, 8]);
        let numbers = check_float_kernels(
            kernels,
            &inputs,
            &[-1, 0, 1, 2, 3, 7, 8, 9, 22],
            &[-1, 0, 1, 2, 9],
        );
        assert!(numbers > 0.6, "only {numbers} of the results are numbers");
    }

    #[test]
    fn wasm_float_batch_rejects_unknown_registers() {
        let compile =
            |inst| compile_wasm(&exporting(vec![one(&[INT, INT], FLOAT, |_| inst)]), None);
        assert!(
            compile(float_batch(
                0,
                2,
                vec![],
                vec![SimdFloatOp::Neg { dst: 1, src: 0 }],
                1
            ))
            .is_ok()
        );
        assert!(
            compile(float_batch(
                0,
                2,
                vec![],
                vec![SimdFloatOp::Neg { dst: 1, src: 2 }],
                1
            ))
            .is_err()
        );
        assert!(compile(float_batch(0, 2, vec![], vec![], 2)).is_err());
    }

    fn coupled(modulus: i64, lanes: &[(i64, i64, Option<(u8, i64, bool)>, i64)]) -> IrInst {
        let lanes = (1..)
            .zip(lanes)
            .map(|(init, &(mul, add, other, acc_weight))| CoupledModLane {
                init: VReg(init),
                mul,
                add,
                other,
                acc_weight,
            })
            .collect();
        IrInst::CoupledModSum {
            dst: VReg(0),
            modulus,
            steps: VReg(0),
            lanes,
        }
    }

    #[test]
    fn wasm_coupled_modular_sum_matches_the_scalar_recurrence() {
        const CHUNK: i64 = COUPLED_CHUNKS[0];
        let steps = [
            -1,
            0,
            1,
            2,
            255,
            256,
            257,
            511,
            512,
            777,
            CHUNK - 1,
            CHUNK,
            CHUNK + 1,
            CHUNK + 256 + 9,
            2 * CHUNK + 3,
        ];
        let moduli = [
            2,
            3,
            97,
            1_000_003,
            33_554_393,
            33_554_432,
            33_554_433,
            1_000_000_007,
            2_147_483_647,
        ];
        let check = |modulus: i64| {
            let mut seed = modulus as u64;
            let mut cases: Vec<(IrInst, Vec<i64>)> = Vec::new();
            for size in 2..=8usize {
                let mut below = |n: i64| (next_random(&mut seed) % n as u64) as i64;
                let random: Vec<_> = (0..size)
                    .map(|i| {
                        let is_new = i > 0 && below(2) == 0;
                        let other = below(if is_new { i } else { size } as i64) as u8;
                        let other = (below(5) > 0).then_some((other, below(modulus), is_new));
                        let weight = [1, 1, -3, 0, i64::MAX][below(5) as usize];
                        (below(modulus), below(modulus), other, weight)
                    })
                    .collect();
                let init: Vec<i64> = (0..size).map(|_| below(modulus)).collect();
                // Every variable reads the old value of the one before it, at the largest products.
                let top = modulus - 1;
                let extreme: Vec<_> = (0..size)
                    .map(|i| {
                        (
                            top,
                            top,
                            Some(((i + size - 1) as u8 % size as u8, top, false)),
                            1,
                        )
                    })
                    .collect();
                cases.push((coupled(modulus, &random), init.clone()));
                cases.push((coupled(modulus, &extreme), vec![top; size]));
                if size < 4 {
                    let mut outside = init;
                    outside[size - 1] = modulus;
                    cases.push((coupled(modulus, &random), outside.clone()));
                    outside[size - 1] = -5;
                    cases.push((coupled(modulus, &random), outside));
                    // Factors above the modulus, below zero, and large enough to wrap.
                    for factor in [modulus * 3 + 1, -3, i64::MAX / 2] {
                        let factors = [
                            (factor, 1, Some((1, 2, false)), 1),
                            (1, factor, Some((0, factor, true)), 1),
                        ];
                        cases.push((coupled(modulus, &factors), vec![top, 1]));
                    }
                }
            }
            let mut expected = String::new();
            let mut calls = Vec::new();
            for (f, (inst, init)) in cases.iter().enumerate() {
                let IrInst::CoupledModSum { lanes, .. } = inst else {
                    unreachable!()
                };
                let mut state = init.clone();
                let (mut sum, mut done) = (0i64, 0);
                for &steps in &steps {
                    while done < steps {
                        let old = state.clone();
                        for (i, lane) in lanes.iter().enumerate() {
                            let mut t = old[i].wrapping_mul(lane.mul);
                            if let Some((other, coeff, is_new)) = lane.other {
                                let source = if is_new { &state } else { &old };
                                t = t.wrapping_add(source[usize::from(other)].wrapping_mul(coeff));
                            }
                            state[i] = t.wrapping_add(lane.add) % modulus;
                        }
                        for (s, lane) in state.iter().zip(lanes) {
                            sum = sum.wrapping_add(s.wrapping_mul(lane.acc_weight));
                        }
                        done += 1;
                    }
                    expected += &format!("{sum}\n");
                }
                let args: Vec<_> = init.iter().map(|s| format!("{s}n")).collect();
                calls.push(format!("s => exports.f{f}(s, {})", args.join(",")));
            }
            let functions = cases.into_iter().map(|(mut inst, init)| {
                one(&vec![INT; 1 + init.len()], INT, |to| {
                    if let IrInst::CoupledModSum { dst, .. } = &mut inst {
                        *dst = to;
                    }
                    inst
                })
            });
            let bytes = compile_wasm(&exporting(functions.collect()), None).unwrap();
            assert_eq!(uses_vectors(&bytes), modulus <= FLOAT_MODULUS_LIMIT);
            let script = format!(
                "{HOST}process.stdout.write([{}].flatMap(f => {steps:?}.map(s => f(BigInt(s)) + '\\n')).join(''));",
                calls.join(",")
            );
            assert!(run_js(&bytes, &script) == expected, "modulus {modulus}");
        };
        std::thread::scope(|scope| {
            for modulus in moduli {
                scope.spawn(move || check(modulus));
            }
        });
    }

    /// `new`, `set`, `get`, `has`, `remove` and `len` as exports, for one key type.
    fn map_functions(key_is_str: bool) -> IrProgram {
        let key_ty = if key_is_str { IrType::Str } else { INT };
        let (map, key, val) = (VReg(0), VReg(1), VReg(2));
        let mut new = Body::default();
        let empty = new.emit(PTR, |dst| IrInst::MapNew { dst, key_is_str });
        let length = |dst| IrInst::MapLen { dst, map };
        let mut set = one(&[PTR, key_ty, INT], INT, length);
        set.1.insts.insert(
            0,
            IrInst::MapSet {
                map,
                key,
                val,
                key_is_str,
            },
        );
        let mut remove = one(&[PTR, key_ty], INT, length);
        remove.1.insts.insert(
            0,
            IrInst::MapRemove {
                map,
                key,
                key_is_str,
            },
        );
        exporting(vec![
            (Vec::new(), new, empty),
            set,
            one(&[PTR, key_ty, INT], INT, |dst| IrInst::MapGetOrDefault {
                dst,
                map,
                key,
                default: val,
                key_is_str,
            }),
            one(&[PTR, key_ty], IrType::Bool, |dst| IrInst::MapHas {
                dst,
                map,
                key,
                key_is_str,
            }),
            remove,
            one(&[PTR], INT, length),
        ])
    }

    #[test]
    fn wasm_maps_match_a_reference_map() {
        let script = |to_key: &str| {
            format!(
                "const toKey = {to_key};{}",
                r#"
const {f0: create, f1: set, f2: get, f3: has, f4: remove, f5: len} = exports;
const map = create(), model = new Map();
same(len(map), 0n, 'empty');
const check = k => {
    const expected = model.has(k) ? model.get(k) : -9n;
    same(get(map, toKey(k), -9n), expected, `get ${k}`);
    same(has(map, toKey(k)), BigInt(model.has(k)), `has ${k}`);
};
const put = (k, v) => { model.set(k, v); same(set(map, toKey(k), v), BigInt(model.size), `set ${k}`); };
const drop = k => { model.delete(k); same(remove(map, toKey(k)), BigInt(model.size), `remove ${k}`); };
const capacity = m => memory.getBigInt64(Number(m) + 8, true);
// Tombstones alone never grow the table.
for (let k = 0; k < 2000; k++) { check(k); put(k, BigInt(k)); check(k); drop(k); check(k); }
same(capacity(map), 16n, 'capacity after churn');
// 12 of 16 slots fit, the 13th entry doubles the capacity.
const fresh = create();
for (let k = 0; k < 13; k++) { same(capacity(fresh), 16n, `capacity at ${k}`); set(fresh, toKey(k * 1024), 1n); }
same(capacity(fresh), 32n, 'capacity at 13');
for (const range of [40, 400, 6000]) {
    for (let i = 0; i < 12000; i++) {
        const k = below(range) - 3, action = below(10);
        if (action < 6) put(k, random()); else if (action < 9) drop(k); else check(k);
    }
    for (let k = -5; k < range + 5; k++) check(k);
}
for (const k of [...model.keys()]) drop(k);
same(len(map), 0n, 'emptied');
for (let k = 0; k < 50; k++) { check(k); put(k, -1n); check(k); }
"#
            )
        };
        let words = "k => k < 0 ? 2n ** 63n - BigInt(-k) : BigInt(k) << (k % 2 ? 0n : 32n)";
        // A new string each time, so equal keys have different addresses. Includes the empty string.
        let texts =
            "k => text(k === 0 ? '' : k % 3 ? `key ${k}` : 'é'.repeat(Math.abs(k % 7)) + k)";
        std::thread::scope(|scope| {
            scope.spawn(|| run_host(&map_functions(false), &script(words)));
            scope.spawn(|| run_host(&map_functions(true), &script(texts)));
        });
    }

    #[test]
    fn wasm_maps_survive_collection_and_reused_memory() {
        let ir = crate::backend::x86_64::tests::source(
            r#"
function churn(n: Integer) returns Integer {
    mutable counts: Map of Text to Integer = {}
    mutable names: Map of Integer to Text = {}
    mutable i = 0
    while i < n {
        let slot = i % 700
        mutable small: Map of Integer to Integer = {}
        set small at i to i
        let key = "k{slot}"
        set counts at key to (value for (key) in (counts) or default 0) + (value for (i) in (small) or default 0)
        set names at slot to "name {i}"
        if small contains (i + 1) { return 0 - 1 }
        if i % 5 == 0 { remove key from counts }
        set i to i + 1
    }
    if (value for (3) in (names) or default "") != "name {n - 697}" { return 0 - 2 }
    mutable total = 0
    set i to 0
    while i < 700 {
        set total to total + (value for ("k{i}") in (counts) or default 0)
        set i to i + 1
    }
    return total * 1000 + size of counts
}
function main() { print("{churn(21000)}") }
"#,
        );
        let mut counts = BTreeMap::new();
        for i in 0..21_000i64 {
            *counts.entry(i % 700).or_insert(0) += i;
            if i % 5 == 0 {
                counts.remove(&(i % 700));
            }
        }
        let expected = counts.values().sum::<i64>() * 1000 + counts.len() as i64;
        let bytes = compile_wasm(&ir, None).unwrap();
        let output = run_js(
            &bytes,
            r#"
const mod = new WebAssembly.Module(require('node:fs').readFileSync(0));
let out = '';
const {exports} = new WebAssembly.Instance(mod, {env: {print_str(ptr, len) {
    out += Buffer.from(exports.memory.buffer, ptr, len).toString();
}}});
exports.main();
console.log(out, exports.memory.buffer.byteLength < 2 ** 21);
"#,
        );
        assert_eq!(output, format!("{expected} true\n"));
    }

    /// The arena would free memory that a list or map from outside still points to.
    #[test]
    fn wasm_functions_that_store_into_collections_keep_their_memory() {
        let storing = |store: IrInst, ty: IrType| {
            let (params, mut body, _) = one(&[PTR, INT], IrType::Str, |dst| IrInst::IntToStr {
                dst,
                val: VReg(1),
            });
            body.insts.push(store);
            body.types[2] = ty;
            exporting(vec![(params, body, VReg(1))]).functions.remove(0)
        };
        let (list, idx, map, key, val) = (VReg(0), VReg(1), VReg(0), VReg(1), VReg(2));
        assert!(!can_reclaim_arena(&storing(
            IrInst::MapSet {
                map,
                key,
                val,
                key_is_str: false
            },
            IrType::Str
        )));
        assert!(!can_reclaim_arena(&storing(
            IrInst::ListSet { list, idx, val },
            IrType::Str
        )));
        assert!(can_reclaim_arena(&storing(
            IrInst::ListSet {
                list,
                idx,
                val: idx
            },
            IrType::Str
        )));
    }
}
