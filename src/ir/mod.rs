//! Clarity SSA Middle Intermediate Representation (MIR) and AST-to-IR lowering.
//!
//! Lowers a type-checked `CheckedProgram` into a uniform 64-bit typed CFG/SSA representation
//! consumed by:
//! - `ir::opt`: classical SSA passes + `dvc4` proof-carrying check elimination & translation validation
//! - `backend::x86_64` + `backend::elf`: direct zero-dependency Linux x86_64 ELF64 native binaries
//! - `backend::wasm`: direct zero-dependency WebAssembly 1.0 `.wasm` binaries
//! - `formal::cas`: BLAKE3 content-addressed canonical hashing and proof certificates

pub mod opt;

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write;

use crate::ast::{BinaryOp, StateCheckKind, UnaryOp};
use crate::formal::smt::{Formula, Term, VarSort};
use crate::types::{
    BuiltinFunc, CallTarget, CheckedCapabilityHandlerMethod, CheckedExpr, CheckedExprKind,
    CheckedFunction, CheckedFunctionBody, CheckedModel, CheckedPattern, CheckedProgram,
    CheckedStmt, CheckedStmtKind, CheckedStringPart, Type,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct VReg(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct SlotId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct BlockId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct FuncId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum IrType {
    Int,
    Float,
    Bool,
    Str,
    Ptr,
    Void,
}

pub use crate::types::CAbiType;

/// System V AMD64 ABI §3.2.3 eightbyte classification for structs with `size <= 16`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SysVEightbyte {
    Integer,
    Sse,
}

/// Computed C ABI memory layout and calling-convention classification for a C struct.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CStructLayout {
    pub offsets: Vec<usize>,
    pub field_sizes: Vec<usize>,
    pub size: usize,
    pub align: usize,
    /// AAPCS64 Homogeneous Floating-point Aggregate leaf count (`1..=4` `double`s) if applicable.
    pub hfa_doubles: Option<usize>,
    /// System V AMD64 eightbyte classes for `size <= 16`; empty when `size > 16` (`MEMORY`).
    pub sysv_classes: Vec<SysVEightbyte>,
}

impl CAbiType {
    pub fn from_ir_type(ty: IrType) -> Self {
        match ty {
            IrType::Int => Self::Int,
            IrType::Float => Self::Float,
            IrType::Bool => Self::Bool,
            IrType::Str => Self::Str,
            IrType::Ptr => Self::Ptr,
            IrType::Void => Self::Void,
        }
    }

    pub fn from_clarity(program: &CheckedProgram, ty: &Type) -> Self {
        Self::from_clarity_depth(program, ty, 0)
    }

    fn from_clarity_depth(program: &CheckedProgram, ty: &Type, depth: usize) -> Self {
        if depth > 8 {
            return Self::Ptr;
        }
        match ty {
            Type::Whole => Self::Int,
            Type::Decimal => Self::Float,
            Type::Flag => Self::Bool,
            Type::Text | Type::TemplateLiteral(_) => Self::Str,
            Type::Nothing => Self::Void,
            Type::Record {
                module_id, name, ..
            } => {
                if let Some(rec) = program.record_def(*module_id, name) {
                    if let Some(ref abi) = rec.c_field_abi {
                        Self::Struct(abi.clone())
                    } else {
                        let fields = rec
                            .fields
                            .iter()
                            .map(|(_, fty)| Self::from_clarity_depth(program, fty, depth + 1))
                            .collect();
                        Self::Struct(fields)
                    }
                } else {
                    Self::Ptr
                }
            }
            Type::Function { params, ret } => Self::Callback {
                params: params
                    .iter()
                    .map(|p| Self::from_clarity_depth(program, p, depth + 1))
                    .collect(),
                ret: Box::new(Self::from_clarity_depth(program, ret, depth + 1)),
            },
            _ => Self::Ptr,
        }
    }

    pub fn contains_str(&self) -> bool {
        match self {
            Self::Str => true,
            Self::Struct(fields) => fields.iter().any(Self::contains_str),
            Self::Callback { params, ret } => {
                params.iter().any(Self::contains_str) || ret.contains_str()
            }
            _ => false,
        }
    }

    pub fn contains_struct(&self) -> bool {
        match self {
            Self::Struct(_) => true,
            Self::Callback { params, ret } => {
                params.iter().any(Self::contains_struct) || ret.contains_struct()
            }
            _ => false,
        }
    }

    pub fn size_align(&self, ptr_size: usize) -> (usize, usize) {
        match self {
            Self::Void => (0, 1),
            Self::Bool => (1, 1),
            Self::Int32 => (4, 4),
            Self::Int | Self::Float => (8, 8),
            Self::Str | Self::Ptr | Self::Callback { .. } => (ptr_size, ptr_size),
            Self::Struct(fields) => {
                let layout = c_struct_layout(fields, ptr_size);
                (layout.size, layout.align)
            }
        }
    }
}

fn collect_hfa_doubles(fields: &[CAbiType], count: &mut usize) -> bool {
    for f in fields {
        match f {
            CAbiType::Float => *count += 1,
            CAbiType::Struct(sub) => {
                if !collect_hfa_doubles(sub, count) {
                    return false;
                }
            }
            _ => return false,
        }
        if *count > 4 {
            return false;
        }
    }
    true
}

fn classify_sysv_leaves(
    fields: &[CAbiType],
    base_off: usize,
    ptr_size: usize,
    classes: &mut [Option<SysVEightbyte>],
) {
    let mut off = 0usize;
    for f in fields {
        let (fsize, falign) = f.size_align(ptr_size);
        off = off.next_multiple_of(falign);
        let abs_off = base_off + off;
        match f {
            CAbiType::Void => {}
            CAbiType::Struct(sub) => classify_sysv_leaves(sub, abs_off, ptr_size, classes),
            CAbiType::Float => {
                let eb = abs_off / 8;
                if eb < classes.len() && classes[eb].is_none() {
                    classes[eb] = Some(SysVEightbyte::Sse);
                }
            }
            CAbiType::Int
            | CAbiType::Int32
            | CAbiType::Bool
            | CAbiType::Str
            | CAbiType::Ptr
            | CAbiType::Callback { .. } => {
                let eb = abs_off / 8;
                if eb < classes.len() {
                    classes[eb] = Some(SysVEightbyte::Integer);
                }
            }
        }
        off += fsize;
    }
}

/// Compute exact C ABI natural-aligned layout plus AAPCS64 HFA and System V AMD64 eightbyte classes.
pub fn c_struct_layout(fields: &[CAbiType], ptr_size: usize) -> CStructLayout {
    let mut offsets = Vec::with_capacity(fields.len());
    let mut field_sizes = Vec::with_capacity(fields.len());
    let mut off = 0usize;
    let mut align = 1usize;
    for f in fields {
        let (fsize, falign) = f.size_align(ptr_size);
        off = off.next_multiple_of(falign);
        offsets.push(off);
        field_sizes.push(fsize);
        off += fsize;
        align = align.max(falign);
    }
    let size = if off == 0 {
        0
    } else {
        off.next_multiple_of(align)
    };

    let mut hfa_count = 0usize;
    let hfa_doubles = if !fields.is_empty()
        && collect_hfa_doubles(fields, &mut hfa_count)
        && (1..=4).contains(&hfa_count)
        && size == hfa_count * 8
    {
        Some(hfa_count)
    } else {
        None
    };

    let sysv_classes = if ptr_size == 8 && size > 0 && size <= 16 {
        let n_eb = size.div_ceil(8);
        let mut raw = vec![None; n_eb];
        classify_sysv_leaves(fields, 0, ptr_size, &mut raw);
        raw.into_iter()
            .map(|c| c.unwrap_or(SysVEightbyte::Integer))
            .collect()
    } else {
        Vec::new()
    };

    CStructLayout {
        offsets,
        field_sizes,
        size,
        align,
        hfa_doubles,
        sysv_classes,
    }
}

/// Resolve effective C ABI parameter types for `IrInst::CCall` (falls back to `arg_types` if empty).
pub fn resolve_c_arg_types(arg_types: &[IrType], c_arg_types: &[CAbiType]) -> Vec<CAbiType> {
    if !c_arg_types.is_empty() {
        c_arg_types.to_vec()
    } else {
        arg_types
            .iter()
            .copied()
            .map(CAbiType::from_ir_type)
            .collect()
    }
}

/// Resolve effective C ABI return type for `IrInst::CCall` (falls back to `ret_type` if `None`).
pub fn resolve_c_ret_type(ret_type: IrType, c_ret_type: Option<&CAbiType>) -> CAbiType {
    c_ret_type
        .cloned()
        .unwrap_or_else(|| CAbiType::from_ir_type(ret_type))
}

impl IrType {
    pub fn from_clarity(ty: &Type) -> Self {
        match ty {
            Type::Whole => Self::Int,
            Type::Decimal => Self::Float,
            Type::Flag => Self::Bool,
            Type::Text | Type::TemplateLiteral(_) => Self::Str,
            Type::Nothing => Self::Void,
            _ => Self::Ptr,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Int => "i64",
            Self::Float => "f64",
            Self::Bool => "bool",
            Self::Str => "str",
            Self::Ptr => "ptr",
            Self::Void => "void",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum IrBinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Eq,
    Neq,
    Lt,
    Lte,
    Gt,
    Gte,
    And,
    Or,
}

impl IrBinOp {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Add => "add",
            Self::Sub => "sub",
            Self::Mul => "mul",
            Self::Div => "div",
            Self::Mod => "mod",
            Self::Eq => "eq",
            Self::Neq => "neq",
            Self::Lt => "lt",
            Self::Lte => "lte",
            Self::Gt => "gt",
            Self::Gte => "gte",
            Self::And => "and",
            Self::Or => "or",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum IrUnaryOp {
    Neg,
    Not,
}

impl IrUnaryOp {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Neg => "neg",
            Self::Not => "not",
        }
    }
}

/// Pure IEEE-754 vector lane operation for `IrInst::SimdFloatBatch`.
/// Operates on vector registers `0..num_regs` (`num_regs <= 14`).
/// Before `init_ops`, register `0` holds the lane index `c as f64` (`0.0, 1.0, ...`),
/// and registers `1..1+inputs.len()` hold the broadcast scalar `inputs`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SimdFloatOp {
    Const {
        dst: u8,
        bits: u64,
    },
    Copy {
        dst: u8,
        src: u8,
    },
    Add {
        dst: u8,
        lhs: u8,
        rhs: u8,
    },
    Sub {
        dst: u8,
        lhs: u8,
        rhs: u8,
    },
    Mul {
        dst: u8,
        lhs: u8,
        rhs: u8,
    },
    Div {
        dst: u8,
        lhs: u8,
        rhs: u8,
    },
    Neg {
        dst: u8,
        src: u8,
    },
    /// Branchless per-lane select: `if lhs <cmp> rhs { then_v } else { else_v }`.
    /// `cmp`: 0=Lt, 1=Lte, 2=Gt, 3=Gte, 4=Eq, 5=Neq.
    SelectCmp {
        dst: u8,
        cmp: u8,
        lhs: u8,
        rhs: u8,
        then_v: u8,
        else_v: u8,
    },
}

/// One lane of a `K`-variable coupled affine modular recurrence in `IrInst::CoupledModSum`.
/// Each step updates `s[i]` in ascending lane order `0..K`:
/// `s_new[i] = (s_old[i] * mul + (other_coeff * s_ref) + add) % modulus`
/// where `s_ref` is `s_new[other_idx]` if `other_is_new` (guaranteed `other_idx < i`)
/// or `s_old[other_idx]` otherwise.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CoupledModLane {
    pub init: VReg,
    pub mul: i64,
    pub add: i64,
    pub other: Option<(u8, i64, bool)>,
    pub acc_weight: i64,
}

/// Uniform 64-bit SSA IR instructions. Every value (Int, Bool, Str pointer, heap Ptr) occupies
/// a single 64-bit word so both native x86_64 and WebAssembly backends share a uniform ABI.
/// Wire-encoding kind for values crossing the native `clarity:*` / `node:*` stdlib coprocessor bridge.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum HostValKind {
    Void = 0,
    Int = 1,
    Float = 2,
    Bool = 3,
    Str = 4,
    ListStr = 5,
    ListInt = 6,
    Handle = 7,
    ListHandle = 8,
    ListListStr = 9,
    OptStr = 10,
    OptInt = 11,
    ResultInt = 12,
    ResultFloat = 13,
    ResultBool = 14,
    ResultStr = 15,
    ResultListStr = 16,
    ResultOptStr = 17,
}

impl HostValKind {
    pub fn from_clarity(ty: &Type) -> Self {
        match ty {
            Type::Nothing => Self::Void,
            Type::Whole => Self::Int,
            Type::Decimal => Self::Float,
            Type::Flag => Self::Bool,
            Type::Text | Type::TemplateLiteral(_) => Self::Str,
            Type::List(inner) => match inner.as_ref() {
                Type::Text | Type::TemplateLiteral(_) => Self::ListStr,
                Type::Whole => Self::ListInt,
                Type::List(inner2)
                    if matches!(inner2.as_ref(), Type::Text | Type::TemplateLiteral(_)) =>
                {
                    Self::ListListStr
                }
                _ => Self::ListHandle,
            },
            Type::Optional(inner) => match inner.as_ref() {
                Type::Whole => Self::OptInt,
                _ => Self::OptStr,
            },
            Type::Result(ok, _) => match ok.as_ref() {
                Type::Whole => Self::ResultInt,
                Type::Decimal => Self::ResultFloat,
                Type::Flag => Self::ResultBool,
                Type::Text | Type::TemplateLiteral(_) => Self::ResultStr,
                Type::List(_) => Self::ResultListStr,
                Type::Optional(_) => Self::ResultOptStr,
                _ => Self::ResultStr,
            },
            _ => Self::Handle,
        }
    }

    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Void),
            1 => Some(Self::Int),
            2 => Some(Self::Float),
            3 => Some(Self::Bool),
            4 => Some(Self::Str),
            5 => Some(Self::ListStr),
            6 => Some(Self::ListInt),
            7 => Some(Self::Handle),
            8 => Some(Self::ListHandle),
            9 => Some(Self::ListListStr),
            10 => Some(Self::OptStr),
            11 => Some(Self::OptInt),
            12 => Some(Self::ResultInt),
            13 => Some(Self::ResultFloat),
            14 => Some(Self::ResultBool),
            15 => Some(Self::ResultStr),
            16 => Some(Self::ResultListStr),
            17 => Some(Self::ResultOptStr),
            _ => None,
        }
    }
}

/// Element width for direct C-pointer memory load/store intrinsics.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CMemWidth {
    I64,
    F64,
    U8,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IrInst {
    ConstInt {
        dst: VReg,
        value: i64,
    },
    /// 64-bit IEEE-754 float stored as raw bits in the uniform 64-bit VReg ABI.
    ConstFloat {
        dst: VReg,
        bits: u64,
    },
    ConstBool {
        dst: VReg,
        value: bool,
    },
    ConstStr {
        dst: VReg,
        str_id: u32,
    },
    Copy {
        dst: VReg,
        src: VReg,
    },
    /// Reinterpret raw 64-bit IEEE-754 float bits as a 64-bit signed integer.
    BitcastFloatToInt {
        dst: VReg,
        src: VReg,
    },
    /// Reinterpret a 64-bit signed integer bit pattern as an IEEE-754 float.
    BitcastIntToFloat {
        dst: VReg,
        src: VReg,
    },
    /// Branchless conditional select: `if cond != 0 { then_val } else { else_val }`.
    Select {
        dst: VReg,
        cond: VReg,
        then_val: VReg,
        else_val: VReg,
    },
    LoadSlot {
        dst: VReg,
        slot: SlotId,
    },
    StoreSlot {
        slot: SlotId,
        val: VReg,
    },
    BinOp {
        dst: VReg,
        op: IrBinOp,
        lhs: VReg,
        rhs: VReg,
    },
    UnaryOp {
        dst: VReg,
        op: IrUnaryOp,
        src: VReg,
    },
    Clamp {
        dst: VReg,
        val: VReg,
        low: VReg,
        high: VReg,
    },
    PercentRound {
        dst: VReg,
        val: VReg,
        rate: VReg,
        subtract: bool,
    },
    /// Explicit safety check before division/modulo; `ir::opt` eliminates this when `dvc4` proves `val != 0`.
    AssertNonZero {
        val: VReg,
        reason: String,
    },
    /// Explicit bounds check; `ir::opt` eliminates this when `dvc4` proves `0 <= idx < len(list)`.
    AssertInBounds {
        list: VReg,
        idx: VReg,
        reason: String,
    },
    IntToStr {
        dst: VReg,
        val: VReg,
    },
    FloatToStr {
        dst: VReg,
        val: VReg,
    },
    BoolToStr {
        dst: VReg,
        val: VReg,
    },
    StrConcat {
        dst: VReg,
        lhs: VReg,
        rhs: VReg,
    },
    StrContains {
        dst: VReg,
        haystack: VReg,
        needle: VReg,
    },
    Print {
        val: VReg,
    },
    FileRead {
        dst: VReg,
        path: VReg,
    },
    FileWrite {
        path: VReg,
        content: VReg,
    },
    ClockMs {
        dst: VReg,
    },
    TcpServeHttpOnce {
        dst: VReg,
        port: VReg,
        body: VReg,
    },
    AllocRecord {
        dst: VReg,
        fields: Vec<VReg>,
    },
    LoadField {
        dst: VReg,
        ptr: VReg,
        field_idx: u32,
    },
    ListNew {
        dst: VReg,
        elems: Vec<VReg>,
    },
    ListLen {
        dst: VReg,
        list: VReg,
    },
    ListAppend {
        list: VReg,
        val: VReg,
    },
    ListGetOrDefault {
        dst: VReg,
        list: VReg,
        idx: VReg,
        default: VReg,
    },
    /// Unchecked direct element load `*(list.data + idx * 8)`.
    /// Emitted only after `dvc4`/loop-bound proof guarantees `0 <= idx < list.len`.
    ListGet {
        dst: VReg,
        list: VReg,
        idx: VReg,
    },
    /// Unchecked in-place element store `*(list.data + idx * 8) = val`.
    /// Preceded by `AssertInBounds` during lowering (eliminated when `dvc4` proves bounds).
    ListSet {
        list: VReg,
        idx: VReg,
        val: VReg,
    },
    ListTake {
        dst: VReg,
        list: VReg,
        count: VReg,
    },
    /// Bulk sum reduction over all elements of a list (`is_float == false` => wrapping i64 SIMD sum,
    /// `is_float == true && !associative` => strict left-to-right IEEE-754 f64 sum,
    /// `is_float == true && associative` => opt-in associative SIMD f64 sum).
    ListSum {
        dst: VReg,
        list: VReg,
        is_float: bool,
        associative: bool,
    },
    /// Contiguous dot product `sum_{j=0..n-1} lhs[j] * rhs[j]` where `n = min(max(len,0), lhs.len, rhs.len)`.
    ListDot {
        dst: VReg,
        lhs: VReg,
        rhs: VReg,
        len: VReg,
        is_float: bool,
        associative: bool,
    },
    /// Exact wrapping `i64` weighted sum `sum_{j=0..n-1} sum_k terms[k].1 * terms[k].0[j]`
    /// where `n = min(max(len,0), min_k terms[k].0.len)`.
    ListWeightedSum {
        dst: VReg,
        terms: Vec<(VReg, i64)>,
        len: VReg,
    },
    /// Bit-exact IEEE-754 dense float matrix multiplication total sum:
    /// `sum_{i=0..rows-1} sum_{j=0..cols-1} (sum_{k=0..inner-1} a[i*inner+k] * b[k*cols+j])`.
    MatMulSum {
        dst: VReg,
        a: VReg,
        b: VReg,
        rows: VReg,
        inner: VReg,
        cols: VReg,
    },
    /// Bit-exact IEEE-754 outer-loop float SIMD kernel across `chains` independent lanes
    /// running `init_ops` once and `body_ops` `steps` times per lane, summed in strict lane order.
    SimdFloatBatch {
        dst: VReg,
        chains: VReg,
        steps: VReg,
        inputs: Vec<VReg>,
        num_regs: u8,
        init_ops: Vec<SimdFloatOp>,
        body_ops: Vec<SimdFloatOp>,
        result_reg: u8,
    },
    /// Exact wrapping `i64` sum of a coupled `K`-variable (`2..=8`) affine modular recurrence
    /// modulo `modulus` (`2 <= modulus <= i32::MAX`) over `steps` iterations.
    CoupledModSum {
        dst: VReg,
        modulus: i64,
        steps: VReg,
        lanes: Vec<CoupledModLane>,
    },
    /// Allocates an empty open-addressed hash map (`key_is_str == true` for `Text` keys, else 64-bit word keys).
    MapNew {
        dst: VReg,
        key_is_str: bool,
    },
    MapSet {
        map: VReg,
        key: VReg,
        val: VReg,
        key_is_str: bool,
    },
    MapGetOrDefault {
        dst: VReg,
        map: VReg,
        key: VReg,
        default: VReg,
        key_is_str: bool,
    },
    MapHas {
        dst: VReg,
        map: VReg,
        key: VReg,
        key_is_str: bool,
    },
    MapRemove {
        map: VReg,
        key: VReg,
        key_is_str: bool,
    },
    MapLen {
        dst: VReg,
        map: VReg,
    },
    /// Exact wrapping `i64` sum `sum_{k=1..=steps} s_k` of the modular linear recurrence
    /// `s_k = (s_{k-1} * mul + add) % modulus` starting from `s_0 = init`.
    /// Preconditions guaranteed by `ir::opt`:
    /// `2 <= modulus <= i32::MAX as i64`, `0 <= mul < modulus`, `0 <= add < modulus`,
    /// and when `steps > 0`, `0 <= init < modulus`. Returns `0` when `steps <= 0`.
    ModLinearSum {
        dst: VReg,
        init: VReg,
        mul: i64,
        add: i64,
        modulus: i64,
        steps: VReg,
    },
    /// Allocates a capability handler vtable: each entry pairs a lowered handler `FuncId`
    /// (which takes `(env_ptr, method_args...)`) with the captured environment `VReg`s.
    AllocCap {
        dst: VReg,
        methods: Vec<(FuncId, Vec<VReg>)>,
    },
    Call {
        dst: Option<VReg>,
        func: FuncId,
        args: Vec<VReg>,
    },
    CallCap {
        dst: Option<VReg>,
        cap: VReg,
        method_idx: u32,
        args: Vec<VReg>,
    },
    /// Direct C ABI dynamic shared-library call (ELF64 `DT_NEEDED`+GOT / PE32+ IAT / Mach-O / Wasm).
    CCall {
        dst: Option<VReg>,
        library: String,
        symbol: String,
        arg_types: Vec<IrType>,
        ret_type: IrType,
        c_arg_types: Vec<CAbiType>,
        c_ret_type: Option<CAbiType>,
        variadic_fixed: Option<usize>,
        args: Vec<VReg>,
    },
    /// Produce a C-ABI function pointer trampoline invoking a Clarity function as a callback.
    CCallbackPtr {
        dst: VReg,
        func: FuncId,
        param_types: Vec<CAbiType>,
        ret_type: CAbiType,
    },
    /// Read a primitive scalar (`int64_t`, `double`, or `uint8_t`) from a raw C memory address.
    CMemRead {
        dst: VReg,
        ptr: VReg,
        width: CMemWidth,
    },
    /// Write a primitive scalar (`int64_t`, `double`, or `uint8_t`) to a raw C memory address.
    CMemWrite {
        ptr: VReg,
        val: VReg,
        width: CMemWidth,
    },
    /// Copy a NUL-terminated C string (`const char*`) at `ptr` into a Clarity `Text` string.
    CReadCStr {
        dst: VReg,
        ptr: VReg,
    },
    /// Direct-native `clarity:*` / `node:*` standard-library runtime call.
    HostStdCall {
        dst: Option<VReg>,
        module: String,
        func: String,
        arg_kinds: Vec<HostValKind>,
        ret_kind: HostValKind,
        args: Vec<VReg>,
    },
    Nop,
}

impl IrInst {
    pub fn dst(&self) -> Option<VReg> {
        match self {
            Self::ConstInt { dst, .. }
            | Self::ConstFloat { dst, .. }
            | Self::ConstBool { dst, .. }
            | Self::ConstStr { dst, .. }
            | Self::Copy { dst, .. }
            | Self::BitcastFloatToInt { dst, .. }
            | Self::BitcastIntToFloat { dst, .. }
            | Self::Select { dst, .. }
            | Self::LoadSlot { dst, .. }
            | Self::BinOp { dst, .. }
            | Self::UnaryOp { dst, .. }
            | Self::Clamp { dst, .. }
            | Self::PercentRound { dst, .. }
            | Self::IntToStr { dst, .. }
            | Self::FloatToStr { dst, .. }
            | Self::BoolToStr { dst, .. }
            | Self::StrConcat { dst, .. }
            | Self::StrContains { dst, .. }
            | Self::AllocRecord { dst, .. }
            | Self::LoadField { dst, .. }
            | Self::ListNew { dst, .. }
            | Self::ListLen { dst, .. }
            | Self::ListGetOrDefault { dst, .. }
            | Self::ListGet { dst, .. }
            | Self::ListTake { dst, .. }
            | Self::ListSum { dst, .. }
            | Self::ListDot { dst, .. }
            | Self::ListWeightedSum { dst, .. }
            | Self::MatMulSum { dst, .. }
            | Self::SimdFloatBatch { dst, .. }
            | Self::CoupledModSum { dst, .. }
            | Self::MapNew { dst, .. }
            | Self::MapGetOrDefault { dst, .. }
            | Self::MapHas { dst, .. }
            | Self::MapLen { dst, .. }
            | Self::ModLinearSum { dst, .. }
            | Self::AllocCap { dst, .. }
            | Self::CCallbackPtr { dst, .. }
            | Self::CMemRead { dst, .. }
            | Self::CReadCStr { dst, .. }
            | Self::FileRead { dst, .. }
            | Self::ClockMs { dst, .. }
            | Self::TcpServeHttpOnce { dst, .. } => Some(*dst),
            Self::Call { dst, .. }
            | Self::CallCap { dst, .. }
            | Self::CCall { dst, .. }
            | Self::HostStdCall { dst, .. } => *dst,
            Self::StoreSlot { .. }
            | Self::AssertNonZero { .. }
            | Self::AssertInBounds { .. }
            | Self::Print { .. }
            | Self::FileWrite { .. }
            | Self::ListAppend { .. }
            | Self::ListSet { .. }
            | Self::MapSet { .. }
            | Self::MapRemove { .. }
            | Self::CMemWrite { .. }
            | Self::Nop => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IrTerminator {
    Jump(BlockId),
    Branch {
        cond: VReg,
        then_bb: BlockId,
        else_bb: BlockId,
    },
    Return(Option<VReg>),
    Trap(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IrBlock {
    pub id: BlockId,
    pub label: String,
    pub insts: Vec<IrInst>,
    pub term: IrTerminator,
}

/// Verified precondition/refinement assumptions attached to an `IrFunction` so `ir::opt`
/// can use `dvc4` to eliminate redundant runtime checks and prune impossible branches.
#[derive(Debug, Clone, Default)]
pub struct IrProofHints {
    pub vars: BTreeMap<String, VarSort>,
    pub preconditions: Vec<Formula>,
    pub is_pure: bool,
}

#[derive(Debug, Clone)]
pub struct IrFunction {
    pub id: FuncId,
    pub name: String,
    pub params: Vec<(String, IrType)>,
    pub param_vregs: Vec<VReg>,
    pub return_type: IrType,
    pub slots: Vec<(String, IrType)>,
    pub vreg_types: Vec<IrType>,
    pub blocks: Vec<IrBlock>,
    pub hints: IrProofHints,
    pub is_handler_thunk: bool,
}

#[derive(Debug, Clone)]
pub struct IrProgram {
    pub project_name: String,
    pub functions: Vec<IrFunction>,
    pub entry: Option<FuncId>,
    pub strings: Vec<String>,
}

impl IrProgram {
    pub fn func(&self, id: FuncId) -> &IrFunction {
        &self.functions[id.0 as usize]
    }
}

/// Lowers a type-checked Clarity program into SSA IR.
pub fn lower_program(program: &CheckedProgram) -> Result<IrProgram, String> {
    let handled_caps = crate::codegen::program_handled_caps(program);
    let mut ctx = ProgramLowerer {
        program,
        func_ids: HashMap::new(),
        cps_func_ids: HashMap::new(),
        id_k_func_id: None,
        handled_caps,
        model_create_ids: HashMap::new(),
        model_step_ids: HashMap::new(),
        functions: Vec::new(),
        strings: Vec::new(),
        string_map: HashMap::new(),
        record_fields: HashMap::new(),
        cap_methods: HashMap::new(),
    };

    // Index records and capabilities for stable field/method offsets.
    for module in &program.modules {
        for rec in &module.records {
            let mut fidx = HashMap::new();
            for (i, (fname, _)) in rec.fields.iter().enumerate() {
                fidx.insert(fname.clone(), i as u32);
            }
            ctx.record_fields.insert((module.id, rec.name.clone()), fidx);
        }
        for cap in &module.capabilities {
            let mut midx = HashMap::new();
            for (i, m) in cap.methods.iter().enumerate() {
                midx.insert(m.name.clone(), i as u32);
            }
            ctx.cap_methods.insert((module.id, cap.name.clone()), midx);
        }
    }

    // Reserve FuncIds for all module functions and model state machines first.
    let entry_module_id = program
        .modules
        .get(program.entry_module_index)
        .map(|m| m.id);
    let mut entry = None;
    for module in &program.modules {
        if module.node_builtin.is_some() {
            continue;
        }
        let is_entry_module = Some(module.id) == entry_module_id;
        for func in &module.functions {
            let id = FuncId(ctx.functions.len() as u32);
            ctx.func_ids.insert((module.id, func.name.clone()), id);
            if is_entry_module && func.name == "main" {
                entry = Some(id);
            }
            let full_name = if is_entry_module || func.name == "main" {
                func.name.clone()
            } else {
                format!("{}__{}", module.name, func.name)
            };
            ctx.functions.push(IrFunction {
                id,
                name: full_name.clone(),
                params: Vec::new(),
                param_vregs: Vec::new(),
                return_type: IrType::from_clarity(&func.return_type),
                slots: Vec::new(),
                vreg_types: Vec::new(),
                blocks: Vec::new(),
                hints: IrProofHints::default(),
                is_handler_thunk: false,
            });
            if !ctx.handled_caps.is_empty()
                && !func.is_async
                && !func.is_generator
                && matches!(func.body, CheckedFunctionBody::Portable(_))
                && func
                    .runtime_caps
                    .iter()
                    .any(|(c, _)| ctx.handled_caps.contains(c))
            {
                let cps_id = FuncId(ctx.functions.len() as u32);
                ctx.cps_func_ids
                    .insert((module.id, func.name.clone()), cps_id);
                ctx.functions.push(IrFunction {
                    id: cps_id,
                    name: format!("{}__cps", full_name),
                    params: Vec::new(),
                    param_vregs: Vec::new(),
                    return_type: IrType::Int,
                    slots: Vec::new(),
                    vreg_types: Vec::new(),
                    blocks: Vec::new(),
                    hints: IrProofHints::default(),
                    is_handler_thunk: true,
                });
            }
        }
        for model in &module.models {
            let cid = FuncId(ctx.functions.len() as u32);
            ctx.model_create_ids.insert((module.id, model.name.clone()), cid);
            ctx.functions.push(IrFunction {
                id: cid,
                name: format!("create_{}", to_snake(&model.name)),
                params: Vec::new(),
                param_vregs: Vec::new(),
                return_type: IrType::Ptr,
                slots: Vec::new(),
                vreg_types: Vec::new(),
                blocks: Vec::new(),
                hints: IrProofHints::default(),
                is_handler_thunk: false,
            });

            let sid = FuncId(ctx.functions.len() as u32);
            ctx.model_step_ids.insert((module.id, model.name.clone()), sid);
            ctx.functions.push(IrFunction {
                id: sid,
                name: format!("step_{}", to_snake(&model.name)),
                params: Vec::new(),
                param_vregs: Vec::new(),
                return_type: IrType::Ptr,
                slots: Vec::new(),
                vreg_types: Vec::new(),
                blocks: Vec::new(),
                hints: IrProofHints::default(),
                is_handler_thunk: false,
            });
        }
    }

    // Lower every module function body and model state machine.
    for module in &program.modules {
        if module.node_builtin.is_some() {
            continue;
        }
        for func in &module.functions {
            let id = ctx.func_ids[&(module.id, func.name.clone())];
            let lowered = ctx.lower_function(id, module.id, func)?;
            ctx.functions[id.0 as usize] = lowered;
            if let Some(&cps_id) = ctx.cps_func_ids.get(&(module.id, func.name.clone())) {
                let lowered_cps = ctx.lower_cps_function(cps_id, module.id, func)?;
                ctx.functions[cps_id.0 as usize] = lowered_cps;
            }
        }
        for model in &module.models {
            let cid = ctx.model_create_ids[&(module.id, model.name.clone())];
            let sid = ctx.model_step_ids[&(module.id, model.name.clone())];
            let (create_fn, step_fn) = ctx.lower_model(cid, sid, module.id, model)?;
            ctx.functions[cid.0 as usize] = create_fn;
            ctx.functions[sid.0 as usize] = step_fn;
        }
    }

    Ok(IrProgram {
        project_name: program.config.name.clone(),
        functions: ctx.functions,
        entry,
        strings: ctx.strings,
    })
}

struct ProgramLowerer<'a> {
    program: &'a CheckedProgram,
    func_ids: HashMap<(usize, String), FuncId>,
    cps_func_ids: HashMap<(usize, String), FuncId>,
    id_k_func_id: Option<FuncId>,
    handled_caps: BTreeSet<String>,
    model_create_ids: HashMap<(usize, String), FuncId>,
    model_step_ids: HashMap<(usize, String), FuncId>,
    functions: Vec<IrFunction>,
    strings: Vec<String>,
    string_map: HashMap<String, u32>,
    record_fields: HashMap<(usize, String), HashMap<String, u32>>,
    cap_methods: HashMap<(usize, String), HashMap<String, u32>>,
}

impl<'a> ProgramLowerer<'a> {
    fn intern_str(&mut self, s: &str) -> u32 {
        if let Some(&id) = self.string_map.get(s) {
            return id;
        }
        let id = self.strings.len() as u32;
        self.strings.push(s.to_string());
        self.string_map.insert(s.to_string(), id);
        id
    }

    fn lower_c_callback_lambda(
        &mut self,
        module_id: usize,
        params: &[(String, Type)],
        ret_ty: &Type,
        body: &crate::types::CheckedLambdaBody,
    ) -> Result<FuncId, String> {
        let id = FuncId(self.functions.len() as u32);
        let name = format!("__c_cb_{}", id.0);
        let ir_ret = IrType::from_clarity(ret_ty);
        self.functions.push(IrFunction {
            id,
            name: name.clone(),
            params: Vec::new(),
            param_vregs: Vec::new(),
            return_type: ir_ret,
            slots: Vec::new(),
            vreg_types: Vec::new(),
            blocks: Vec::new(),
            hints: IrProofHints::default(),
            is_handler_thunk: false,
        });
        let mut fb = FnBuilder::new(id, name, ir_ret, module_id, false);
        for (pname, pty) in params {
            let ir_ty = IrType::from_clarity(pty);
            let vreg = fb.add_param(pname.clone(), ir_ty);
            let slot = fb.alloc_slot(pname.clone(), ir_ty);
            fb.emit(IrInst::StoreSlot { slot, val: vreg });
            fb.locals.insert(pname.clone(), (slot, pty.clone()));
        }
        match body {
            crate::types::CheckedLambdaBody::Expr(expr) => {
                let v = fb.lower_expr(self, expr)?;
                if ir_ret == IrType::Void {
                    fb.terminate(IrTerminator::Return(None));
                } else {
                    fb.terminate(IrTerminator::Return(Some(v)));
                }
            }
            crate::types::CheckedLambdaBody::Block(stmts) => {
                fb.lower_stmts(self, stmts)?;
                if !fb.cur_terminated() {
                    if ir_ret == IrType::Void {
                        fb.terminate(IrTerminator::Return(None));
                    } else {
                        let zero = fb.fresh_vreg(ir_ret);
                        fb.emit(IrInst::ConstInt {
                            dst: zero,
                            value: 0,
                        });
                        fb.terminate(IrTerminator::Return(Some(zero)));
                    }
                }
            }
        }
        self.functions[id.0 as usize] = fb.finish();
        Ok(id)
    }

    fn lower_function(
        &mut self,
        id: FuncId,
        module_id: usize,
        func: &CheckedFunction,
    ) -> Result<IrFunction, String> {
        let name = self.functions[id.0 as usize].name.clone();
        let ret_ty = IrType::from_clarity(&func.return_type);
        let mut fb = FnBuilder::new(id, name, ret_ty, module_id, false);

        for (pname, pty) in &func.params {
            let ir_ty = IrType::from_clarity(pty);
            let vreg = fb.add_param(pname.clone(), ir_ty);
            let slot = fb.alloc_slot(pname.clone(), ir_ty);
            fb.emit(IrInst::StoreSlot { slot, val: vreg });
            fb.locals.insert(pname.clone(), (slot, pty.clone()));
        }
        for (cap_name, cap_mod_id) in &func.runtime_caps {
            let cap_param = format!("__cap_{}", cap_name.to_ascii_lowercase());
            let vreg = fb.add_param(cap_param.clone(), IrType::Ptr);
            let slot = fb.alloc_slot(cap_param, IrType::Ptr);
            fb.emit(IrInst::StoreSlot { slot, val: vreg });
            fb.caps.insert(cap_name.clone(), (slot, *cap_mod_id));
        }

        // Collect dvc4 proof hints from parameter refinements and `require` clauses.
        fb.hints = extract_proof_hints(self.program, func);

        let stmts = match &func.body {
            CheckedFunctionBody::Portable(s) => s.as_slice(),
            CheckedFunctionBody::TargetSpecific(map) => map
                .get(&crate::ast::Target::Rust)
                .or_else(|| map.values().next())
                .map(Vec::as_slice)
                .unwrap_or(&[]),
        };

        fb.lower_stmts(self, stmts)?;
        if !fb.cur_terminated() {
            if ret_ty == IrType::Void {
                fb.terminate(IrTerminator::Return(None));
            } else {
                let zero = fb.fresh_vreg(ret_ty);
                fb.emit(IrInst::ConstInt {
                    dst: zero,
                    value: 0,
                });
                fb.terminate(IrTerminator::Return(Some(zero)));
            }
        }
        Ok(fb.finish())
    }

    fn lower_model(
        &mut self,
        cid: FuncId,
        sid: FuncId,
        module_id: usize,
        model: &CheckedModel,
    ) -> Result<(IrFunction, IrFunction), String> {
        // create_<model>() -> ptr to record of state_fields
        let cname = self.functions[cid.0 as usize].name.clone();
        let mut cfb = FnBuilder::new(cid, cname, IrType::Ptr, module_id, false);
        let mut init_vals = Vec::with_capacity(model.state_fields.len());
        for sf in &model.state_fields {
            init_vals.push(cfb.lower_expr(self, &sf.initial)?);
        }
        let rec = cfb.fresh_vreg(IrType::Ptr);
        cfb.emit(IrInst::AllocRecord {
            dst: rec,
            fields: init_vals,
        });
        cfb.terminate(IrTerminator::Return(Some(rec)));
        let create_fn = cfb.finish();

        // step_<model>(state: ptr, action: i64) -> ptr to [ok_bool, next_state_ptr]
        let sname = self.functions[sid.0 as usize].name.clone();
        let mut sfb = FnBuilder::new(sid, sname, IrType::Ptr, module_id, false);
        let state_v = sfb.add_param("state".to_string(), IrType::Ptr);
        let action_v = sfb.add_param("action".to_string(), IrType::Int);

        let mut field_slots = Vec::with_capacity(model.state_fields.len());
        for (i, sf) in model.state_fields.iter().enumerate() {
            let fty = IrType::from_clarity(&sf.ty);
            let fv = sfb.fresh_vreg(fty);
            sfb.emit(IrInst::LoadField {
                dst: fv,
                ptr: state_v,
                field_idx: i as u32,
            });
            let slot = sfb.alloc_slot(sf.name.clone(), fty);
            sfb.emit(IrInst::StoreSlot { slot, val: fv });
            sfb.locals.insert(sf.name.clone(), (slot, sf.ty.clone()));
            field_slots.push((slot, fty));
        }

        let fail_bb = sfb.new_block("step_err");
        for (idx, tr) in model.transitions.iter().enumerate() {
            let match_bb = sfb.new_block(&format!("tr_{}", tr.name));
            let next_bb = sfb.new_block(&format!("tr_next_{}", idx));
            let cidx = sfb.fresh_vreg(IrType::Int);
            sfb.emit(IrInst::ConstInt {
                dst: cidx,
                value: idx as i64,
            });
            let eq = sfb.fresh_vreg(IrType::Bool);
            sfb.emit(IrInst::BinOp {
                dst: eq,
                op: IrBinOp::Eq,
                lhs: action_v,
                rhs: cidx,
            });
            sfb.terminate(IrTerminator::Branch {
                cond: eq,
                then_bb: match_bb,
                else_bb: next_bb,
            });

            sfb.switch_to(match_bb);
            if let Some(guard) = &tr.guard {
                let gval = sfb.lower_expr(self, guard)?;
                let body_bb = sfb.new_block(&format!("tr_body_{}", tr.name));
                sfb.terminate(IrTerminator::Branch {
                    cond: gval,
                    then_bb: body_bb,
                    else_bb: fail_bb,
                });
                sfb.switch_to(body_bb);
            }
            sfb.lower_stmts(self, &tr.body)?;
            let mut next_fields = Vec::with_capacity(field_slots.len());
            for &(slot, fty) in &field_slots {
                let v = sfb.fresh_vreg(fty);
                sfb.emit(IrInst::LoadSlot { dst: v, slot });
                next_fields.push(v);
            }
            let next_state = sfb.fresh_vreg(IrType::Ptr);
            sfb.emit(IrInst::AllocRecord {
                dst: next_state,
                fields: next_fields,
            });
            let ok_flag = sfb.fresh_vreg(IrType::Bool);
            sfb.emit(IrInst::ConstBool {
                dst: ok_flag,
                value: true,
            });
            let ok_pair = sfb.fresh_vreg(IrType::Ptr);
            sfb.emit(IrInst::AllocRecord {
                dst: ok_pair,
                fields: vec![ok_flag, next_state],
            });
            sfb.terminate(IrTerminator::Return(Some(ok_pair)));

            sfb.switch_to(next_bb);
        }
        sfb.terminate(IrTerminator::Jump(fail_bb));

        sfb.switch_to(fail_bb);
        let err_flag = sfb.fresh_vreg(IrType::Bool);
        sfb.emit(IrInst::ConstBool {
            dst: err_flag,
            value: false,
        });
        let err_pair = sfb.fresh_vreg(IrType::Ptr);
        sfb.emit(IrInst::AllocRecord {
            dst: err_pair,
            fields: vec![err_flag, state_v],
        });
        sfb.terminate(IrTerminator::Return(Some(err_pair)));

        Ok((create_fn, sfb.finish()))
    }

    fn lower_handler_thunk(
        &mut self,
        module_id: usize,
        cap_name: &str,
        handler: &CheckedCapabilityHandlerMethod,
        captured: &[(String, Type)],
        outer_caps: &HashMap<String, (SlotId, usize)>,
    ) -> Result<FuncId, String> {
        let id = FuncId(self.functions.len() as u32);
        let thunk_name = format!(
            "__handler_{}_{}_{}",
            to_snake(cap_name),
            to_snake(&handler.name),
            id.0
        );
        let ret_ty = IrType::from_clarity(&handler.return_type);
        // Reserve slot so nested handlers inside this handler get unique IDs.
        self.functions.push(IrFunction {
            id,
            name: thunk_name.clone(),
            params: Vec::new(),
            param_vregs: Vec::new(),
            return_type: ret_ty,
            slots: Vec::new(),
            vreg_types: Vec::new(),
            blocks: Vec::new(),
            hints: IrProofHints::default(),
            is_handler_thunk: true,
        });

        let mut fb = FnBuilder::new(id, thunk_name, ret_ty, module_id, true);
        let env_v = fb.add_param("__env".to_string(), IrType::Ptr);

        // Unpack captured outer locals & capabilities from __env record.
        let mut env_idx = 0u32;
        for (cname, cty) in captured {
            let ir_ty = IrType::from_clarity(cty);
            let loaded = fb.fresh_vreg(ir_ty);
            fb.emit(IrInst::LoadField {
                dst: loaded,
                ptr: env_v,
                field_idx: env_idx,
            });
            env_idx += 1;
            let slot = fb.alloc_slot(cname.clone(), ir_ty);
            fb.emit(IrInst::StoreSlot { slot, val: loaded });
            fb.locals.insert(cname.clone(), (slot, cty.clone()));
        }
        let mut cap_names: Vec<(String, usize)> = outer_caps
            .iter()
            .map(|(k, (_, m))| (k.clone(), *m))
            .collect();
        cap_names.sort_by(|a, b| a.0.cmp(&b.0));
        for (cname, cmod) in cap_names {
            let loaded = fb.fresh_vreg(IrType::Ptr);
            fb.emit(IrInst::LoadField {
                dst: loaded,
                ptr: env_v,
                field_idx: env_idx,
            });
            env_idx += 1;
            let slot = fb.alloc_slot(format!("__cap_{}", cname.to_ascii_lowercase()), IrType::Ptr);
            fb.emit(IrInst::StoreSlot { slot, val: loaded });
            fb.caps.insert(cname, (slot, cmod));
        }

        // Bind handler method parameters.
        for (pname, pty) in &handler.params {
            let ir_ty = IrType::from_clarity(pty);
            let pv = fb.add_param(pname.clone(), ir_ty);
            let slot = fb.alloc_slot(pname.clone(), ir_ty);
            fb.emit(IrInst::StoreSlot { slot, val: pv });
            fb.locals.insert(pname.clone(), (slot, pty.clone()));
        }

        fb.lower_stmts(self, &handler.body)?;
        if !fb.cur_terminated() {
            if ret_ty == IrType::Void {
                fb.terminate(IrTerminator::Return(None));
            } else {
                let zero = fb.fresh_vreg(ret_ty);
                fb.emit(IrInst::ConstInt {
                    dst: zero,
                    value: 0,
                });
                fb.terminate(IrTerminator::Return(Some(zero)));
            }
        }
        self.functions[id.0 as usize] = fb.finish();
        Ok(id)
    }

    fn ensure_id_k_thunk(&mut self) -> FuncId {
        if let Some(id) = self.id_k_func_id {
            return id;
        }
        let id = FuncId(self.functions.len() as u32);
        let mut fb = FnBuilder::new(id, "__cps_id_k".to_string(), IrType::Int, 0, true);
        let _env = fb.add_param("__env".to_string(), IrType::Ptr);
        let val = fb.add_param("__val".to_string(), IrType::Int);
        fb.terminate(IrTerminator::Return(Some(val)));
        self.functions.push(fb.finish());
        self.id_k_func_id = Some(id);
        id
    }

    fn lower_cps_function(
        &mut self,
        id: FuncId,
        module_id: usize,
        func: &CheckedFunction,
    ) -> Result<IrFunction, String> {
        let name = self.functions[id.0 as usize].name.clone();
        let mut fb = FnBuilder::new(id, name, IrType::Int, module_id, true);

        for (pname, pty) in &func.params {
            let ir_ty = IrType::from_clarity(pty);
            let vreg = fb.add_param(pname.clone(), ir_ty);
            let slot = fb.alloc_slot(pname.clone(), ir_ty);
            fb.emit(IrInst::StoreSlot { slot, val: vreg });
            fb.locals.insert(pname.clone(), (slot, pty.clone()));
        }
        for (cap_name, cap_mod_id) in &func.runtime_caps {
            let cap_param = format!("__cap_{}", cap_name.to_ascii_lowercase());
            let vreg = fb.add_param(cap_param.clone(), IrType::Ptr);
            let slot = fb.alloc_slot(cap_param, IrType::Ptr);
            fb.emit(IrInst::StoreSlot { slot, val: vreg });
            fb.caps.insert(cap_name.clone(), (slot, *cap_mod_id));
        }
        let k_vreg = fb.add_param("__k".to_string(), IrType::Ptr);
        let k_slot = fb.alloc_slot("__k".to_string(), IrType::Ptr);
        fb.emit(IrInst::StoreSlot {
            slot: k_slot,
            val: k_vreg,
        });
        fb.k_slot = Some(k_slot);

        let stmts = match &func.body {
            CheckedFunctionBody::Portable(s) => s.as_slice(),
            CheckedFunctionBody::TargetSpecific(_) => &[],
        };
        fb.lower_cps_stmts(self, stmts)?;
        if !fb.cur_terminated() {
            fb.emit_invoke_k(None);
        }
        Ok(fb.finish())
    }

    fn lower_effect_handler_thunk(
        &mut self,
        module_id: usize,
        cap_name: &str,
        handler: &CheckedCapabilityHandlerMethod,
        captured: &[(String, Type)],
        outer_caps: &HashMap<String, (SlotId, usize)>,
    ) -> Result<FuncId, String> {
        let id = FuncId(self.functions.len() as u32);
        let thunk_name = format!(
            "__eff_handler_{}_{}_{}",
            to_snake(cap_name),
            to_snake(&handler.name),
            id.0
        );
        self.functions.push(IrFunction {
            id,
            name: thunk_name.clone(),
            params: Vec::new(),
            param_vregs: Vec::new(),
            return_type: IrType::Int,
            slots: Vec::new(),
            vreg_types: Vec::new(),
            blocks: Vec::new(),
            hints: IrProofHints::default(),
            is_handler_thunk: true,
        });

        let mut fb = FnBuilder::new(id, thunk_name, IrType::Int, module_id, true);
        let env_v = fb.add_param("__env".to_string(), IrType::Ptr);

        let mut env_idx = 0u32;
        for (cname, cty) in captured {
            let ir_ty = IrType::from_clarity(cty);
            let loaded = fb.fresh_vreg(ir_ty);
            fb.emit(IrInst::LoadField {
                dst: loaded,
                ptr: env_v,
                field_idx: env_idx,
            });
            env_idx += 1;
            let slot = fb.alloc_slot(cname.clone(), ir_ty);
            fb.emit(IrInst::StoreSlot { slot, val: loaded });
            fb.locals.insert(cname.clone(), (slot, cty.clone()));
        }
        let mut cap_names: Vec<(String, usize)> = outer_caps
            .iter()
            .map(|(k, (_, m))| (k.clone(), *m))
            .collect();
        cap_names.sort_by(|a, b| a.0.cmp(&b.0));
        for (cname, cmod) in cap_names {
            let loaded = fb.fresh_vreg(IrType::Ptr);
            fb.emit(IrInst::LoadField {
                dst: loaded,
                ptr: env_v,
                field_idx: env_idx,
            });
            env_idx += 1;
            let slot = fb.alloc_slot(format!("__cap_{}", cname.to_ascii_lowercase()), IrType::Ptr);
            fb.emit(IrInst::StoreSlot { slot, val: loaded });
            fb.caps.insert(cname, (slot, cmod));
        }

        for (pname, pty) in &handler.params {
            let ir_ty = IrType::from_clarity(pty);
            let pv = fb.add_param(pname.clone(), ir_ty);
            let slot = fb.alloc_slot(pname.clone(), ir_ty);
            fb.emit(IrInst::StoreSlot { slot, val: pv });
            fb.locals.insert(pname.clone(), (slot, pty.clone()));
        }
        let resume_v = fb.add_param("__resume".to_string(), IrType::Ptr);
        let resume_slot = fb.alloc_slot("__resume".to_string(), IrType::Ptr);
        fb.emit(IrInst::StoreSlot {
            slot: resume_slot,
            val: resume_v,
        });
        fb.resume_slot = Some(resume_slot);

        fb.lower_stmts(self, &handler.body)?;
        if !fb.cur_terminated() {
            let zero = fb.fresh_vreg(IrType::Int);
            fb.emit(IrInst::ConstInt {
                dst: zero,
                value: 0,
            });
            fb.terminate(IrTerminator::Return(Some(zero)));
        }
        self.functions[id.0 as usize] = fb.finish();
        Ok(id)
    }
}

struct FnBuilder {
    id: FuncId,
    name: String,
    module_id: usize,
    params: Vec<(String, IrType)>,
    param_vregs: Vec<VReg>,
    return_type: IrType,
    slots: Vec<(String, IrType)>,
    vreg_types: Vec<IrType>,
    blocks: Vec<IrBlock>,
    cur_bb: BlockId,
    terminated: Vec<bool>,
    locals: HashMap<String, (SlotId, Type)>,
    caps: HashMap<String, (SlotId, usize)>,
    k_slot: Option<SlotId>,
    resume_slot: Option<SlotId>,
    cps_tmp_counter: u32,
    loop_stack: Vec<(BlockId, BlockId)>,
    hints: IrProofHints,
    is_handler_thunk: bool,
}

impl FnBuilder {
    fn new(
        id: FuncId,
        name: String,
        return_type: IrType,
        module_id: usize,
        is_handler_thunk: bool,
    ) -> Self {
        let entry = IrBlock {
            id: BlockId(0),
            label: "entry".to_string(),
            insts: Vec::new(),
            term: IrTerminator::Trap("unterminated block".to_string()),
        };
        Self {
            id,
            name,
            module_id,
            params: Vec::new(),
            param_vregs: Vec::new(),
            return_type,
            slots: Vec::new(),
            vreg_types: Vec::new(),
            blocks: vec![entry],
            cur_bb: BlockId(0),
            terminated: vec![false],
            locals: HashMap::new(),
            caps: HashMap::new(),
            k_slot: None,
            resume_slot: None,
            cps_tmp_counter: 0,
            loop_stack: Vec::new(),
            hints: IrProofHints::default(),
            is_handler_thunk,
        }
    }

    fn fresh_vreg(&mut self, ty: IrType) -> VReg {
        let id = VReg(self.vreg_types.len() as u32);
        self.vreg_types.push(ty);
        id
    }

    fn add_param(&mut self, name: String, ty: IrType) -> VReg {
        let v = self.fresh_vreg(ty);
        self.params.push((name, ty));
        self.param_vregs.push(v);
        v
    }

    fn alloc_slot(&mut self, name: String, ty: IrType) -> SlotId {
        let id = SlotId(self.slots.len() as u32);
        self.slots.push((name, ty));
        id
    }

    fn new_block(&mut self, label: &str) -> BlockId {
        let id = BlockId(self.blocks.len() as u32);
        self.blocks.push(IrBlock {
            id,
            label: format!("{}_{}", label, id.0),
            insts: Vec::new(),
            term: IrTerminator::Trap("unterminated block".to_string()),
        });
        self.terminated.push(false);
        id
    }

    fn switch_to(&mut self, bb: BlockId) {
        self.cur_bb = bb;
    }

    fn cur_terminated(&self) -> bool {
        self.terminated[self.cur_bb.0 as usize]
    }

    fn emit(&mut self, inst: IrInst) {
        if !self.cur_terminated() {
            self.blocks[self.cur_bb.0 as usize].insts.push(inst);
        }
    }

    fn terminate(&mut self, term: IrTerminator) {
        if !self.cur_terminated() {
            self.blocks[self.cur_bb.0 as usize].term = term;
            self.terminated[self.cur_bb.0 as usize] = true;
        }
    }

    fn finish(self) -> IrFunction {
        IrFunction {
            id: self.id,
            name: self.name,
            params: self.params,
            param_vregs: self.param_vregs,
            return_type: self.return_type,
            slots: self.slots,
            vreg_types: self.vreg_types,
            blocks: self.blocks,
            hints: self.hints,
            is_handler_thunk: self.is_handler_thunk,
        }
    }

    fn lower_stmts(&mut self, ctx: &mut ProgramLowerer<'_>, stmts: &[CheckedStmt]) -> Result<(), String> {
        for stmt in stmts {
            if self.cur_terminated() {
                break;
            }
            self.lower_stmt(ctx, stmt)?;
        }
        Ok(())
    }

    fn lower_stmt(&mut self, ctx: &mut ProgramLowerer<'_>, stmt: &CheckedStmt) -> Result<(), String> {
        match &stmt.kind {
            CheckedStmtKind::Let { name, ty, value, .. } => {
                let v = self.lower_expr(ctx, value)?;
                let ir_ty = IrType::from_clarity(ty);
                let slot = self.alloc_slot(name.clone(), ir_ty);
                self.emit(IrInst::StoreSlot { slot, val: v });
                self.locals.insert(name.clone(), (slot, ty.clone()));
            }
            CheckedStmtKind::Set { name, value } => {
                let v = self.lower_expr(ctx, value)?;
                let (slot, _) = self
                    .locals
                    .get(name)
                    .cloned()
                    .ok_or_else(|| format!("IR lowering: undefined local '{}'", name))?;
                self.emit(IrInst::StoreSlot { slot, val: v });
            }
            CheckedStmtKind::Append { target, value, .. } => {
                let val = self.lower_expr(ctx, value)?;
                let (slot, _) = self
                    .locals
                    .get(target)
                    .cloned()
                    .ok_or_else(|| format!("IR lowering: undefined list '{}'", target))?;
                let list_v = self.fresh_vreg(IrType::Ptr);
                self.emit(IrInst::LoadSlot { dst: list_v, slot });
                self.emit(IrInst::ListAppend { list: list_v, val });
            }
            CheckedStmtKind::Put {
                value,
                key,
                target,
                key_ty,
                is_list,
                ..
            } => {
                let k = self.lower_expr(ctx, key)?;
                let v = self.lower_expr(ctx, value)?;
                let (slot, _) = self
                    .locals
                    .get(target)
                    .cloned()
                    .ok_or_else(|| format!("IR lowering: undefined collection '{}'", target))?;
                let col_v = self.fresh_vreg(IrType::Ptr);
                self.emit(IrInst::LoadSlot { dst: col_v, slot });
                if *is_list {
                    self.emit(IrInst::AssertInBounds {
                        list: col_v,
                        idx: k,
                        reason: format!("index out of bounds for list '{}'", target),
                    });
                    self.emit(IrInst::ListSet {
                        list: col_v,
                        idx: k,
                        val: v,
                    });
                } else {
                    let key_is_str = matches!(key_ty, Type::Text | Type::TemplateLiteral(_));
                    self.emit(IrInst::MapSet {
                        map: col_v,
                        key: k,
                        val: v,
                        key_is_str,
                    });
                }
            }
            CheckedStmtKind::Remove {
                key,
                target,
                key_ty,
            } => {
                let k = self.lower_expr(ctx, key)?;
                let (slot, _) = self
                    .locals
                    .get(target)
                    .cloned()
                    .ok_or_else(|| format!("IR lowering: undefined map '{}'", target))?;
                let map_v = self.fresh_vreg(IrType::Ptr);
                self.emit(IrInst::LoadSlot { dst: map_v, slot });
                let key_is_str = matches!(key_ty, Type::Text | Type::TemplateLiteral(_));
                self.emit(IrInst::MapRemove {
                    map: map_v,
                    key: k,
                    key_is_str,
                });
            }
            CheckedStmtKind::If {
                condition,
                then_stmts,
                else_stmts,
            } => {
                let cond = self.lower_expr(ctx, condition)?;
                let then_bb = self.new_block("if_then");
                let else_bb = self.new_block("if_else");
                let merge_bb = self.new_block("if_merge");
                self.terminate(IrTerminator::Branch {
                    cond,
                    then_bb,
                    else_bb,
                });

                let saved_locals = self.locals.clone();
                self.switch_to(then_bb);
                self.lower_stmts(ctx, then_stmts)?;
                if !self.cur_terminated() {
                    self.terminate(IrTerminator::Jump(merge_bb));
                }
                self.locals = saved_locals.clone();

                self.switch_to(else_bb);
                if let Some(es) = else_stmts {
                    self.lower_stmts(ctx, es)?;
                }
                if !self.cur_terminated() {
                    self.terminate(IrTerminator::Jump(merge_bb));
                }
                self.locals = saved_locals;
                self.switch_to(merge_bb);
            }
            CheckedStmtKind::While {
                condition, body, ..
            } => {
                let head_bb = self.new_block("while_head");
                let body_bb = self.new_block("while_body");
                let exit_bb = self.new_block("while_exit");
                self.terminate(IrTerminator::Jump(head_bb));

                self.switch_to(head_bb);
                let cond = self.lower_expr(ctx, condition)?;
                self.terminate(IrTerminator::Branch {
                    cond,
                    then_bb: body_bb,
                    else_bb: exit_bb,
                });

                self.loop_stack.push((head_bb, exit_bb));
                let saved = self.locals.clone();
                self.switch_to(body_bb);
                self.lower_stmts(ctx, body)?;
                if !self.cur_terminated() {
                    self.terminate(IrTerminator::Jump(head_bb));
                }
                self.locals = saved;
                self.loop_stack.pop();
                self.switch_to(exit_bb);
            }
            CheckedStmtKind::ForRange {
                var,
                start,
                end,
                inclusive,
                body,
                ..
            } => {
                let s_val = self.lower_expr(ctx, start)?;
                let e_val = self.lower_expr(ctx, end)?;
                let idx_slot = self.alloc_slot(var.clone(), IrType::Int);
                self.emit(IrInst::StoreSlot {
                    slot: idx_slot,
                    val: s_val,
                });
                let end_slot = self.alloc_slot(format!("__end_{}", var), IrType::Int);
                self.emit(IrInst::StoreSlot {
                    slot: end_slot,
                    val: e_val,
                });

                let head_bb = self.new_block("for_head");
                let body_bb = self.new_block("for_body");
                let step_bb = self.new_block("for_step");
                let exit_bb = self.new_block("for_exit");
                self.terminate(IrTerminator::Jump(head_bb));

                self.switch_to(head_bb);
                let cur_i = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::LoadSlot {
                    dst: cur_i,
                    slot: idx_slot,
                });
                let cur_e = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::LoadSlot {
                    dst: cur_e,
                    slot: end_slot,
                });
                let cond = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::BinOp {
                    dst: cond,
                    op: if *inclusive { IrBinOp::Lte } else { IrBinOp::Lt },
                    lhs: cur_i,
                    rhs: cur_e,
                });
                self.terminate(IrTerminator::Branch {
                    cond,
                    then_bb: body_bb,
                    else_bb: exit_bb,
                });

                self.loop_stack.push((step_bb, exit_bb));
                let saved = self.locals.clone();
                self.locals.insert(var.clone(), (idx_slot, Type::Whole));
                self.switch_to(body_bb);
                self.lower_stmts(ctx, body)?;
                if !self.cur_terminated() {
                    self.terminate(IrTerminator::Jump(step_bb));
                }
                self.locals = saved;
                self.loop_stack.pop();

                self.switch_to(step_bb);
                let prev_i = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::LoadSlot {
                    dst: prev_i,
                    slot: idx_slot,
                });
                let one = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ConstInt { dst: one, value: 1 });
                let next_i = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::BinOp {
                    dst: next_i,
                    op: IrBinOp::Add,
                    lhs: prev_i,
                    rhs: one,
                });
                self.emit(IrInst::StoreSlot {
                    slot: idx_slot,
                    val: next_i,
                });
                self.terminate(IrTerminator::Jump(head_bb));
                self.switch_to(exit_bb);
            }
            CheckedStmtKind::ForEachList {
                var,
                elem_ty,
                list,
                body,
                ..
            } => {
                let list_v = self.lower_expr(ctx, list)?;
                let list_slot = self.alloc_slot("__list".to_string(), IrType::Ptr);
                self.emit(IrInst::StoreSlot {
                    slot: list_slot,
                    val: list_v,
                });
                let idx_slot = self.alloc_slot("__idx".to_string(), IrType::Int);
                let zero = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ConstInt {
                    dst: zero,
                    value: 0,
                });
                self.emit(IrInst::StoreSlot {
                    slot: idx_slot,
                    val: zero,
                });

                let head_bb = self.new_block("foreach_head");
                let body_bb = self.new_block("foreach_body");
                let step_bb = self.new_block("foreach_step");
                let exit_bb = self.new_block("foreach_exit");
                self.terminate(IrTerminator::Jump(head_bb));

                self.switch_to(head_bb);
                let cur_i = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::LoadSlot {
                    dst: cur_i,
                    slot: idx_slot,
                });
                let lptr = self.fresh_vreg(IrType::Ptr);
                self.emit(IrInst::LoadSlot {
                    dst: lptr,
                    slot: list_slot,
                });
                let len = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ListLen {
                    dst: len,
                    list: lptr,
                });
                let cond = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::BinOp {
                    dst: cond,
                    op: IrBinOp::Lt,
                    lhs: cur_i,
                    rhs: len,
                });
                self.terminate(IrTerminator::Branch {
                    cond,
                    then_bb: body_bb,
                    else_bb: exit_bb,
                });

                self.loop_stack.push((step_bb, exit_bb));
                let saved = self.locals.clone();
                self.switch_to(body_bb);
                let elem_ir_ty = IrType::from_clarity(elem_ty);
                let def_z = self.fresh_vreg(elem_ir_ty);
                self.emit(IrInst::ConstInt {
                    dst: def_z,
                    value: 0,
                });
                let elem_v = self.fresh_vreg(elem_ir_ty);
                self.emit(IrInst::ListGetOrDefault {
                    dst: elem_v,
                    list: lptr,
                    idx: cur_i,
                    default: def_z,
                });
                let elem_slot = self.alloc_slot(var.clone(), elem_ir_ty);
                self.emit(IrInst::StoreSlot {
                    slot: elem_slot,
                    val: elem_v,
                });
                self.locals.insert(var.clone(), (elem_slot, elem_ty.clone()));
                self.lower_stmts(ctx, body)?;
                if !self.cur_terminated() {
                    self.terminate(IrTerminator::Jump(step_bb));
                }
                self.locals = saved;
                self.loop_stack.pop();

                self.switch_to(step_bb);
                let pi = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::LoadSlot {
                    dst: pi,
                    slot: idx_slot,
                });
                let one = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ConstInt { dst: one, value: 1 });
                let ni = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::BinOp {
                    dst: ni,
                    op: IrBinOp::Add,
                    lhs: pi,
                    rhs: one,
                });
                self.emit(IrInst::StoreSlot {
                    slot: idx_slot,
                    val: ni,
                });
                self.terminate(IrTerminator::Jump(head_bb));
                self.switch_to(exit_bb);
            }
            CheckedStmtKind::LetMatch {
                name,
                ty,
                match_stmt,
                ..
            } => {
                if let CheckedStmtKind::Match { subject, arms } = &match_stmt.kind {
                    let ir_ty = IrType::from_clarity(ty);
                    let res_slot = self.alloc_slot(name.clone(), ir_ty);
                    self.locals.insert(name.clone(), (res_slot, ty.clone()));
                    let subj = self.lower_expr(ctx, subject)?;
                    let merge_bb = self.new_block("letmatch_merge");
                    for arm in arms {
                        let body_bb = self.new_block("letmatch_arm");
                        let next_bb = self.new_block("letmatch_next");
                        let cond = self.lower_pattern_cond(ctx, &arm.pattern, subj)?;
                        self.terminate(IrTerminator::Branch {
                            cond,
                            then_bb: body_bb,
                            else_bb: next_bb,
                        });
                        let saved = self.locals.clone();
                        self.switch_to(body_bb);
                        self.bind_pattern(ctx, &arm.pattern, subj, &subject.ty);
                        if let Some(guard) = &arm.guard {
                            let gv = self.lower_expr(ctx, guard)?;
                            let guarded_bb = self.new_block("letmatch_guarded");
                            self.terminate(IrTerminator::Branch {
                                cond: gv,
                                then_bb: guarded_bb,
                                else_bb: next_bb,
                            });
                            self.switch_to(guarded_bb);
                        }
                        if let Some((last, init)) = arm.body.split_last() {
                            self.lower_stmts(ctx, init)?;
                            match &last.kind {
                                CheckedStmtKind::Return(Some(val_expr))
                                | CheckedStmtKind::Expr(val_expr) => {
                                    let v = self.lower_expr(ctx, val_expr)?;
                                    self.emit(IrInst::StoreSlot {
                                        slot: res_slot,
                                        val: v,
                                    });
                                }
                                _ => {
                                    self.lower_stmt(ctx, last)?;
                                }
                            }
                        }
                        if !self.cur_terminated() {
                            self.terminate(IrTerminator::Jump(merge_bb));
                        }
                        self.locals = saved;
                        self.switch_to(next_bb);
                    }
                    self.terminate(IrTerminator::Trap("non-exhaustive match".to_string()));
                    self.switch_to(merge_bb);
                    self.locals.insert(name.clone(), (res_slot, ty.clone()));
                } else {
                    return Err("Native IR lowering: LetMatch expects Match body".to_string());
                }
            }
            CheckedStmtKind::Match { subject, arms } => {
                let subj = self.lower_expr(ctx, subject)?;
                let merge_bb = self.new_block("match_merge");
                for arm in arms {
                    let body_bb = self.new_block("match_arm");
                    let next_bb = self.new_block("match_next");
                    let cond = self.lower_pattern_cond(ctx, &arm.pattern, subj)?;
                    self.terminate(IrTerminator::Branch {
                        cond,
                        then_bb: body_bb,
                        else_bb: next_bb,
                    });

                    let saved = self.locals.clone();
                    self.switch_to(body_bb);
                    self.bind_pattern(ctx, &arm.pattern, subj, &subject.ty);
                    if let Some(guard) = &arm.guard {
                        let gv = self.lower_expr(ctx, guard)?;
                        let guarded_bb = self.new_block("match_guarded");
                        self.terminate(IrTerminator::Branch {
                            cond: gv,
                            then_bb: guarded_bb,
                            else_bb: next_bb,
                        });
                        self.switch_to(guarded_bb);
                    }
                    self.lower_stmts(ctx, &arm.body)?;
                    if !self.cur_terminated() {
                        self.terminate(IrTerminator::Jump(merge_bb));
                    }
                    self.locals = saved;
                    self.switch_to(next_bb);
                }
                self.terminate(IrTerminator::Trap("non-exhaustive match".to_string()));
                self.switch_to(merge_bb);
            }
            CheckedStmtKind::Provide { bindings, body, .. } => {
                let saved_caps = self.caps.clone();
                let mut cap_names: Vec<(String, SlotId)> = self
                    .caps
                    .iter()
                    .map(|(k, (s, _))| (k.clone(), *s))
                    .collect();
                cap_names.sort_by(|a, b| a.0.cmp(&b.0));

                for binding in bindings {
                    if binding.handlers.is_empty() {
                        continue;
                    }
                    let cap_mod_id = binding.module_id.unwrap_or(self.module_id);
                    let cap_def = ctx
                        .program
                        .capability_def(cap_mod_id, &binding.capability)
                        .cloned();
                    let ordered_names: Vec<String> = cap_def
                        .map(|c| c.methods.into_iter().map(|m| m.name).collect())
                        .unwrap_or_else(|| binding.handlers.iter().map(|h| h.name.clone()).collect());

                    // Collect outer locals to pass in closure environments (sorted for determinism).
                    let mut captured_locals: Vec<(String, SlotId, Type)> = self
                        .locals
                        .iter()
                        .map(|(k, (s, ty))| (k.clone(), *s, ty.clone()))
                        .collect();
                    captured_locals.sort_by(|a, b| a.0.cmp(&b.0));
                    let captured_meta: Vec<(String, Type)> = captured_locals
                        .iter()
                        .map(|(k, _, ty)| (k.clone(), ty.clone()))
                        .collect();

                    let mut env_vals = Vec::with_capacity(captured_locals.len() + cap_names.len());
                    for (_, slot, ty) in &captured_locals {
                        let v = self.fresh_vreg(IrType::from_clarity(ty));
                        self.emit(IrInst::LoadSlot { dst: v, slot: *slot });
                        env_vals.push(v);
                    }
                    for (_, slot) in &cap_names {
                        let v = self.fresh_vreg(IrType::Ptr);
                        self.emit(IrInst::LoadSlot { dst: v, slot: *slot });
                        env_vals.push(v);
                    }

                    let mut vtable_entries = Vec::with_capacity(ordered_names.len());
                    for mname in &ordered_names {
                        let handler = binding
                            .handlers
                            .iter()
                            .find(|h| &h.name == mname)
                            .ok_or_else(|| {
                                format!(
                                    "IR lowering: missing handler method '{}.{}'",
                                    binding.capability, mname
                                )
                            })?;
                        let thunk_id = ctx.lower_handler_thunk(
                            self.module_id,
                            &binding.capability,
                            handler,
                            &captured_meta,
                            &self.caps,
                        )?;
                        vtable_entries.push((thunk_id, env_vals.clone()));
                    }

                    let cap_v = self.fresh_vreg(IrType::Ptr);
                    self.emit(IrInst::AllocCap {
                        dst: cap_v,
                        methods: vtable_entries,
                    });
                    let cap_slot = self.alloc_slot(
                        format!("__cap_{}", binding.capability.to_ascii_lowercase()),
                        IrType::Ptr,
                    );
                    self.emit(IrInst::StoreSlot {
                        slot: cap_slot,
                        val: cap_v,
                    });
                    self.caps
                        .insert(binding.capability.clone(), (cap_slot, cap_mod_id));
                }

                let saved_locals = self.locals.clone();
                self.lower_stmts(ctx, body)?;
                self.locals = saved_locals;
                self.caps = saved_caps;
            }
            CheckedStmtKind::Return(opt) => {
                if let Some(e) = opt {
                    let v = self.lower_expr(ctx, e)?;
                    self.terminate(IrTerminator::Return(Some(v)));
                } else if self.return_type == IrType::Void {
                    self.terminate(IrTerminator::Return(None));
                } else {
                    let z = self.fresh_vreg(self.return_type);
                    self.emit(IrInst::ConstInt { dst: z, value: 0 });
                    self.terminate(IrTerminator::Return(Some(z)));
                }
            }
            CheckedStmtKind::Stop => {
                if let Some(&(_, exit_bb)) = self.loop_stack.last() {
                    self.terminate(IrTerminator::Jump(exit_bb));
                }
            }
            CheckedStmtKind::Skip => {
                if let Some(&(cont_bb, _)) = self.loop_stack.last() {
                    self.terminate(IrTerminator::Jump(cont_bb));
                }
            }
            CheckedStmtKind::Prove(_) => {
                // Static verification assertion already checked by dvc4.
            }
            CheckedStmtKind::Expr(e)
            | CheckedStmtKind::Discard(e)
            | CheckedStmtKind::Consume(e) => {
                let _ = self.lower_expr(ctx, e)?;
            }
            CheckedStmtKind::Together(items) => {
                for (name, expr) in items {
                    let v = self.lower_expr(ctx, expr)?;
                    let ir_ty = IrType::from_clarity(&expr.ty);
                    let slot = self.alloc_slot(name.clone(), ir_ty);
                    self.emit(IrInst::StoreSlot { slot, val: v });
                    self.locals.insert(name.clone(), (slot, expr.ty.clone()));
                }
            }
            CheckedStmtKind::Race {
                name, ty, branches, ..
            } => {
                let ir_ty = IrType::from_clarity(ty);
                let val = if let Some((_, first_expr)) = branches.first() {
                    self.lower_expr(ctx, first_expr)?
                } else {
                    self.emit_void_zero()
                };
                let slot = self.alloc_slot(name.clone(), ir_ty);
                self.emit(IrInst::StoreSlot { slot, val });
                self.locals.insert(name.clone(), (slot, ty.clone()));
            }
            CheckedStmtKind::Throw(_) => {
                self.terminate(IrTerminator::Trap("exception thrown".to_string()));
            }
            other => {
                return Err(format!(
                    "Native IR lowering does not yet support statement {:?}",
                    std::mem::discriminant(other)
                ));
            }
        }
        Ok(())
    }

    fn lower_pattern_cond(
        &mut self,
        ctx: &mut ProgramLowerer<'_>,
        pat: &CheckedPattern,
        subj: VReg,
    ) -> Result<VReg, String> {
        match pat {
            CheckedPattern::Wildcard | CheckedPattern::Bind { .. } => {
                let t = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::ConstBool {
                    dst: t,
                    value: true,
                });
                Ok(t)
            }
            CheckedPattern::IntLit(n) => {
                let c = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ConstInt { dst: c, value: *n });
                let eq = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::BinOp {
                    dst: eq,
                    op: IrBinOp::Eq,
                    lhs: subj,
                    rhs: c,
                });
                Ok(eq)
            }
            CheckedPattern::DecimalLit(v) => {
                let c = self.fresh_vreg(IrType::Float);
                self.emit(IrInst::ConstFloat {
                    dst: c,
                    bits: v.to_bits(),
                });
                let eq = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::BinOp {
                    dst: eq,
                    op: IrBinOp::Eq,
                    lhs: subj,
                    rhs: c,
                });
                Ok(eq)
            }
            CheckedPattern::BoolLit(b) => {
                let c = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::ConstBool { dst: c, value: *b });
                let eq = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::BinOp {
                    dst: eq,
                    op: IrBinOp::Eq,
                    lhs: subj,
                    rhs: c,
                });
                Ok(eq)
            }
            CheckedPattern::StringLit(s) => {
                let sid = ctx.intern_str(s);
                let c = self.fresh_vreg(IrType::Str);
                self.emit(IrInst::ConstStr { dst: c, str_id: sid });
                let eq = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::BinOp {
                    dst: eq,
                    op: IrBinOp::Eq,
                    lhs: subj,
                    rhs: c,
                });
                Ok(eq)
            }
            CheckedPattern::Ok(inner) | CheckedPattern::Some(inner) => {
                let tag_v = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::LoadField {
                    dst: tag_v,
                    ptr: subj,
                    field_idx: 0,
                });
                let expected = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ConstInt {
                    dst: expected,
                    value: 0,
                });
                let is_ok = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::BinOp {
                    dst: is_ok,
                    op: IrBinOp::Eq,
                    lhs: tag_v,
                    rhs: expected,
                });
                if matches!(
                    inner.as_ref(),
                    CheckedPattern::Wildcard | CheckedPattern::Bind { .. }
                ) {
                    return Ok(is_ok);
                }
                let payload = self.fresh_vreg(IrType::Ptr);
                self.emit(IrInst::LoadField {
                    dst: payload,
                    ptr: subj,
                    field_idx: 1,
                });
                let sub = self.lower_pattern_cond(ctx, inner, payload)?;
                let both = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::BinOp {
                    dst: both,
                    op: IrBinOp::And,
                    lhs: is_ok,
                    rhs: sub,
                });
                Ok(both)
            }
            CheckedPattern::Error(inner) => {
                let tag_v = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::LoadField {
                    dst: tag_v,
                    ptr: subj,
                    field_idx: 0,
                });
                let expected = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ConstInt {
                    dst: expected,
                    value: 1,
                });
                let is_err = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::BinOp {
                    dst: is_err,
                    op: IrBinOp::Eq,
                    lhs: tag_v,
                    rhs: expected,
                });
                if matches!(
                    inner.as_ref(),
                    CheckedPattern::Wildcard | CheckedPattern::Bind { .. }
                ) {
                    return Ok(is_err);
                }
                let payload = self.fresh_vreg(IrType::Str);
                self.emit(IrInst::LoadField {
                    dst: payload,
                    ptr: subj,
                    field_idx: 1,
                });
                let sub = self.lower_pattern_cond(ctx, inner, payload)?;
                let both = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::BinOp {
                    dst: both,
                    op: IrBinOp::And,
                    lhs: is_err,
                    rhs: sub,
                });
                Ok(both)
            }
            CheckedPattern::None => {
                let tag_v = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::LoadField {
                    dst: tag_v,
                    ptr: subj,
                    field_idx: 0,
                });
                let expected = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ConstInt {
                    dst: expected,
                    value: 1,
                });
                let is_none = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::BinOp {
                    dst: is_none,
                    op: IrBinOp::Eq,
                    lhs: tag_v,
                    rhs: expected,
                });
                Ok(is_none)
            }
            CheckedPattern::Or(alts) => {
                let mut acc = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::ConstBool {
                    dst: acc,
                    value: false,
                });
                for alt in alts {
                    let c = self.lower_pattern_cond(ctx, alt, subj)?;
                    let next = self.fresh_vreg(IrType::Bool);
                    self.emit(IrInst::BinOp {
                        dst: next,
                        op: IrBinOp::Or,
                        lhs: acc,
                        rhs: c,
                    });
                    acc = next;
                }
                Ok(acc)
            }
            CheckedPattern::Variant {
                module_id,
                choice_name,
                variant_name,
                fields,
            } => {
                let choice_def = ctx.program.choice_def(*module_id, choice_name).cloned();
                let (tag_idx, variant_fields): (i64, Vec<(String, Type)>) = choice_def
                    .and_then(|c| {
                        c.variants
                            .iter()
                            .enumerate()
                            .find(|(_, v)| &v.name == variant_name)
                            .map(|(idx, v)| (idx as i64, v.fields.clone()))
                    })
                    .ok_or_else(|| {
                        format!(
                            "IR lowering: unknown variant '{}.{}'",
                            choice_name, variant_name
                        )
                    })?;
                let tag_v = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::LoadField {
                    dst: tag_v,
                    ptr: subj,
                    field_idx: 0,
                });
                let expected = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ConstInt {
                    dst: expected,
                    value: tag_idx,
                });
                let mut acc = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::BinOp {
                    dst: acc,
                    op: IrBinOp::Eq,
                    lhs: tag_v,
                    rhs: expected,
                });
                for (fname, fty, fpat) in fields {
                    if matches!(fpat, CheckedPattern::Wildcard | CheckedPattern::Bind { .. }) {
                        continue;
                    }
                    let pos = variant_fields
                        .iter()
                        .position(|(n, _)| n == fname)
                        .unwrap_or(0);
                    let fv = self.fresh_vreg(IrType::from_clarity(fty));
                    self.emit(IrInst::LoadField {
                        dst: fv,
                        ptr: subj,
                        field_idx: (1 + pos) as u32,
                    });
                    let sub_cond = self.lower_pattern_cond(ctx, fpat, fv)?;
                    let next = self.fresh_vreg(IrType::Bool);
                    self.emit(IrInst::BinOp {
                        dst: next,
                        op: IrBinOp::And,
                        lhs: acc,
                        rhs: sub_cond,
                    });
                    acc = next;
                }
                Ok(acc)
            }
            CheckedPattern::Record {
                module_id,
                record_name,
                fields,
            } => {
                let mut acc = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::ConstBool {
                    dst: acc,
                    value: true,
                });
                for (fname, fty, fpat) in fields {
                    if matches!(fpat, CheckedPattern::Wildcard | CheckedPattern::Bind { .. }) {
                        continue;
                    }
                    let field_idx = ctx
                        .record_fields
                        .get(&(*module_id, record_name.clone()))
                        .and_then(|m| m.get(fname))
                        .copied()
                        .unwrap_or(0);
                    let fv = self.fresh_vreg(IrType::from_clarity(fty));
                    self.emit(IrInst::LoadField {
                        dst: fv,
                        ptr: subj,
                        field_idx,
                    });
                    let sub_cond = self.lower_pattern_cond(ctx, fpat, fv)?;
                    let next = self.fresh_vreg(IrType::Bool);
                    self.emit(IrInst::BinOp {
                        dst: next,
                        op: IrBinOp::And,
                        lhs: acc,
                        rhs: sub_cond,
                    });
                    acc = next;
                }
                Ok(acc)
            }
            _ => {
                let f = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::ConstBool {
                    dst: f,
                    value: false,
                });
                Ok(f)
            }
        }
    }

    fn bind_pattern(
        &mut self,
        ctx: &ProgramLowerer<'_>,
        pat: &CheckedPattern,
        subj: VReg,
        ty: &Type,
    ) {
        match pat {
            CheckedPattern::Bind { name, .. } if name != "_" => {
                let ir_ty = IrType::from_clarity(ty);
                let slot = self.alloc_slot(name.clone(), ir_ty);
                self.emit(IrInst::StoreSlot { slot, val: subj });
                self.locals.insert(name.clone(), (slot, ty.clone()));
            }
            CheckedPattern::Ok(inner) => {
                let inner_ty = match ty {
                    Type::Result(ok, _) => ok.as_ref().clone(),
                    _ => Type::Unknown,
                };
                let fv = self.fresh_vreg(IrType::from_clarity(&inner_ty));
                self.emit(IrInst::LoadField {
                    dst: fv,
                    ptr: subj,
                    field_idx: 1,
                });
                self.bind_pattern(ctx, inner, fv, &inner_ty);
            }
            CheckedPattern::Error(inner) => {
                let inner_ty = match ty {
                    Type::Result(_, err) => err.as_ref().clone(),
                    _ => Type::Text,
                };
                let fv = self.fresh_vreg(IrType::from_clarity(&inner_ty));
                self.emit(IrInst::LoadField {
                    dst: fv,
                    ptr: subj,
                    field_idx: 1,
                });
                self.bind_pattern(ctx, inner, fv, &inner_ty);
            }
            CheckedPattern::Some(inner) => {
                let inner_ty = match ty {
                    Type::Optional(ok) => ok.as_ref().clone(),
                    _ => Type::Unknown,
                };
                let fv = self.fresh_vreg(IrType::from_clarity(&inner_ty));
                self.emit(IrInst::LoadField {
                    dst: fv,
                    ptr: subj,
                    field_idx: 1,
                });
                self.bind_pattern(ctx, inner, fv, &inner_ty);
            }
            CheckedPattern::None => {}
            CheckedPattern::Variant {
                module_id,
                choice_name,
                variant_name,
                fields,
            } => {
                let variant_fields: Vec<(String, Type)> = ctx
                    .program
                    .choice_def(*module_id, choice_name)
                    .and_then(|c| {
                        c.variants
                            .iter()
                            .find(|v| &v.name == variant_name)
                            .map(|v| v.fields.clone())
                    })
                    .unwrap_or_default();
                for (idx, (fname, fty, fpat)) in fields.iter().enumerate() {
                    let pos = variant_fields
                        .iter()
                        .position(|(n, _)| n == fname)
                        .unwrap_or(idx);
                    let fv = self.fresh_vreg(IrType::from_clarity(fty));
                    self.emit(IrInst::LoadField {
                        dst: fv,
                        ptr: subj,
                        field_idx: (1 + pos) as u32,
                    });
                    self.bind_pattern(ctx, fpat, fv, fty);
                }
            }
            CheckedPattern::Record {
                module_id,
                record_name,
                fields,
            } => {
                for (fname, fty, fpat) in fields {
                    let field_idx = ctx
                        .record_fields
                        .get(&(*module_id, record_name.clone()))
                        .and_then(|m| m.get(fname))
                        .copied()
                        .unwrap_or(0);
                    let fv = self.fresh_vreg(IrType::from_clarity(fty));
                    self.emit(IrInst::LoadField {
                        dst: fv,
                        ptr: subj,
                        field_idx,
                    });
                    self.bind_pattern(ctx, fpat, fv, fty);
                }
            }
            _ => {}
        }
    }

    fn lower_expr(&mut self, ctx: &mut ProgramLowerer<'_>, expr: &CheckedExpr) -> Result<VReg, String> {
        match &expr.kind {
            CheckedExprKind::IntLit(n) => {
                let dst = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ConstInt { dst, value: *n });
                Ok(dst)
            }
            CheckedExprKind::DecimalLit(v) => {
                let dst = self.fresh_vreg(IrType::Float);
                self.emit(IrInst::ConstFloat {
                    dst,
                    bits: v.to_bits(),
                });
                Ok(dst)
            }
            CheckedExprKind::BoolLit(b) => {
                let dst = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::ConstBool { dst, value: *b });
                Ok(dst)
            }
            CheckedExprKind::StringLit(s) => {
                let str_id = ctx.intern_str(s);
                let dst = self.fresh_vreg(IrType::Str);
                self.emit(IrInst::ConstStr { dst, str_id });
                Ok(dst)
            }
            CheckedExprKind::NoneLit => {
                let tag = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ConstInt { dst: tag, value: 1 });
                let z = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ConstInt { dst: z, value: 0 });
                let dst = self.fresh_vreg(IrType::Ptr);
                self.emit(IrInst::AllocRecord {
                    dst,
                    fields: vec![tag, z],
                });
                Ok(dst)
            }
            CheckedExprKind::InterpolatedString(parts) => {
                let empty_id = ctx.intern_str("");
                let mut acc = self.fresh_vreg(IrType::Str);
                self.emit(IrInst::ConstStr {
                    dst: acc,
                    str_id: empty_id,
                });
                let mut has_any = false;
                for part in parts {
                    let piece = match part {
                        CheckedStringPart::Literal(s) => {
                            if s.is_empty() {
                                continue;
                            }
                            let sid = ctx.intern_str(s);
                            let v = self.fresh_vreg(IrType::Str);
                            self.emit(IrInst::ConstStr {
                                dst: v,
                                str_id: sid,
                            });
                            v
                        }
                        CheckedStringPart::Expr(e) => {
                            let v = self.lower_expr(ctx, e)?;
                            self.coerce_to_str(v, &e.ty)
                        }
                    };
                    if !has_any {
                        acc = piece;
                        has_any = true;
                    } else {
                        let next = self.fresh_vreg(IrType::Str);
                        self.emit(IrInst::StrConcat {
                            dst: next,
                            lhs: acc,
                            rhs: piece,
                        });
                        acc = next;
                    }
                }
                Ok(acc)
            }
            CheckedExprKind::LocalVar(name) => {
                let (slot, ty) = self
                    .locals
                    .get(name)
                    .cloned()
                    .ok_or_else(|| format!("IR lowering: undefined local '{}'", name))?;
                let dst = self.fresh_vreg(IrType::from_clarity(&ty));
                self.emit(IrInst::LoadSlot { dst, slot });
                Ok(dst)
            }
            CheckedExprKind::Unary { op, expr: inner } => {
                let src = self.lower_expr(ctx, inner)?;
                let (ir_op, ty) = match op {
                    UnaryOp::Neg => (
                        IrUnaryOp::Neg,
                        if inner.ty == Type::Decimal {
                            IrType::Float
                        } else {
                            IrType::Int
                        },
                    ),
                    UnaryOp::Not => (IrUnaryOp::Not, IrType::Bool),
                };
                let dst = self.fresh_vreg(ty);
                self.emit(IrInst::UnaryOp {
                    dst,
                    op: ir_op,
                    src,
                });
                Ok(dst)
            }
            CheckedExprKind::Binary { op, left, right } => {
                let lhs = self.lower_expr(ctx, left)?;
                let rhs = self.lower_expr(ctx, right)?;
                if matches!(op, BinaryOp::JoinText)
                    || (matches!(op, BinaryOp::Add)
                        && matches!(left.ty, Type::Text | Type::TemplateLiteral(_)))
                {
                    let dst = self.fresh_vreg(IrType::Str);
                    self.emit(IrInst::StrConcat { dst, lhs, rhs });
                    return Ok(dst);
                }
                if matches!(op, BinaryOp::Div | BinaryOp::Mod) && left.ty != Type::Decimal {
                    self.emit(IrInst::AssertNonZero {
                        val: rhs,
                        reason: "division by zero".to_string(),
                    });
                }
                let ir_op = match op {
                    BinaryOp::Add => IrBinOp::Add,
                    BinaryOp::Sub => IrBinOp::Sub,
                    BinaryOp::Mul => IrBinOp::Mul,
                    BinaryOp::Div => IrBinOp::Div,
                    BinaryOp::Mod => IrBinOp::Mod,
                    BinaryOp::Eq => IrBinOp::Eq,
                    BinaryOp::Neq => IrBinOp::Neq,
                    BinaryOp::Lt => IrBinOp::Lt,
                    BinaryOp::Lte => IrBinOp::Lte,
                    BinaryOp::Gt => IrBinOp::Gt,
                    BinaryOp::Gte => IrBinOp::Gte,
                    BinaryOp::And => IrBinOp::And,
                    BinaryOp::Or => IrBinOp::Or,
                    BinaryOp::JoinText => unreachable!("handled above as StrConcat"),
                };
                let dst = self.fresh_vreg(IrType::from_clarity(&expr.ty));
                self.emit(IrInst::BinOp {
                    dst,
                    op: ir_op,
                    lhs,
                    rhs,
                });
                Ok(dst)
            }
            CheckedExprKind::Between {
                value,
                low,
                high,
                negated,
            } => {
                let v = self.lower_expr(ctx, value)?;
                let lo = self.lower_expr(ctx, low)?;
                let hi = self.lower_expr(ctx, high)?;
                let c1 = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::BinOp {
                    dst: c1,
                    op: IrBinOp::Gte,
                    lhs: v,
                    rhs: lo,
                });
                let c2 = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::BinOp {
                    dst: c2,
                    op: IrBinOp::Lte,
                    lhs: v,
                    rhs: hi,
                });
                let both = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::BinOp {
                    dst: both,
                    op: IrBinOp::And,
                    lhs: c1,
                    rhs: c2,
                });
                if *negated {
                    let inv = self.fresh_vreg(IrType::Bool);
                    self.emit(IrInst::UnaryOp {
                        dst: inv,
                        op: IrUnaryOp::Not,
                        src: both,
                    });
                    Ok(inv)
                } else {
                    Ok(both)
                }
            }
            CheckedExprKind::Clamp { value, low, high } => {
                let val = self.lower_expr(ctx, value)?;
                let lo = self.lower_expr(ctx, low)?;
                let hi = self.lower_expr(ctx, high)?;
                let dst = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::Clamp {
                    dst,
                    val,
                    low: lo,
                    high: hi,
                });
                Ok(dst)
            }
            CheckedExprKind::Percent {
                value,
                rate,
                subtract,
            } => {
                let val = self.lower_expr(ctx, value)?;
                let r = self.lower_expr(ctx, rate)?;
                let dst = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::PercentRound {
                    dst,
                    val,
                    rate: r,
                    subtract: *subtract,
                });
                Ok(dst)
            }
            CheckedExprKind::RecordLit {
                module_id,
                name,
                fields,
            } => {
                let rec_def = ctx.program.record_def(*module_id, name).cloned();
                let mut ordered = Vec::with_capacity(fields.len());
                if let Some(def) = rec_def {
                    for (fname, _) in &def.fields {
                        let (_, fexpr) = fields
                            .iter()
                            .find(|(k, _)| k == fname)
                            .ok_or_else(|| format!("IR lowering: missing record field '{}'", fname))?;
                        ordered.push(self.lower_expr(ctx, fexpr)?);
                    }
                } else {
                    for (_, fexpr) in fields {
                        ordered.push(self.lower_expr(ctx, fexpr)?);
                    }
                }
                let dst = self.fresh_vreg(IrType::Ptr);
                self.emit(IrInst::AllocRecord {
                    dst,
                    fields: ordered,
                });
                Ok(dst)
            }
            CheckedExprKind::ChoiceUnit {
                module_id,
                choice_name,
                variant_name,
            } => {
                let tag_idx = ctx
                    .program
                    .choice_def(*module_id, choice_name)
                    .and_then(|c| c.variants.iter().position(|v| &v.name == variant_name))
                    .ok_or_else(|| {
                        format!(
                            "IR lowering: unknown unit variant '{}.{}'",
                            choice_name, variant_name
                        )
                    })? as i64;
                let tag_v = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ConstInt {
                    dst: tag_v,
                    value: tag_idx,
                });
                let dst = self.fresh_vreg(IrType::Ptr);
                self.emit(IrInst::AllocRecord {
                    dst,
                    fields: vec![tag_v],
                });
                Ok(dst)
            }
            CheckedExprKind::ChoiceConstruct {
                module_id,
                choice_name,
                variant_name,
                args,
            } => {
                let choice_def = ctx.program.choice_def(*module_id, choice_name).cloned();
                let (tag_idx, variant_fields): (i64, Vec<(String, Type)>) = choice_def
                    .and_then(|c| {
                        c.variants
                            .iter()
                            .enumerate()
                            .find(|(_, v)| &v.name == variant_name)
                            .map(|(idx, v)| (idx as i64, v.fields.clone()))
                    })
                    .ok_or_else(|| {
                        format!(
                            "IR lowering: unknown variant '{}.{}'",
                            choice_name, variant_name
                        )
                    })?;
                let tag_v = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ConstInt {
                    dst: tag_v,
                    value: tag_idx,
                });
                let mut ordered = Vec::with_capacity(1 + args.len());
                ordered.push(tag_v);
                if !variant_fields.is_empty() {
                    for (fname, _) in &variant_fields {
                        let (_, fexpr) = args
                            .iter()
                            .find(|(k, _)| k == fname)
                            .ok_or_else(|| {
                                format!(
                                    "IR lowering: missing variant field '{}.{}.{}'",
                                    choice_name, variant_name, fname
                                )
                            })?;
                        ordered.push(self.lower_expr(ctx, fexpr)?);
                    }
                } else {
                    for (_, fexpr) in args {
                        ordered.push(self.lower_expr(ctx, fexpr)?);
                    }
                }
                let dst = self.fresh_vreg(IrType::Ptr);
                self.emit(IrInst::AllocRecord {
                    dst,
                    fields: ordered,
                });
                Ok(dst)
            }
            CheckedExprKind::FieldAccess { target, field } => {
                let ptr = self.lower_expr(ctx, target)?;
                let field_idx = match &target.ty {
                    Type::Record {
                        module_id, name, ..
                    } => ctx
                        .record_fields
                        .get(&(*module_id, name.clone()))
                        .and_then(|m| m.get(field))
                        .copied()
                        .unwrap_or(0),
                    _ => 0,
                };
                let dst = self.fresh_vreg(IrType::from_clarity(&expr.ty));
                self.emit(IrInst::LoadField {
                    dst,
                    ptr,
                    field_idx,
                });
                Ok(dst)
            }
            CheckedExprKind::ListLit(items) => {
                let mut elems = Vec::with_capacity(items.len());
                for it in items {
                    elems.push(self.lower_expr(ctx, it)?);
                }
                let dst = self.fresh_vreg(IrType::Ptr);
                self.emit(IrInst::ListNew { dst, elems });
                Ok(dst)
            }
            CheckedExprKind::MapLit(entries) => {
                let key_is_str = match &expr.ty {
                    Type::Map(k, _) => matches!(k.as_ref(), Type::Text | Type::TemplateLiteral(_)),
                    _ => false,
                };
                let dst = self.fresh_vreg(IrType::Ptr);
                self.emit(IrInst::MapNew { dst, key_is_str });
                for (k, v) in entries {
                    let kv = self.lower_expr(ctx, k)?;
                    let vv = self.lower_expr(ctx, v)?;
                    self.emit(IrInst::MapSet {
                        map: dst,
                        key: kv,
                        val: vv,
                        key_is_str,
                    });
                }
                Ok(dst)
            }
            CheckedExprKind::LengthOf(inner) => {
                let col = self.lower_expr(ctx, inner)?;
                let dst = self.fresh_vreg(IrType::Int);
                if matches!(inner.ty, Type::Map(_, _)) {
                    self.emit(IrInst::MapLen { dst, map: col });
                } else {
                    self.emit(IrInst::ListLen { dst, list: col });
                }
                Ok(dst)
            }
            CheckedExprKind::SumOf {
                list,
                is_float,
                associative,
            } => {
                let list_v = self.lower_expr(ctx, list)?;
                let dst = self.fresh_vreg(if *is_float { IrType::Float } else { IrType::Int });
                self.emit(IrInst::ListSum {
                    dst,
                    list: list_v,
                    is_float: *is_float,
                    associative: *associative,
                });
                Ok(dst)
            }
            CheckedExprKind::FilterList {
                item_var,
                item_ty,
                list,
                predicate,
            } => {
                let src = self.lower_expr(ctx, list)?;
                let out = self.fresh_vreg(IrType::Ptr);
                self.emit(IrInst::ListNew {
                    dst: out,
                    elems: Vec::new(),
                });
                let list_slot = self.alloc_slot("__flt_src".to_string(), IrType::Ptr);
                self.emit(IrInst::StoreSlot {
                    slot: list_slot,
                    val: src,
                });
                let idx_slot = self.alloc_slot("__flt_idx".to_string(), IrType::Int);
                let zero = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ConstInt {
                    dst: zero,
                    value: 0,
                });
                self.emit(IrInst::StoreSlot {
                    slot: idx_slot,
                    val: zero,
                });
                let head_bb = self.new_block("flt_head");
                let body_bb = self.new_block("flt_body");
                let keep_bb = self.new_block("flt_keep");
                let step_bb = self.new_block("flt_step");
                let exit_bb = self.new_block("flt_exit");
                self.terminate(IrTerminator::Jump(head_bb));

                self.switch_to(head_bb);
                let cur_i = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::LoadSlot {
                    dst: cur_i,
                    slot: idx_slot,
                });
                let lptr = self.fresh_vreg(IrType::Ptr);
                self.emit(IrInst::LoadSlot {
                    dst: lptr,
                    slot: list_slot,
                });
                let len = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ListLen {
                    dst: len,
                    list: lptr,
                });
                let cond = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::BinOp {
                    dst: cond,
                    op: IrBinOp::Lt,
                    lhs: cur_i,
                    rhs: len,
                });
                self.terminate(IrTerminator::Branch {
                    cond,
                    then_bb: body_bb,
                    else_bb: exit_bb,
                });

                let saved = self.locals.clone();
                self.switch_to(body_bb);
                let elem_ir_ty = IrType::from_clarity(item_ty);
                let def_z = self.fresh_vreg(elem_ir_ty);
                self.emit(IrInst::ConstInt {
                    dst: def_z,
                    value: 0,
                });
                let elem_v = self.fresh_vreg(elem_ir_ty);
                self.emit(IrInst::ListGetOrDefault {
                    dst: elem_v,
                    list: lptr,
                    idx: cur_i,
                    default: def_z,
                });
                let elem_slot = self.alloc_slot(item_var.clone(), elem_ir_ty);
                self.emit(IrInst::StoreSlot {
                    slot: elem_slot,
                    val: elem_v,
                });
                self.locals
                    .insert(item_var.clone(), (elem_slot, item_ty.clone()));
                let keep = self.lower_expr(ctx, predicate)?;
                self.terminate(IrTerminator::Branch {
                    cond: keep,
                    then_bb: keep_bb,
                    else_bb: step_bb,
                });

                self.switch_to(keep_bb);
                self.emit(IrInst::ListAppend {
                    list: out,
                    val: elem_v,
                });
                self.terminate(IrTerminator::Jump(step_bb));
                self.locals = saved;

                self.switch_to(step_bb);
                let pi = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::LoadSlot {
                    dst: pi,
                    slot: idx_slot,
                });
                let one = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ConstInt { dst: one, value: 1 });
                let ni = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::BinOp {
                    dst: ni,
                    op: IrBinOp::Add,
                    lhs: pi,
                    rhs: one,
                });
                self.emit(IrInst::StoreSlot {
                    slot: idx_slot,
                    val: ni,
                });
                self.terminate(IrTerminator::Jump(head_bb));
                self.switch_to(exit_bb);
                Ok(out)
            }
            CheckedExprKind::MapList {
                item_var,
                item_ty,
                list,
                transform,
                ..
            } => {
                let src = self.lower_expr(ctx, list)?;
                let out = self.fresh_vreg(IrType::Ptr);
                self.emit(IrInst::ListNew {
                    dst: out,
                    elems: Vec::new(),
                });
                let list_slot = self.alloc_slot("__map_src".to_string(), IrType::Ptr);
                self.emit(IrInst::StoreSlot {
                    slot: list_slot,
                    val: src,
                });
                let idx_slot = self.alloc_slot("__map_idx".to_string(), IrType::Int);
                let zero = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ConstInt {
                    dst: zero,
                    value: 0,
                });
                self.emit(IrInst::StoreSlot {
                    slot: idx_slot,
                    val: zero,
                });
                let head_bb = self.new_block("map_head");
                let body_bb = self.new_block("map_body");
                let step_bb = self.new_block("map_step");
                let exit_bb = self.new_block("map_exit");
                self.terminate(IrTerminator::Jump(head_bb));

                self.switch_to(head_bb);
                let cur_i = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::LoadSlot {
                    dst: cur_i,
                    slot: idx_slot,
                });
                let lptr = self.fresh_vreg(IrType::Ptr);
                self.emit(IrInst::LoadSlot {
                    dst: lptr,
                    slot: list_slot,
                });
                let len = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ListLen {
                    dst: len,
                    list: lptr,
                });
                let cond = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::BinOp {
                    dst: cond,
                    op: IrBinOp::Lt,
                    lhs: cur_i,
                    rhs: len,
                });
                self.terminate(IrTerminator::Branch {
                    cond,
                    then_bb: body_bb,
                    else_bb: exit_bb,
                });

                let saved = self.locals.clone();
                self.switch_to(body_bb);
                let elem_ir_ty = IrType::from_clarity(item_ty);
                let def_z = self.fresh_vreg(elem_ir_ty);
                self.emit(IrInst::ConstInt {
                    dst: def_z,
                    value: 0,
                });
                let elem_v = self.fresh_vreg(elem_ir_ty);
                self.emit(IrInst::ListGetOrDefault {
                    dst: elem_v,
                    list: lptr,
                    idx: cur_i,
                    default: def_z,
                });
                let elem_slot = self.alloc_slot(item_var.clone(), elem_ir_ty);
                self.emit(IrInst::StoreSlot {
                    slot: elem_slot,
                    val: elem_v,
                });
                self.locals
                    .insert(item_var.clone(), (elem_slot, item_ty.clone()));
                let mapped = self.lower_expr(ctx, transform)?;
                self.emit(IrInst::ListAppend {
                    list: out,
                    val: mapped,
                });
                self.terminate(IrTerminator::Jump(step_bb));
                self.locals = saved;

                self.switch_to(step_bb);
                let pi = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::LoadSlot {
                    dst: pi,
                    slot: idx_slot,
                });
                let one = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ConstInt { dst: one, value: 1 });
                let ni = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::BinOp {
                    dst: ni,
                    op: IrBinOp::Add,
                    lhs: pi,
                    rhs: one,
                });
                self.emit(IrInst::StoreSlot {
                    slot: idx_slot,
                    val: ni,
                });
                self.terminate(IrTerminator::Jump(head_bb));
                self.switch_to(exit_bb);
                Ok(out)
            }
            CheckedExprKind::Rows {
                list,
                filters,
                take,
                ..
            } => {
                let mut src = self.lower_expr(ctx, list)?;
                if !filters.is_empty() {
                    let item_ty = match &list.ty {
                        Type::List(inner) => inner.as_ref().clone(),
                        _ => Type::Unknown,
                    };
                    let out = self.fresh_vreg(IrType::Ptr);
                    self.emit(IrInst::ListNew {
                        dst: out,
                        elems: Vec::new(),
                    });
                    let list_slot = self.alloc_slot("__row_src".to_string(), IrType::Ptr);
                    self.emit(IrInst::StoreSlot {
                        slot: list_slot,
                        val: src,
                    });
                    let idx_slot = self.alloc_slot("__row_idx".to_string(), IrType::Int);
                    let zero = self.fresh_vreg(IrType::Int);
                    self.emit(IrInst::ConstInt {
                        dst: zero,
                        value: 0,
                    });
                    self.emit(IrInst::StoreSlot {
                        slot: idx_slot,
                        val: zero,
                    });
                    let head_bb = self.new_block("row_head");
                    let body_bb = self.new_block("row_body");
                    let keep_bb = self.new_block("row_keep");
                    let step_bb = self.new_block("row_step");
                    let exit_bb = self.new_block("row_exit");
                    self.terminate(IrTerminator::Jump(head_bb));

                    self.switch_to(head_bb);
                    let cur_i = self.fresh_vreg(IrType::Int);
                    self.emit(IrInst::LoadSlot {
                        dst: cur_i,
                        slot: idx_slot,
                    });
                    let lptr = self.fresh_vreg(IrType::Ptr);
                    self.emit(IrInst::LoadSlot {
                        dst: lptr,
                        slot: list_slot,
                    });
                    let len = self.fresh_vreg(IrType::Int);
                    self.emit(IrInst::ListLen {
                        dst: len,
                        list: lptr,
                    });
                    let cond = self.fresh_vreg(IrType::Bool);
                    self.emit(IrInst::BinOp {
                        dst: cond,
                        op: IrBinOp::Lt,
                        lhs: cur_i,
                        rhs: len,
                    });
                    self.terminate(IrTerminator::Branch {
                        cond,
                        then_bb: body_bb,
                        else_bb: exit_bb,
                    });

                    let saved = self.locals.clone();
                    self.switch_to(body_bb);
                    let elem_ir_ty = IrType::from_clarity(&item_ty);
                    let def_z = self.fresh_vreg(elem_ir_ty);
                    self.emit(IrInst::ConstInt {
                        dst: def_z,
                        value: 0,
                    });
                    let elem_v = self.fresh_vreg(elem_ir_ty);
                    self.emit(IrInst::ListGetOrDefault {
                        dst: elem_v,
                        list: lptr,
                        idx: cur_i,
                        default: def_z,
                    });
                    let elem_slot = self.alloc_slot(crate::ast::QUERY_ROW.to_string(), elem_ir_ty);
                    self.emit(IrInst::StoreSlot {
                        slot: elem_slot,
                        val: elem_v,
                    });
                    self.locals
                        .insert(crate::ast::QUERY_ROW.to_string(), (elem_slot, item_ty));
                    let mut all_ok = self.fresh_vreg(IrType::Bool);
                    self.emit(IrInst::ConstBool {
                        dst: all_ok,
                        value: true,
                    });
                    for flt in filters {
                        let fcond = self.lower_expr(ctx, flt)?;
                        let next = self.fresh_vreg(IrType::Bool);
                        self.emit(IrInst::BinOp {
                            dst: next,
                            op: IrBinOp::And,
                            lhs: all_ok,
                            rhs: fcond,
                        });
                        all_ok = next;
                    }
                    self.terminate(IrTerminator::Branch {
                        cond: all_ok,
                        then_bb: keep_bb,
                        else_bb: step_bb,
                    });

                    self.switch_to(keep_bb);
                    self.emit(IrInst::ListAppend {
                        list: out,
                        val: elem_v,
                    });
                    self.terminate(IrTerminator::Jump(step_bb));
                    self.locals = saved;

                    self.switch_to(step_bb);
                    let pi = self.fresh_vreg(IrType::Int);
                    self.emit(IrInst::LoadSlot {
                        dst: pi,
                        slot: idx_slot,
                    });
                    let one = self.fresh_vreg(IrType::Int);
                    self.emit(IrInst::ConstInt { dst: one, value: 1 });
                    let ni = self.fresh_vreg(IrType::Int);
                    self.emit(IrInst::BinOp {
                        dst: ni,
                        op: IrBinOp::Add,
                        lhs: pi,
                        rhs: one,
                    });
                    self.emit(IrInst::StoreSlot {
                        slot: idx_slot,
                        val: ni,
                    });
                    self.terminate(IrTerminator::Jump(head_bb));
                    self.switch_to(exit_bb);
                    src = out;
                }
                if let Some(t) = take {
                    let count = self.lower_expr(ctx, t)?;
                    let dst = self.fresh_vreg(IrType::Ptr);
                    self.emit(IrInst::ListTake {
                        dst,
                        list: src,
                        count,
                    });
                    Ok(dst)
                } else {
                    Ok(src)
                }
            }
            CheckedExprKind::ItemAt { index, list } => {
                let l = self.lower_expr(ctx, list)?;
                let idx = self.lower_expr(ctx, index)?;
                let len = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ListLen { dst: len, list: l });
                let zero = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ConstInt { dst: zero, value: 0 });
                let ge0 = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::BinOp {
                    dst: ge0,
                    op: IrBinOp::Gte,
                    lhs: idx,
                    rhs: zero,
                });
                let lt_len = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::BinOp {
                    dst: lt_len,
                    op: IrBinOp::Lt,
                    lhs: idx,
                    rhs: len,
                });
                let in_bounds = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::BinOp {
                    dst: in_bounds,
                    op: IrBinOp::And,
                    lhs: ge0,
                    rhs: lt_len,
                });
                let elem_ty = match &expr.ty {
                    Type::Optional(inner) => IrType::from_clarity(inner),
                    _ => IrType::Int,
                };
                let res_slot = self.alloc_slot("__item_at".to_string(), IrType::Ptr);
                let ok_bb = self.new_block("item_some");
                let none_bb = self.new_block("item_none");
                let merge_bb = self.new_block("item_merge");
                self.terminate(IrTerminator::Branch {
                    cond: in_bounds,
                    then_bb: ok_bb,
                    else_bb: none_bb,
                });
                self.switch_to(ok_bb);
                let elem = self.fresh_vreg(elem_ty);
                self.emit(IrInst::ListGet {
                    dst: elem,
                    list: l,
                    idx,
                });
                let some_tag = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ConstInt {
                    dst: some_tag,
                    value: 0,
                });
                let some_rec = self.fresh_vreg(IrType::Ptr);
                self.emit(IrInst::AllocRecord {
                    dst: some_rec,
                    fields: vec![some_tag, elem],
                });
                self.emit(IrInst::StoreSlot {
                    slot: res_slot,
                    val: some_rec,
                });
                self.terminate(IrTerminator::Jump(merge_bb));
                self.switch_to(none_bb);
                let none_tag = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ConstInt {
                    dst: none_tag,
                    value: 1,
                });
                let none_payload = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ConstInt {
                    dst: none_payload,
                    value: 0,
                });
                let none_rec = self.fresh_vreg(IrType::Ptr);
                self.emit(IrInst::AllocRecord {
                    dst: none_rec,
                    fields: vec![none_tag, none_payload],
                });
                self.emit(IrInst::StoreSlot {
                    slot: res_slot,
                    val: none_rec,
                });
                self.terminate(IrTerminator::Jump(merge_bb));
                self.switch_to(merge_bb);
                let dst = self.fresh_vreg(IrType::Ptr);
                self.emit(IrInst::LoadSlot {
                    dst,
                    slot: res_slot,
                });
                Ok(dst)
            }
            CheckedExprKind::Combinator {
                receiver,
                kind,
                arg,
            } => match kind {
                crate::types::CombinatorKind::OptionOkOr => {
                    let res_slot = self.alloc_slot("__opt_ok_or".to_string(), IrType::Ptr);
                    let wrapped = self.lower_expr(ctx, receiver)?;
                    let tag = self.fresh_vreg(IrType::Int);
                    self.emit(IrInst::LoadField {
                        dst: tag,
                        ptr: wrapped,
                        field_idx: 0,
                    });
                    let zero = self.fresh_vreg(IrType::Int);
                    self.emit(IrInst::ConstInt { dst: zero, value: 0 });
                    let is_some = self.fresh_vreg(IrType::Bool);
                    self.emit(IrInst::BinOp {
                        dst: is_some,
                        op: IrBinOp::Eq,
                        lhs: tag,
                        rhs: zero,
                    });
                    let some_bb = self.new_block("okor_some");
                    let none_bb = self.new_block("okor_none");
                    let merge_bb = self.new_block("okor_merge");
                    self.terminate(IrTerminator::Branch {
                        cond: is_some,
                        then_bb: some_bb,
                        else_bb: none_bb,
                    });
                    self.switch_to(some_bb);
                    self.emit(IrInst::StoreSlot {
                        slot: res_slot,
                        val: wrapped,
                    });
                    self.terminate(IrTerminator::Jump(merge_bb));
                    self.switch_to(none_bb);
                    let err_val = self.lower_expr(ctx, arg)?;
                    let one = self.fresh_vreg(IrType::Int);
                    self.emit(IrInst::ConstInt { dst: one, value: 1 });
                    let err_rec = self.fresh_vreg(IrType::Ptr);
                    self.emit(IrInst::AllocRecord {
                        dst: err_rec,
                        fields: vec![one, err_val],
                    });
                    self.emit(IrInst::StoreSlot {
                        slot: res_slot,
                        val: err_rec,
                    });
                    self.terminate(IrTerminator::Jump(merge_bb));
                    self.switch_to(merge_bb);
                    let dst = self.fresh_vreg(IrType::Ptr);
                    self.emit(IrInst::LoadSlot {
                        dst,
                        slot: res_slot,
                    });
                    Ok(dst)
                }
                crate::types::CombinatorKind::ResultUnwrapOr
                | crate::types::CombinatorKind::OptionUnwrapOr => {
                    let res_ty = IrType::from_clarity(&expr.ty);
                    let res_slot = self.alloc_slot("__unwrap_or".to_string(), res_ty);
                    let wrapped = self.lower_expr(ctx, receiver)?;
                    let tag = self.fresh_vreg(IrType::Int);
                    self.emit(IrInst::LoadField {
                        dst: tag,
                        ptr: wrapped,
                        field_idx: 0,
                    });
                    let zero = self.fresh_vreg(IrType::Int);
                    self.emit(IrInst::ConstInt { dst: zero, value: 0 });
                    let is_ok = self.fresh_vreg(IrType::Bool);
                    self.emit(IrInst::BinOp {
                        dst: is_ok,
                        op: IrBinOp::Eq,
                        lhs: tag,
                        rhs: zero,
                    });
                    let ok_bb = self.new_block("unwrap_ok");
                    let fb_bb = self.new_block("unwrap_fb");
                    let merge_bb = self.new_block("unwrap_merge");
                    self.terminate(IrTerminator::Branch {
                        cond: is_ok,
                        then_bb: ok_bb,
                        else_bb: fb_bb,
                    });
                    self.switch_to(ok_bb);
                    let ok_val = self.fresh_vreg(res_ty);
                    self.emit(IrInst::LoadField {
                        dst: ok_val,
                        ptr: wrapped,
                        field_idx: 1,
                    });
                    self.emit(IrInst::StoreSlot {
                        slot: res_slot,
                        val: ok_val,
                    });
                    self.terminate(IrTerminator::Jump(merge_bb));
                    self.switch_to(fb_bb);
                    let fb_val = self.lower_expr(ctx, arg)?;
                    self.emit(IrInst::StoreSlot {
                        slot: res_slot,
                        val: fb_val,
                    });
                    self.terminate(IrTerminator::Jump(merge_bb));
                    self.switch_to(merge_bb);
                    let dst = self.fresh_vreg(res_ty);
                    self.emit(IrInst::LoadSlot {
                        dst,
                        slot: res_slot,
                    });
                    Ok(dst)
                }
                other => Err(format!(
                    "Native IR lowering does not yet support combinator {other:?}"
                )),
            },
            CheckedExprKind::OrDefault {
                expr: inner,
                fallback,
                is_result,
            } => {
                if !*is_result {
                    if let CheckedExprKind::ItemAt { index, list } = &inner.kind {
                        let l = self.lower_expr(ctx, list)?;
                        let idx = self.lower_expr(ctx, index)?;
                        let def = self.lower_expr(ctx, fallback)?;
                        let dst = self.fresh_vreg(IrType::from_clarity(&expr.ty));
                        self.emit(IrInst::ListGetOrDefault {
                            dst,
                            list: l,
                            idx,
                            default: def,
                        });
                        return Ok(dst);
                    }
                    if let CheckedExprKind::ValueAt { key, map } = &inner.kind {
                        let m = self.lower_expr(ctx, map)?;
                        let k = self.lower_expr(ctx, key)?;
                        let def = self.lower_expr(ctx, fallback)?;
                        let dst = self.fresh_vreg(IrType::from_clarity(&expr.ty));
                        let key_is_str = matches!(key.ty, Type::Text | Type::TemplateLiteral(_));
                        self.emit(IrInst::MapGetOrDefault {
                            dst,
                            map: m,
                            key: k,
                            default: def,
                            key_is_str,
                        });
                        return Ok(dst);
                    }
                }
                let res_ty = IrType::from_clarity(&expr.ty);
                let res_slot = self.alloc_slot("__or_def".to_string(), res_ty);
                let wrapped = self.lower_expr(ctx, inner)?;
                let tag = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::LoadField {
                    dst: tag,
                    ptr: wrapped,
                    field_idx: 0,
                });
                let zero = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ConstInt { dst: zero, value: 0 });
                let is_ok = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::BinOp {
                    dst: is_ok,
                    op: IrBinOp::Eq,
                    lhs: tag,
                    rhs: zero,
                });
                let ok_bb = self.new_block("ordef_ok");
                let fb_bb = self.new_block("ordef_fb");
                let merge_bb = self.new_block("ordef_merge");
                self.terminate(IrTerminator::Branch {
                    cond: is_ok,
                    then_bb: ok_bb,
                    else_bb: fb_bb,
                });
                self.switch_to(ok_bb);
                let ok_val = self.fresh_vreg(res_ty);
                self.emit(IrInst::LoadField {
                    dst: ok_val,
                    ptr: wrapped,
                    field_idx: 1,
                });
                self.emit(IrInst::StoreSlot {
                    slot: res_slot,
                    val: ok_val,
                });
                self.terminate(IrTerminator::Jump(merge_bb));
                self.switch_to(fb_bb);
                let fb_val = self.lower_expr(ctx, fallback)?;
                self.emit(IrInst::StoreSlot {
                    slot: res_slot,
                    val: fb_val,
                });
                self.terminate(IrTerminator::Jump(merge_bb));
                self.switch_to(merge_bb);
                let dst = self.fresh_vreg(res_ty);
                self.emit(IrInst::LoadSlot {
                    dst,
                    slot: res_slot,
                });
                Ok(dst)
            }
            CheckedExprKind::OrFail {
                expr: inner, ok_ty, ..
            } => {
                let wrapped = self.lower_expr(ctx, inner)?;
                let tag = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::LoadField {
                    dst: tag,
                    ptr: wrapped,
                    field_idx: 0,
                });
                let zero = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ConstInt { dst: zero, value: 0 });
                let is_ok = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::BinOp {
                    dst: is_ok,
                    op: IrBinOp::Eq,
                    lhs: tag,
                    rhs: zero,
                });
                let ok_bb = self.new_block("orfail_ok");
                let err_bb = self.new_block("orfail_err");
                self.terminate(IrTerminator::Branch {
                    cond: is_ok,
                    then_bb: ok_bb,
                    else_bb: err_bb,
                });
                self.switch_to(err_bb);
                self.terminate(IrTerminator::Return(Some(wrapped)));
                self.switch_to(ok_bb);
                let ok_val = self.fresh_vreg(IrType::from_clarity(ok_ty));
                self.emit(IrInst::LoadField {
                    dst: ok_val,
                    ptr: wrapped,
                    field_idx: 1,
                });
                Ok(ok_val)
            }
            CheckedExprKind::StateCheck { expr: inner, check } => {
                let wrapped = self.lower_expr(ctx, inner)?;
                let tag = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::LoadField {
                    dst: tag,
                    ptr: wrapped,
                    field_idx: 0,
                });
                let expected_val = match check {
                    StateCheckKind::IsOk | StateCheckKind::IsSome => 0,
                    StateCheckKind::IsError | StateCheckKind::IsNone => 1,
                };
                let expected = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ConstInt {
                    dst: expected,
                    value: expected_val,
                });
                let dst = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::BinOp {
                    dst,
                    op: IrBinOp::Eq,
                    lhs: tag,
                    rhs: expected,
                });
                Ok(dst)
            }
            CheckedExprKind::IfNarrow {
                subject,
                binding,
                guard,
                then_expr,
                else_expr,
                ..
            } => {
                let res_ty = IrType::from_clarity(&expr.ty);
                let res_slot = self.alloc_slot("__ifnarrow_res".to_string(), res_ty);
                let wrapped = self.lower_expr(ctx, subject)?;
                let tag = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::LoadField {
                    dst: tag,
                    ptr: wrapped,
                    field_idx: 0,
                });
                let zero = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ConstInt { dst: zero, value: 0 });
                let is_ok = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::BinOp {
                    dst: is_ok,
                    op: IrBinOp::Eq,
                    lhs: tag,
                    rhs: zero,
                });
                let then_bb = self.new_block("ifnarrow_then");
                let else_bb = self.new_block("ifnarrow_else");
                let merge_bb = self.new_block("ifnarrow_merge");
                self.terminate(IrTerminator::Branch {
                    cond: is_ok,
                    then_bb,
                    else_bb,
                });
                self.switch_to(then_bb);
                let inner_ty = match &subject.ty {
                    Type::Result(ok, _) | Type::Optional(ok) => ok.as_ref().clone(),
                    _ => Type::Unknown,
                };
                let inner_ir = IrType::from_clarity(&inner_ty);
                let payload = self.fresh_vreg(inner_ir);
                self.emit(IrInst::LoadField {
                    dst: payload,
                    ptr: wrapped,
                    field_idx: 1,
                });
                let saved = self.locals.clone();
                let bslot = self.alloc_slot(binding.clone(), inner_ir);
                self.emit(IrInst::StoreSlot {
                    slot: bslot,
                    val: payload,
                });
                self.locals.insert(binding.clone(), (bslot, inner_ty));
                if let Some(g) = guard {
                    let gv = self.lower_expr(ctx, g)?;
                    let g_bb = self.new_block("ifnarrow_guard");
                    self.terminate(IrTerminator::Branch {
                        cond: gv,
                        then_bb: g_bb,
                        else_bb,
                    });
                    self.switch_to(g_bb);
                }
                let tv = self.lower_expr(ctx, then_expr)?;
                self.emit(IrInst::StoreSlot {
                    slot: res_slot,
                    val: tv,
                });
                self.terminate(IrTerminator::Jump(merge_bb));
                self.locals = saved;
                self.switch_to(else_bb);
                let ev = self.lower_expr(ctx, else_expr)?;
                self.emit(IrInst::StoreSlot {
                    slot: res_slot,
                    val: ev,
                });
                self.terminate(IrTerminator::Jump(merge_bb));
                self.switch_to(merge_bb);
                let dst = self.fresh_vreg(res_ty);
                self.emit(IrInst::LoadSlot {
                    dst,
                    slot: res_slot,
                });
                Ok(dst)
            }
            CheckedExprKind::JoinText { list, sep } => {
                let lv = self.lower_expr(ctx, list)?;
                let sv = self.lower_expr(ctx, sep)?;
                let empty_id = ctx.intern_str("");
                let empty_v = self.fresh_vreg(IrType::Str);
                self.emit(IrInst::ConstStr {
                    dst: empty_v,
                    str_id: empty_id,
                });
                let acc_slot = self.alloc_slot("__join_acc".to_string(), IrType::Str);
                self.emit(IrInst::StoreSlot {
                    slot: acc_slot,
                    val: empty_v,
                });
                let idx_slot = self.alloc_slot("__join_i".to_string(), IrType::Int);
                let zero = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ConstInt { dst: zero, value: 0 });
                self.emit(IrInst::StoreSlot {
                    slot: idx_slot,
                    val: zero,
                });
                let len_v = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ListLen {
                    dst: len_v,
                    list: lv,
                });
                let hdr_bb = self.new_block("join_hdr");
                let body_bb = self.new_block("join_body");
                let sep_bb = self.new_block("join_sep");
                let cat_bb = self.new_block("join_cat");
                let exit_bb = self.new_block("join_exit");
                self.terminate(IrTerminator::Jump(hdr_bb));
                self.switch_to(hdr_bb);
                let cur_i = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::LoadSlot {
                    dst: cur_i,
                    slot: idx_slot,
                });
                let cond = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::BinOp {
                    dst: cond,
                    op: IrBinOp::Lt,
                    lhs: cur_i,
                    rhs: len_v,
                });
                self.terminate(IrTerminator::Branch {
                    cond,
                    then_bb: body_bb,
                    else_bb: exit_bb,
                });
                self.switch_to(body_bb);
                let gt0 = self.fresh_vreg(IrType::Bool);
                self.emit(IrInst::BinOp {
                    dst: gt0,
                    op: IrBinOp::Gt,
                    lhs: cur_i,
                    rhs: zero,
                });
                self.terminate(IrTerminator::Branch {
                    cond: gt0,
                    then_bb: sep_bb,
                    else_bb: cat_bb,
                });
                self.switch_to(sep_bb);
                let acc1 = self.fresh_vreg(IrType::Str);
                self.emit(IrInst::LoadSlot {
                    dst: acc1,
                    slot: acc_slot,
                });
                let with_sep = self.fresh_vreg(IrType::Str);
                self.emit(IrInst::StrConcat {
                    dst: with_sep,
                    lhs: acc1,
                    rhs: sv,
                });
                self.emit(IrInst::StoreSlot {
                    slot: acc_slot,
                    val: with_sep,
                });
                self.terminate(IrTerminator::Jump(cat_bb));
                self.switch_to(cat_bb);
                let item = self.fresh_vreg(IrType::Str);
                self.emit(IrInst::ListGet {
                    dst: item,
                    list: lv,
                    idx: cur_i,
                });
                let acc2 = self.fresh_vreg(IrType::Str);
                self.emit(IrInst::LoadSlot {
                    dst: acc2,
                    slot: acc_slot,
                });
                let next_acc = self.fresh_vreg(IrType::Str);
                self.emit(IrInst::StrConcat {
                    dst: next_acc,
                    lhs: acc2,
                    rhs: item,
                });
                self.emit(IrInst::StoreSlot {
                    slot: acc_slot,
                    val: next_acc,
                });
                let one = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::ConstInt { dst: one, value: 1 });
                let next_i = self.fresh_vreg(IrType::Int);
                self.emit(IrInst::BinOp {
                    dst: next_i,
                    op: IrBinOp::Add,
                    lhs: cur_i,
                    rhs: one,
                });
                self.emit(IrInst::StoreSlot {
                    slot: idx_slot,
                    val: next_i,
                });
                self.terminate(IrTerminator::Jump(hdr_bb));
                self.switch_to(exit_bb);
                let dst = self.fresh_vreg(IrType::Str);
                self.emit(IrInst::LoadSlot {
                    dst,
                    slot: acc_slot,
                });
                Ok(dst)
            }
            CheckedExprKind::IfExpr {
                condition,
                then_expr,
                else_expr,
            } => {
                let res_ty = IrType::from_clarity(&expr.ty);
                let res_slot = self.alloc_slot("__if_res".to_string(), res_ty);
                let cond = self.lower_expr(ctx, condition)?;
                let then_bb = self.new_block("ifexpr_then");
                let else_bb = self.new_block("ifexpr_else");
                let merge_bb = self.new_block("ifexpr_merge");
                self.terminate(IrTerminator::Branch {
                    cond,
                    then_bb,
                    else_bb,
                });

                self.switch_to(then_bb);
                let tv = self.lower_expr(ctx, then_expr)?;
                self.emit(IrInst::StoreSlot {
                    slot: res_slot,
                    val: tv,
                });
                self.terminate(IrTerminator::Jump(merge_bb));

                self.switch_to(else_bb);
                let ev = self.lower_expr(ctx, else_expr)?;
                self.emit(IrInst::StoreSlot {
                    slot: res_slot,
                    val: ev,
                });
                self.terminate(IrTerminator::Jump(merge_bb));

                self.switch_to(merge_bb);
                let dst = self.fresh_vreg(res_ty);
                self.emit(IrInst::LoadSlot {
                    dst,
                    slot: res_slot,
                });
                Ok(dst)
            }
            CheckedExprKind::CapabilityCall {
                capability,
                module_id,
                method,
                args,
            } => {
                let (cap_slot, _) = self
                    .caps
                    .get(capability)
                    .cloned()
                    .ok_or_else(|| format!("IR lowering: capability '{}' not in scope", capability))?;
                let cap_v = self.fresh_vreg(IrType::Ptr);
                self.emit(IrInst::LoadSlot {
                    dst: cap_v,
                    slot: cap_slot,
                });
                let method_idx = ctx
                    .cap_methods
                    .get(&(*module_id, capability.clone()))
                    .and_then(|m| m.get(method))
                    .copied()
                    .unwrap_or(0);
                let mut lowered_args = Vec::with_capacity(args.len());
                for a in args {
                    lowered_args.push(self.lower_expr(ctx, a)?);
                }
                let ret_ty = IrType::from_clarity(&expr.ty);
                let dst = if ret_ty == IrType::Void {
                    None
                } else {
                    Some(self.fresh_vreg(ret_ty))
                };
                self.emit(IrInst::CallCap {
                    dst,
                    cap: cap_v,
                    method_idx,
                    args: lowered_args,
                });
                Ok(dst.unwrap_or_else(|| self.emit_void_zero()))
            }
            CheckedExprKind::Call {
                callee:
                    CallTarget::CExtern {
                        library,
                        symbol,
                        param_types,
                        return_type,
                        c_param_types,
                        c_return_type,
                        variadic_fixed,
                    },
                args,
            } => {
                let mut lowered_args = Vec::with_capacity(args.len());
                let mut c_arg_types = Vec::with_capacity(param_types.len());
                for (idx, (a, pty)) in args.iter().zip(param_types.iter()).enumerate() {
                    let mut cty = c_param_types
                        .get(idx)
                        .cloned()
                        .unwrap_or_else(|| CAbiType::from_clarity(ctx.program, pty));
                    // C default argument promotions: variadic `_Bool` promotes to `int`.
                    if variadic_fixed.is_some_and(|fixed| idx >= fixed) && cty == CAbiType::Bool {
                        cty = CAbiType::Int32;
                    }
                    if let CAbiType::Callback {
                        params: cb_params,
                        ret: cb_ret,
                    } = &cty
                    {
                        let cb_val = self.lower_c_callback_arg(ctx, a, cb_params, cb_ret)?;
                        lowered_args.push(cb_val);
                    } else {
                        lowered_args.push(self.lower_expr(ctx, a)?);
                    }
                    c_arg_types.push(cty);
                }
                let arg_types: Vec<IrType> =
                    param_types.iter().map(IrType::from_clarity).collect();
                let ret_type = IrType::from_clarity(return_type);
                let c_ret_type = Some(c_return_type.clone());
                let dst = if ret_type == IrType::Void {
                    None
                } else {
                    Some(self.fresh_vreg(ret_type))
                };
                self.emit(IrInst::CCall {
                    dst,
                    library: library.clone(),
                    symbol: symbol.clone(),
                    arg_types,
                    ret_type,
                    c_arg_types,
                    c_ret_type,
                    variadic_fixed: *variadic_fixed,
                    args: lowered_args,
                });
                Ok(dst.unwrap_or_else(|| self.emit_void_zero()))
            }
            CheckedExprKind::Call { callee, args } => {
                let mut lowered_args = Vec::with_capacity(args.len());
                for a in args {
                    lowered_args.push(self.lower_expr(ctx, a)?);
                }
                match callee {
                    CallTarget::Builtin(BuiltinFunc::Print) => {
                        let s = self.coerce_to_str(lowered_args[0], &args[0].ty);
                        self.emit(IrInst::Print { val: s });
                        Ok(self.emit_void_zero())
                    }
                    CallTarget::Builtin(BuiltinFunc::ReadFile) => {
                        let dst = self.fresh_vreg(IrType::Str);
                        self.emit(IrInst::FileRead {
                            dst,
                            path: lowered_args[0],
                        });
                        Ok(dst)
                    }
                    CallTarget::Builtin(BuiltinFunc::WriteFile) => {
                        self.emit(IrInst::FileWrite {
                            path: lowered_args[0],
                            content: lowered_args[1],
                        });
                        Ok(self.emit_void_zero())
                    }
                    CallTarget::Builtin(BuiltinFunc::ClockMs) => {
                        let dst = self.fresh_vreg(IrType::Int);
                        self.emit(IrInst::ClockMs { dst });
                        Ok(dst)
                    }
                    CallTarget::Builtin(BuiltinFunc::ServeHttpOnce) => {
                        let dst = self.fresh_vreg(IrType::Int);
                        self.emit(IrInst::TcpServeHttpOnce {
                            dst,
                            port: lowered_args[0],
                            body: lowered_args[1],
                        });
                        Ok(dst)
                    }
                    CallTarget::Builtin(BuiltinFunc::CReadI64) => {
                        let dst = self.fresh_vreg(IrType::Int);
                        self.emit(IrInst::CMemRead {
                            dst,
                            ptr: lowered_args[0],
                            width: CMemWidth::I64,
                        });
                        Ok(dst)
                    }
                    CallTarget::Builtin(BuiltinFunc::CReadF64) => {
                        let dst = self.fresh_vreg(IrType::Float);
                        self.emit(IrInst::CMemRead {
                            dst,
                            ptr: lowered_args[0],
                            width: CMemWidth::F64,
                        });
                        Ok(dst)
                    }
                    CallTarget::Builtin(BuiltinFunc::CReadU8) => {
                        let dst = self.fresh_vreg(IrType::Int);
                        self.emit(IrInst::CMemRead {
                            dst,
                            ptr: lowered_args[0],
                            width: CMemWidth::U8,
                        });
                        Ok(dst)
                    }
                    CallTarget::Builtin(BuiltinFunc::CWriteI64) => {
                        self.emit(IrInst::CMemWrite {
                            ptr: lowered_args[0],
                            val: lowered_args[1],
                            width: CMemWidth::I64,
                        });
                        Ok(self.emit_void_zero())
                    }
                    CallTarget::Builtin(BuiltinFunc::CWriteF64) => {
                        self.emit(IrInst::CMemWrite {
                            ptr: lowered_args[0],
                            val: lowered_args[1],
                            width: CMemWidth::F64,
                        });
                        Ok(self.emit_void_zero())
                    }
                    CallTarget::Builtin(BuiltinFunc::CWriteU8) => {
                        self.emit(IrInst::CMemWrite {
                            ptr: lowered_args[0],
                            val: lowered_args[1],
                            width: CMemWidth::U8,
                        });
                        Ok(self.emit_void_zero())
                    }
                    CallTarget::Builtin(BuiltinFunc::CReadCStr) => {
                        let dst = self.fresh_vreg(IrType::Str);
                        self.emit(IrInst::CReadCStr {
                            dst,
                            ptr: lowered_args[0],
                        });
                        Ok(dst)
                    }
                    CallTarget::Builtin(BuiltinFunc::ToText) => {
                        Ok(self.coerce_to_str(lowered_args[0], &args[0].ty))
                    }
                    CallTarget::Builtin(BuiltinFunc::JsonEscape) => {
                        if let Some(CheckedExpr {
                            kind: CheckedExprKind::StringLit(lit),
                            ..
                        }) = args.first()
                        {
                            let escaped = crate::std_pkgs::json::escape_json_str(lit);
                            let sid = ctx.intern_str(&escaped);
                            let dst = self.fresh_vreg(IrType::Str);
                            self.emit(IrInst::ConstStr { dst, str_id: sid });
                            Ok(dst)
                        } else {
                            let s = self.coerce_to_str(lowered_args[0], &args[0].ty);
                            let qid = ctx.intern_str("\"");
                            let q1 = self.fresh_vreg(IrType::Str);
                            self.emit(IrInst::ConstStr { dst: q1, str_id: qid });
                            let tmp = self.fresh_vreg(IrType::Str);
                            self.emit(IrInst::StrConcat { dst: tmp, lhs: q1, rhs: s });
                            let q2 = self.fresh_vreg(IrType::Str);
                            self.emit(IrInst::ConstStr { dst: q2, str_id: qid });
                            let dst = self.fresh_vreg(IrType::Str);
                            self.emit(IrInst::StrConcat { dst, lhs: tmp, rhs: q2 });
                            Ok(dst)
                        }
                    }
                    CallTarget::Builtin(BuiltinFunc::SqlEscape) => {
                        if let Some(CheckedExpr {
                            kind: CheckedExprKind::StringLit(lit),
                            ..
                        }) = args.first()
                        {
                            let escaped = format!("'{}'", lit.replace('\'', "''"));
                            let sid = ctx.intern_str(&escaped);
                            let dst = self.fresh_vreg(IrType::Str);
                            self.emit(IrInst::ConstStr { dst, str_id: sid });
                            Ok(dst)
                        } else {
                            let s = self.coerce_to_str(lowered_args[0], &args[0].ty);
                            let qid = ctx.intern_str("'");
                            let q1 = self.fresh_vreg(IrType::Str);
                            self.emit(IrInst::ConstStr { dst: q1, str_id: qid });
                            let tmp = self.fresh_vreg(IrType::Str);
                            self.emit(IrInst::StrConcat { dst: tmp, lhs: q1, rhs: s });
                            let q2 = self.fresh_vreg(IrType::Str);
                            self.emit(IrInst::ConstStr { dst: q2, str_id: qid });
                            let dst = self.fresh_vreg(IrType::Str);
                            self.emit(IrInst::StrConcat { dst, lhs: tmp, rhs: q2 });
                            Ok(dst)
                        }
                    }
                    CallTarget::Builtin(BuiltinFunc::Contains)
                        if matches!(args.first().map(|a| &a.ty), Some(Type::Map(_, _))) =>
                    {
                        let key_is_str = matches!(
                            args.get(1).map(|a| &a.ty),
                            Some(Type::Text | Type::TemplateLiteral(_))
                        );
                        let dst = self.fresh_vreg(IrType::Bool);
                        self.emit(IrInst::MapHas {
                            dst,
                            map: lowered_args[0],
                            key: lowered_args[1],
                            key_is_str,
                        });
                        Ok(dst)
                    }
                    CallTarget::Builtin(BuiltinFunc::Contains)
                        if matches!(
                            args.first().map(|a| &a.ty),
                            Some(Type::Text | Type::TemplateLiteral(_))
                        ) =>
                    {
                        let dst = self.fresh_vreg(IrType::Bool);
                        self.emit(IrInst::StrContains {
                            dst,
                            haystack: lowered_args[0],
                            needle: lowered_args[1],
                        });
                        Ok(dst)
                    }
                    CallTarget::Builtin(BuiltinFunc::ParseWhole) => {
                        let dst = self.fresh_vreg(IrType::Ptr);
                        self.emit(IrInst::HostStdCall {
                            dst: Some(dst),
                            module: "clarity:__builtin".to_string(),
                            func: "parseInteger".to_string(),
                            arg_kinds: vec![HostValKind::Str],
                            ret_kind: HostValKind::ResultInt,
                            args: lowered_args,
                        });
                        Ok(dst)
                    }
                    CallTarget::Builtin(BuiltinFunc::ParseDecimal) => {
                        let dst = self.fresh_vreg(IrType::Ptr);
                        self.emit(IrInst::HostStdCall {
                            dst: Some(dst),
                            module: "clarity:__builtin".to_string(),
                            func: "parseDecimal".to_string(),
                            arg_kinds: vec![HostValKind::Str],
                            ret_kind: HostValKind::ResultFloat,
                            args: lowered_args,
                        });
                        Ok(dst)
                    }
                    CallTarget::Builtin(BuiltinFunc::Ok)
                    | CallTarget::Builtin(BuiltinFunc::Some) => {
                        let tag = self.fresh_vreg(IrType::Int);
                        self.emit(IrInst::ConstInt { dst: tag, value: 0 });
                        let dst = self.fresh_vreg(IrType::Ptr);
                        self.emit(IrInst::AllocRecord {
                            dst,
                            fields: vec![tag, lowered_args[0]],
                        });
                        Ok(dst)
                    }
                    CallTarget::Builtin(BuiltinFunc::Error) => {
                        let tag = self.fresh_vreg(IrType::Int);
                        self.emit(IrInst::ConstInt { dst: tag, value: 1 });
                        let dst = self.fresh_vreg(IrType::Ptr);
                        self.emit(IrInst::AllocRecord {
                            dst,
                            fields: vec![tag, lowered_args[0]],
                        });
                        Ok(dst)
                    }
                    CallTarget::CExtern { .. } => unreachable!("handled before generic arg lowering"),
                    CallTarget::ModuleFunc { module_id, name } => {
                        if let Some(canonical) = &ctx.program.modules[*module_id].node_builtin {
                            let arg_kinds: Vec<HostValKind> = args
                                .iter()
                                .map(|a| HostValKind::from_clarity(&a.ty))
                                .collect();
                            let ret_kind = HostValKind::from_clarity(&expr.ty);
                            let ret_ty = IrType::from_clarity(&expr.ty);
                            let dst = if ret_ty == IrType::Void {
                                None
                            } else {
                                Some(self.fresh_vreg(ret_ty))
                            };
                            self.emit(IrInst::HostStdCall {
                                dst,
                                module: canonical.clone(),
                                func: name.clone(),
                                arg_kinds,
                                ret_kind,
                                args: lowered_args,
                            });
                            return Ok(dst.unwrap_or_else(|| self.emit_void_zero()));
                        }
                        let fid = *ctx
                            .func_ids
                            .get(&(*module_id, name.clone()))
                            .ok_or_else(|| format!("IR lowering: unknown function '{}'", name))?;
                        // Append hidden runtime capability vtable arguments.
                        if let Some(target_fn) = ctx.program.modules[*module_id]
                            .functions
                            .iter()
                            .find(|f| f.name == *name)
                        {
                            for (cap_name, _) in &target_fn.runtime_caps {
                                let (slot, _) = self.caps.get(cap_name).cloned().ok_or_else(|| {
                                    format!("IR lowering: missing capability '{}' at call to '{}'", cap_name, name)
                                })?;
                                let cv = self.fresh_vreg(IrType::Ptr);
                                self.emit(IrInst::LoadSlot { dst: cv, slot });
                                lowered_args.push(cv);
                            }
                        }
                        let ret_ty = IrType::from_clarity(&expr.ty);
                        let dst = if ret_ty == IrType::Void {
                            None
                        } else {
                            Some(self.fresh_vreg(ret_ty))
                        };
                        self.emit(IrInst::Call {
                            dst,
                            func: fid,
                            args: lowered_args,
                        });
                        Ok(dst.unwrap_or_else(|| self.emit_void_zero()))
                    }
                    _ => Err("Native IR lowering: unsupported call target".to_string()),
                }
            }
            CheckedExprKind::Resume(arg) => {
                let resume_slot = self.resume_slot.ok_or_else(|| {
                    "IR lowering: 'resume' used outside a 'handle' effect handler".to_string()
                })?;
                let arg_v = self.lower_expr(ctx, arg)?;
                let resume_v = self.fresh_vreg(IrType::Ptr);
                self.emit(IrInst::LoadSlot {
                    dst: resume_v,
                    slot: resume_slot,
                });
                let dst_ty = match IrType::from_clarity(&expr.ty) {
                    IrType::Void => IrType::Int,
                    t => t,
                };
                let dst = self.fresh_vreg(dst_ty);
                self.emit(IrInst::CallCap {
                    dst: Some(dst),
                    cap: resume_v,
                    method_idx: 0,
                    args: vec![arg_v],
                });
                Ok(dst)
            }
            CheckedExprKind::Handle { bindings, body, .. } => {
                self.lower_handle_expr(ctx, bindings, body, &expr.ty)
            }
            other => Err(format!(
                "Native IR lowering does not yet support expression {:?}",
                std::mem::discriminant(other)
            )),
        }
    }

    fn lower_c_callback_arg(
        &mut self,
        ctx: &mut ProgramLowerer<'_>,
        arg: &CheckedExpr,
        cb_params: &[CAbiType],
        cb_ret: &CAbiType,
    ) -> Result<VReg, String> {
        let fid = match &arg.kind {
            CheckedExprKind::FuncRef { module_id, name } => {
                if let Some(target_fn) = ctx.program.modules[*module_id]
                    .functions
                    .iter()
                    .find(|f| f.name == *name)
                    && !target_fn.runtime_caps.is_empty()
                {
                    return Err(format!(
                        "IR lowering: C callback '{}' cannot require runtime capabilities",
                        name
                    ));
                }
                *ctx.func_ids
                    .get(&(*module_id, name.clone()))
                    .ok_or_else(|| format!("IR lowering: unknown C callback function '{}'", name))?
            }
            CheckedExprKind::Lambda {
                params,
                ret_ty,
                captures,
                body,
            } => {
                if !captures.is_empty() {
                    return Err(
                        "IR lowering: C callback lambda cannot capture outer variables".to_string(),
                    );
                }
                ctx.lower_c_callback_lambda(self.module_id, params, ret_ty, body)?
            }
            _ => {
                return Err(
                    "IR lowering: C callback argument must be a named function or non-capturing lambda"
                        .to_string(),
                );
            }
        };
        let dst = self.fresh_vreg(IrType::Ptr);
        self.emit(IrInst::CCallbackPtr {
            dst,
            func: fid,
            param_types: cb_params.to_vec(),
            ret_type: cb_ret.clone(),
        });
        Ok(dst)
    }

    fn lower_handle_expr(
        &mut self,
        ctx: &mut ProgramLowerer<'_>,
        bindings: &[crate::types::CheckedProvideBinding],
        body: &[CheckedStmt],
        result_ty: &Type,
    ) -> Result<VReg, String> {
        let id_k_fid = ctx.ensure_id_k_thunk();
        let k_id = self.fresh_vreg(IrType::Ptr);
        self.emit(IrInst::AllocCap {
            dst: k_id,
            methods: vec![(id_k_fid, Vec::new())],
        });

        let mut captured_locals: Vec<(String, SlotId, Type)> = self
            .locals
            .iter()
            .map(|(k, (s, ty))| (k.clone(), *s, ty.clone()))
            .collect();
        captured_locals.sort_by(|a, b| a.0.cmp(&b.0));
        let captured_meta: Vec<(String, Type)> = captured_locals
            .iter()
            .map(|(k, _, ty)| (k.clone(), ty.clone()))
            .collect();

        let mut outer_caps: Vec<(String, SlotId, usize)> = self
            .caps
            .iter()
            .map(|(k, (s, m))| (k.clone(), *s, *m))
            .collect();
        outer_caps.sort_by(|a, b| a.0.cmp(&b.0));

        let mut env_vals = Vec::with_capacity(captured_locals.len() + outer_caps.len());
        let mut body_local_vregs = Vec::with_capacity(captured_locals.len());
        for (_, slot, ty) in &captured_locals {
            let v = self.fresh_vreg(IrType::from_clarity(ty));
            self.emit(IrInst::LoadSlot {
                dst: v,
                slot: *slot,
            });
            env_vals.push(v);
            body_local_vregs.push(v);
        }
        let mut merged_caps: BTreeMap<String, (VReg, usize)> = BTreeMap::new();
        for (cname, slot, cmod) in &outer_caps {
            let v = self.fresh_vreg(IrType::Ptr);
            self.emit(IrInst::LoadSlot {
                dst: v,
                slot: *slot,
            });
            env_vals.push(v);
            merged_caps.insert(cname.clone(), (v, *cmod));
        }

        for binding in bindings {
            if binding.handlers.is_empty() {
                continue;
            }
            let cap_mod_id = binding.module_id.unwrap_or(self.module_id);
            let cap_def = ctx
                .program
                .capability_def(cap_mod_id, &binding.capability)
                .cloned();
            let ordered_names: Vec<String> = cap_def
                .map(|c| c.methods.into_iter().map(|m| m.name).collect())
                .unwrap_or_else(|| binding.handlers.iter().map(|h| h.name.clone()).collect());

            let mut vtable_entries = Vec::with_capacity(ordered_names.len());
            for mname in &ordered_names {
                let handler = binding
                    .handlers
                    .iter()
                    .find(|h| &h.name == mname)
                    .ok_or_else(|| {
                        format!(
                            "IR lowering: missing handle method '{}.{}'",
                            binding.capability, mname
                        )
                    })?;
                let thunk_id = ctx.lower_effect_handler_thunk(
                    self.module_id,
                    &binding.capability,
                    handler,
                    &captured_meta,
                    &self.caps,
                )?;
                vtable_entries.push((thunk_id, env_vals.clone()));
            }
            let cap_v = self.fresh_vreg(IrType::Ptr);
            self.emit(IrInst::AllocCap {
                dst: cap_v,
                methods: vtable_entries,
            });
            merged_caps.insert(binding.capability.clone(), (cap_v, cap_mod_id));
        }

        // Build body helper function in CPS so `return` inside `handle` exits the `handle` expression.
        let body_fid = FuncId(ctx.functions.len() as u32);
        let body_name = format!("__handle_body_{}", body_fid.0);
        ctx.functions.push(IrFunction {
            id: body_fid,
            name: body_name.clone(),
            params: Vec::new(),
            param_vregs: Vec::new(),
            return_type: IrType::Int,
            slots: Vec::new(),
            vreg_types: Vec::new(),
            blocks: Vec::new(),
            hints: IrProofHints::default(),
            is_handler_thunk: true,
        });

        let mut bfb = FnBuilder::new(body_fid, body_name, IrType::Int, self.module_id, true);
        let mut call_args = Vec::new();
        for ((lname, _, lty), lv) in captured_locals.iter().zip(body_local_vregs.into_iter()) {
            let ir_ty = IrType::from_clarity(lty);
            let pv = bfb.add_param(lname.clone(), ir_ty);
            let slot = bfb.alloc_slot(lname.clone(), ir_ty);
            bfb.emit(IrInst::StoreSlot { slot, val: pv });
            bfb.locals.insert(lname.clone(), (slot, lty.clone()));
            call_args.push(lv);
        }
        for (cname, (cv, cmod)) in &merged_caps {
            let p_name = format!("__cap_{}", cname.to_ascii_lowercase());
            let pv = bfb.add_param(p_name.clone(), IrType::Ptr);
            let slot = bfb.alloc_slot(p_name, IrType::Ptr);
            bfb.emit(IrInst::StoreSlot { slot, val: pv });
            bfb.caps.insert(cname.clone(), (slot, *cmod));
            call_args.push(*cv);
        }
        let k_param = bfb.add_param("__k".to_string(), IrType::Ptr);
        let k_slot = bfb.alloc_slot("__k".to_string(), IrType::Ptr);
        bfb.emit(IrInst::StoreSlot {
            slot: k_slot,
            val: k_param,
        });
        bfb.k_slot = Some(k_slot);
        call_args.push(k_id);

        bfb.lower_cps_stmts(ctx, body)?;
        if !bfb.cur_terminated() {
            bfb.emit_invoke_k(None);
        }
        ctx.functions[body_fid.0 as usize] = bfb.finish();

        let res_ty = match IrType::from_clarity(result_ty) {
            IrType::Void => IrType::Int,
            t => t,
        };
        let res = self.fresh_vreg(res_ty);
        self.emit(IrInst::Call {
            dst: Some(res),
            func: body_fid,
            args: call_args,
        });
        Ok(res)
    }

    fn stash_cps_temp(&mut self, val: VReg, ty: Type) -> String {
        let idx = self.cps_tmp_counter;
        self.cps_tmp_counter += 1;
        let name = format!("__cps_tmp_{}_{}", self.id.0, idx);
        let ir_ty = IrType::from_clarity(&ty);
        let slot = self.alloc_slot(name.clone(), ir_ty);
        self.emit(IrInst::StoreSlot { slot, val });
        self.locals.insert(name.clone(), (slot, ty));
        name
    }

    fn load_cps_temp(&mut self, name: &str) -> Result<VReg, String> {
        let (slot, ty) = self
            .locals
            .get(name)
            .cloned()
            .ok_or_else(|| format!("IR CPS lowering: missing temp '{}'", name))?;
        let v = self.fresh_vreg(IrType::from_clarity(&ty));
        self.emit(IrInst::LoadSlot { dst: v, slot });
        Ok(v)
    }

    fn emit_invoke_k(&mut self, val: Option<VReg>) {
        if self.cur_terminated() {
            return;
        }
        let Some(k_slot) = self.k_slot else {
            self.terminate(IrTerminator::Return(val));
            return;
        };
        let arg = val.unwrap_or_else(|| {
            let z = self.fresh_vreg(IrType::Int);
            self.emit(IrInst::ConstInt { dst: z, value: 0 });
            z
        });
        let kv = self.fresh_vreg(IrType::Ptr);
        self.emit(IrInst::LoadSlot {
            dst: kv,
            slot: k_slot,
        });
        let res = self.fresh_vreg(IrType::Int);
        self.emit(IrInst::CallCap {
            dst: Some(res),
            cap: kv,
            method_idx: 0,
            args: vec![arg],
        });
        self.terminate(IrTerminator::Return(Some(res)));
    }

    fn lower_cps_stmts(
        &mut self,
        ctx: &mut ProgramLowerer<'_>,
        stmts: &[CheckedStmt],
    ) -> Result<(), String> {
        if self.cur_terminated() {
            return Ok(());
        }
        if stmts.is_empty() {
            self.emit_invoke_k(None);
            return Ok(());
        }
        let first = &stmts[0];
        let rest = &stmts[1..];
        match &first.kind {
            CheckedStmtKind::Let { name, ty, value, .. } => {
                let name = name.clone();
                let ty = ty.clone();
                self.lower_cps_expr(ctx, value, &|fb, ctx, val| {
                    let ir_ty = IrType::from_clarity(&ty);
                    let slot = fb.alloc_slot(name.clone(), ir_ty);
                    fb.emit(IrInst::StoreSlot { slot, val });
                    fb.locals.insert(name.clone(), (slot, ty.clone()));
                    fb.lower_cps_stmts(ctx, rest)
                })
            }
            CheckedStmtKind::Set { name, value } => {
                let name = name.clone();
                self.lower_cps_expr(ctx, value, &|fb, ctx, val| {
                    let (slot, _) = fb
                        .locals
                        .get(&name)
                        .cloned()
                        .ok_or_else(|| format!("IR CPS lowering: undefined local '{}'", name))?;
                    fb.emit(IrInst::StoreSlot { slot, val });
                    fb.lower_cps_stmts(ctx, rest)
                })
            }
            CheckedStmtKind::Return(opt) => {
                if let Some(e) = opt {
                    self.lower_cps_expr(ctx, e, &|fb, _ctx, val| {
                        fb.emit_invoke_k(Some(val));
                        Ok(())
                    })
                } else {
                    self.emit_invoke_k(None);
                    Ok(())
                }
            }
            CheckedStmtKind::If {
                condition,
                then_stmts,
                else_stmts,
            } => {
                self.lower_cps_expr(ctx, condition, &|fb, ctx, cond| {
                    let then_bb = fb.new_block("cps_if_then");
                    let else_bb = fb.new_block("cps_if_else");
                    fb.terminate(IrTerminator::Branch {
                        cond,
                        then_bb,
                        else_bb,
                    });
                    let saved_locals = fb.locals.clone();

                    fb.switch_to(then_bb);
                    let mut then_all = Vec::with_capacity(then_stmts.len() + rest.len());
                    then_all.extend_from_slice(then_stmts);
                    then_all.extend_from_slice(rest);
                    fb.lower_cps_stmts(ctx, &then_all)?;

                    fb.locals = saved_locals;
                    fb.switch_to(else_bb);
                    let mut else_all =
                        Vec::with_capacity(else_stmts.as_ref().map_or(0, Vec::len) + rest.len());
                    if let Some(es) = else_stmts {
                        else_all.extend_from_slice(es);
                    }
                    else_all.extend_from_slice(rest);
                    fb.lower_cps_stmts(ctx, &else_all)
                })
            }
            CheckedStmtKind::Expr(e)
            | CheckedStmtKind::Discard(e)
            | CheckedStmtKind::Consume(e) => {
                self.lower_cps_expr(ctx, e, &|fb, ctx, _val| fb.lower_cps_stmts(ctx, rest))
            }
            CheckedStmtKind::Race {
                name, ty, branches, ..
            } => {
                let name = name.clone();
                let ty = ty.clone();
                if let Some((_, first_expr)) = branches.first() {
                    self.lower_cps_expr(ctx, first_expr, &|fb, ctx, val| {
                        let ir_ty = IrType::from_clarity(&ty);
                        let slot = fb.alloc_slot(name.clone(), ir_ty);
                        fb.emit(IrInst::StoreSlot { slot, val });
                        fb.locals.insert(name.clone(), (slot, ty.clone()));
                        fb.lower_cps_stmts(ctx, rest)
                    })
                } else {
                    let ir_ty = IrType::from_clarity(&ty);
                    let val = self.emit_void_zero();
                    let slot = self.alloc_slot(name.clone(), ir_ty);
                    self.emit(IrInst::StoreSlot { slot, val });
                    self.locals.insert(name, (slot, ty));
                    self.lower_cps_stmts(ctx, rest)
                }
            }
            CheckedStmtKind::Prove(_) => self.lower_cps_stmts(ctx, rest),
            _ => {
                self.lower_stmt(ctx, first)?;
                self.lower_cps_stmts(ctx, rest)
            }
        }
    }

    fn spawn_cps_cont_thunk(
        &mut self,
        ctx: &mut ProgramLowerer<'_>,
        val_ir_ty: IrType,
        cont: &dyn Fn(&mut FnBuilder, &mut ProgramLowerer<'_>, VReg) -> Result<(), String>,
    ) -> Result<(FuncId, Vec<VReg>), String> {
        let k_slot = self
            .k_slot
            .ok_or_else(|| "IR CPS lowering: missing continuation slot".to_string())?;
        let mut captured_locals: Vec<(String, SlotId, Type)> = self
            .locals
            .iter()
            .map(|(k, (s, ty))| (k.clone(), *s, ty.clone()))
            .collect();
        captured_locals.sort_by(|a, b| a.0.cmp(&b.0));

        let mut captured_caps: Vec<(String, SlotId, usize)> = self
            .caps
            .iter()
            .map(|(k, (s, m))| (k.clone(), *s, *m))
            .collect();
        captured_caps.sort_by(|a, b| a.0.cmp(&b.0));

        let has_resume = self.resume_slot.is_some();

        let mut env_vals = Vec::with_capacity(
            captured_locals.len() + captured_caps.len() + 1 + usize::from(has_resume),
        );
        for (_, slot, ty) in &captured_locals {
            let v = self.fresh_vreg(IrType::from_clarity(ty));
            self.emit(IrInst::LoadSlot {
                dst: v,
                slot: *slot,
            });
            env_vals.push(v);
        }
        for (_, slot, _) in &captured_caps {
            let v = self.fresh_vreg(IrType::Ptr);
            self.emit(IrInst::LoadSlot {
                dst: v,
                slot: *slot,
            });
            env_vals.push(v);
        }
        let kv = self.fresh_vreg(IrType::Ptr);
        self.emit(IrInst::LoadSlot {
            dst: kv,
            slot: k_slot,
        });
        env_vals.push(kv);
        if let Some(rslot) = self.resume_slot {
            let rv = self.fresh_vreg(IrType::Ptr);
            self.emit(IrInst::LoadSlot {
                dst: rv,
                slot: rslot,
            });
            env_vals.push(rv);
        }

        let cont_fid = FuncId(ctx.functions.len() as u32);
        let cont_name = format!("__cps_cont_{}", cont_fid.0);
        ctx.functions.push(IrFunction {
            id: cont_fid,
            name: cont_name.clone(),
            params: Vec::new(),
            param_vregs: Vec::new(),
            return_type: IrType::Int,
            slots: Vec::new(),
            vreg_types: Vec::new(),
            blocks: Vec::new(),
            hints: IrProofHints::default(),
            is_handler_thunk: true,
        });

        let mut cfb = FnBuilder::new(cont_fid, cont_name, IrType::Int, self.module_id, true);
        let env_p = cfb.add_param("__env".to_string(), IrType::Ptr);
        let arg_ty = if val_ir_ty == IrType::Void {
            IrType::Int
        } else {
            val_ir_ty
        };
        let eff_v = cfb.add_param("__eff_val".to_string(), arg_ty);

        let mut idx = 0u32;
        for (lname, _, lty) in &captured_locals {
            let ir_ty = IrType::from_clarity(lty);
            let lv = cfb.fresh_vreg(ir_ty);
            cfb.emit(IrInst::LoadField {
                dst: lv,
                ptr: env_p,
                field_idx: idx,
            });
            idx += 1;
            let slot = cfb.alloc_slot(lname.clone(), ir_ty);
            cfb.emit(IrInst::StoreSlot { slot, val: lv });
            cfb.locals.insert(lname.clone(), (slot, lty.clone()));
        }
        for (cname, _, cmod) in &captured_caps {
            let cv = cfb.fresh_vreg(IrType::Ptr);
            cfb.emit(IrInst::LoadField {
                dst: cv,
                ptr: env_p,
                field_idx: idx,
            });
            idx += 1;
            let slot = cfb.alloc_slot(format!("__cap_{}", cname.to_ascii_lowercase()), IrType::Ptr);
            cfb.emit(IrInst::StoreSlot { slot, val: cv });
            cfb.caps.insert(cname.clone(), (slot, *cmod));
        }
        let k_unpacked = cfb.fresh_vreg(IrType::Ptr);
        cfb.emit(IrInst::LoadField {
            dst: k_unpacked,
            ptr: env_p,
            field_idx: idx,
        });
        idx += 1;
        let inner_k_slot = cfb.alloc_slot("__k".to_string(), IrType::Ptr);
        cfb.emit(IrInst::StoreSlot {
            slot: inner_k_slot,
            val: k_unpacked,
        });
        cfb.k_slot = Some(inner_k_slot);
        if has_resume {
            let r_unpacked = cfb.fresh_vreg(IrType::Ptr);
            cfb.emit(IrInst::LoadField {
                dst: r_unpacked,
                ptr: env_p,
                field_idx: idx,
            });
            let rslot = cfb.alloc_slot("__resume".to_string(), IrType::Ptr);
            cfb.emit(IrInst::StoreSlot {
                slot: rslot,
                val: r_unpacked,
            });
            cfb.resume_slot = Some(rslot);
        }

        cont(&mut cfb, ctx, eff_v)?;
        if !cfb.cur_terminated() {
            cfb.emit_invoke_k(None);
        }
        ctx.functions[cont_fid.0 as usize] = cfb.finish();
        Ok((cont_fid, env_vals))
    }

    fn lower_cps_expr(
        &mut self,
        ctx: &mut ProgramLowerer<'_>,
        expr: &CheckedExpr,
        cont: &dyn Fn(&mut FnBuilder, &mut ProgramLowerer<'_>, VReg) -> Result<(), String>,
    ) -> Result<(), String> {
        if !crate::codegen::expr_needs_cps(ctx.program, expr, &ctx.handled_caps) {
            let v = self.lower_expr(ctx, expr)?;
            return cont(self, ctx, v);
        }
        match &expr.kind {
            CheckedExprKind::CapabilityCall {
                capability,
                module_id,
                method,
                args,
            } if ctx.handled_caps.contains(capability) => {
                let cap_name = capability.clone();
                let mod_id = *module_id;
                let method_name = method.clone();
                let expr_ty = expr.ty.clone();
                self.lower_cps_args(ctx, args, Vec::new(), &|fb, ctx, mut arg_vals| {
                    let (cont_fid, env_vals) =
                        fb.spawn_cps_cont_thunk(ctx, IrType::from_clarity(&expr_ty), cont)?;
                    let next_k = fb.fresh_vreg(IrType::Ptr);
                    fb.emit(IrInst::AllocCap {
                        dst: next_k,
                        methods: vec![(cont_fid, env_vals)],
                    });
                    arg_vals.push(next_k);
                    let (cap_slot, _) = fb.caps.get(&cap_name).cloned().ok_or_else(|| {
                        format!("IR CPS lowering: capability '{}' not in scope", cap_name)
                    })?;
                    let cap_v = fb.fresh_vreg(IrType::Ptr);
                    fb.emit(IrInst::LoadSlot {
                        dst: cap_v,
                        slot: cap_slot,
                    });
                    let method_idx = ctx
                        .cap_methods
                        .get(&(mod_id, cap_name.clone()))
                        .and_then(|m| m.get(&method_name))
                        .copied()
                        .unwrap_or(0);
                    let res = fb.fresh_vreg(IrType::Int);
                    fb.emit(IrInst::CallCap {
                        dst: Some(res),
                        cap: cap_v,
                        method_idx,
                        args: arg_vals,
                    });
                    fb.terminate(IrTerminator::Return(Some(res)));
                    Ok(())
                })
            }
            CheckedExprKind::Call {
                callee: CallTarget::ModuleFunc { module_id, name },
                args,
            } if ctx.cps_func_ids.contains_key(&(*module_id, name.clone())) => {
                let mod_id = *module_id;
                let fname = name.clone();
                let expr_ty = expr.ty.clone();
                self.lower_cps_args(ctx, args, Vec::new(), &|fb, ctx, mut arg_vals| {
                    let (cont_fid, env_vals) =
                        fb.spawn_cps_cont_thunk(ctx, IrType::from_clarity(&expr_ty), cont)?;
                    let next_k = fb.fresh_vreg(IrType::Ptr);
                    fb.emit(IrInst::AllocCap {
                        dst: next_k,
                        methods: vec![(cont_fid, env_vals)],
                    });
                    if let Some(target_fn) = ctx.program.modules[mod_id]
                        .functions
                        .iter()
                        .find(|f| f.name == fname)
                    {
                        for (cap_name, _) in &target_fn.runtime_caps {
                            let (slot, _) = fb.caps.get(cap_name).cloned().ok_or_else(|| {
                                format!(
                                    "IR CPS lowering: missing capability '{}' at call to '{}'",
                                    cap_name, fname
                                )
                            })?;
                            let cv = fb.fresh_vreg(IrType::Ptr);
                            fb.emit(IrInst::LoadSlot { dst: cv, slot });
                            arg_vals.push(cv);
                        }
                    }
                    arg_vals.push(next_k);
                    let cps_fid = ctx.cps_func_ids[&(mod_id, fname.clone())];
                    let res = fb.fresh_vreg(IrType::Int);
                    fb.emit(IrInst::Call {
                        dst: Some(res),
                        func: cps_fid,
                        args: arg_vals,
                    });
                    fb.terminate(IrTerminator::Return(Some(res)));
                    Ok(())
                })
            }
            CheckedExprKind::Binary { op, left, right } => {
                let op = *op;
                let left_ty = left.ty.clone();
                let expr_ty = expr.ty.clone();
                self.lower_cps_expr(ctx, left, &|fb, ctx, lhs_v| {
                    let lhs_tmp = fb.stash_cps_temp(lhs_v, left_ty.clone());
                    fb.lower_cps_expr(ctx, right, &|fb, ctx, rhs| {
                        let lhs = fb.load_cps_temp(&lhs_tmp)?;
                        let dst = if matches!(op, BinaryOp::JoinText)
                            || (matches!(op, BinaryOp::Add)
                                && matches!(left_ty, Type::Text | Type::TemplateLiteral(_)))
                        {
                            let d = fb.fresh_vreg(IrType::Str);
                            fb.emit(IrInst::StrConcat { dst: d, lhs, rhs });
                            d
                        } else {
                            if matches!(op, BinaryOp::Div | BinaryOp::Mod) && left_ty != Type::Decimal {
                                fb.emit(IrInst::AssertNonZero {
                                    val: rhs,
                                    reason: "division by zero".to_string(),
                                });
                            }
                            let ir_op = match op {
                                BinaryOp::Add => IrBinOp::Add,
                                BinaryOp::Sub => IrBinOp::Sub,
                                BinaryOp::Mul => IrBinOp::Mul,
                                BinaryOp::Div => IrBinOp::Div,
                                BinaryOp::Mod => IrBinOp::Mod,
                                BinaryOp::Eq => IrBinOp::Eq,
                                BinaryOp::Neq => IrBinOp::Neq,
                                BinaryOp::Lt => IrBinOp::Lt,
                                BinaryOp::Lte => IrBinOp::Lte,
                                BinaryOp::Gt => IrBinOp::Gt,
                                BinaryOp::Gte => IrBinOp::Gte,
                                BinaryOp::And => IrBinOp::And,
                                BinaryOp::Or => IrBinOp::Or,
                                BinaryOp::JoinText => unreachable!(),
                            };
                            let d = fb.fresh_vreg(IrType::from_clarity(&expr_ty));
                            fb.emit(IrInst::BinOp {
                                dst: d,
                                op: ir_op,
                                lhs,
                                rhs,
                            });
                            d
                        };
                        cont(fb, ctx, dst)
                    })
                })
            }
            CheckedExprKind::Unary { op, expr: inner } => {
                let op = *op;
                let inner_is_decimal = inner.ty == Type::Decimal;
                self.lower_cps_expr(ctx, inner, &|fb, ctx, src| {
                    let (ir_op, ty) = match op {
                        UnaryOp::Neg => (
                            IrUnaryOp::Neg,
                            if inner_is_decimal {
                                IrType::Float
                            } else {
                                IrType::Int
                            },
                        ),
                        UnaryOp::Not => (IrUnaryOp::Not, IrType::Bool),
                    };
                    let dst = fb.fresh_vreg(ty);
                    fb.emit(IrInst::UnaryOp {
                        dst,
                        op: ir_op,
                        src,
                    });
                    cont(fb, ctx, dst)
                })
            }
            CheckedExprKind::IfExpr {
                condition,
                then_expr,
                else_expr,
            } => {
                let res_ty = IrType::from_clarity(&expr.ty);
                self.lower_cps_expr(ctx, condition, &|fb, ctx, cond| {
                    if !crate::codegen::expr_needs_cps(ctx.program, then_expr, &ctx.handled_caps)
                        && !crate::codegen::expr_needs_cps(ctx.program, else_expr, &ctx.handled_caps)
                    {
                        let res_slot = fb.alloc_slot("__cps_if_res".to_string(), res_ty);
                        let then_bb = fb.new_block("cps_ifexpr_then");
                        let else_bb = fb.new_block("cps_ifexpr_else");
                        let merge_bb = fb.new_block("cps_ifexpr_merge");
                        fb.terminate(IrTerminator::Branch {
                            cond,
                            then_bb,
                            else_bb,
                        });
                        fb.switch_to(then_bb);
                        let tv = fb.lower_expr(ctx, then_expr)?;
                        fb.emit(IrInst::StoreSlot {
                            slot: res_slot,
                            val: tv,
                        });
                        fb.terminate(IrTerminator::Jump(merge_bb));
                        fb.switch_to(else_bb);
                        let ev = fb.lower_expr(ctx, else_expr)?;
                        fb.emit(IrInst::StoreSlot {
                            slot: res_slot,
                            val: ev,
                        });
                        fb.terminate(IrTerminator::Jump(merge_bb));
                        fb.switch_to(merge_bb);
                        let dst = fb.fresh_vreg(res_ty);
                        fb.emit(IrInst::LoadSlot {
                            dst,
                            slot: res_slot,
                        });
                        return cont(fb, ctx, dst);
                    }
                    let then_bb = fb.new_block("cps_ifexpr_then");
                    let else_bb = fb.new_block("cps_ifexpr_else");
                    fb.terminate(IrTerminator::Branch {
                        cond,
                        then_bb,
                        else_bb,
                    });
                    let saved = fb.locals.clone();
                    fb.switch_to(then_bb);
                    fb.lower_cps_expr(ctx, then_expr, cont)?;
                    fb.locals = saved;
                    fb.switch_to(else_bb);
                    fb.lower_cps_expr(ctx, else_expr, cont)
                })
            }
            CheckedExprKind::InterpolatedString(parts) => {
                let empty_id = ctx.intern_str("");
                let acc = self.fresh_vreg(IrType::Str);
                self.emit(IrInst::ConstStr {
                    dst: acc,
                    str_id: empty_id,
                });
                let acc_tmp = self.stash_cps_temp(acc, Type::Text);
                self.lower_cps_interp_parts(ctx, parts, false, acc_tmp, cont)
            }
            CheckedExprKind::Call {
                callee:
                    CallTarget::CExtern {
                        library,
                        symbol,
                        param_types,
                        return_type,
                        c_param_types,
                        c_return_type,
                        variadic_fixed,
                    },
                args,
            } => {
                let library = library.clone();
                let symbol = symbol.clone();
                let param_types = param_types.clone();
                let return_type = return_type.clone();
                let variadic_fixed = *variadic_fixed;
                let c_arg_types: Vec<CAbiType> = param_types
                    .iter()
                    .enumerate()
                    .map(|(idx, t)| {
                        let mut cty = c_param_types
                            .get(idx)
                            .cloned()
                            .unwrap_or_else(|| CAbiType::from_clarity(ctx.program, t));
                        if variadic_fixed.is_some_and(|fixed| idx >= fixed)
                            && cty == CAbiType::Bool
                        {
                            cty = CAbiType::Int32;
                        }
                        cty
                    })
                    .collect();
                let c_ret_type = Some(c_return_type.clone());
                self.lower_cps_c_args(
                    ctx,
                    args,
                    &c_arg_types,
                    Vec::new(),
                    &|fb, _ctx, arg_vals| {
                        let arg_types: Vec<IrType> =
                            param_types.iter().map(IrType::from_clarity).collect();
                        let ret_type = IrType::from_clarity(&return_type);
                        let dst = if ret_type == IrType::Void {
                            None
                        } else {
                            Some(fb.fresh_vreg(ret_type))
                        };
                        fb.emit(IrInst::CCall {
                            dst,
                            library: library.clone(),
                            symbol: symbol.clone(),
                            arg_types,
                            ret_type,
                            c_arg_types: c_arg_types.clone(),
                            c_ret_type: c_ret_type.clone(),
                            variadic_fixed,
                            args: arg_vals,
                        });
                        let v = dst.unwrap_or_else(|| fb.emit_void_zero());
                        cont(fb, _ctx, v)
                    },
                )
            }
            CheckedExprKind::Call { callee, args } => {
                let callee = callee.clone();
                let arg_types: Vec<Type> = args.iter().map(|a| a.ty.clone()).collect();
                let expr_ty = expr.ty.clone();
                self.lower_cps_args(ctx, args, Vec::new(), &|fb, ctx, mut arg_vals| {
                    let v = match &callee {
                        CallTarget::Builtin(BuiltinFunc::Print) => {
                            let s = fb.coerce_to_str(arg_vals[0], &arg_types[0]);
                            fb.emit(IrInst::Print { val: s });
                            fb.emit_void_zero()
                        }
                        CallTarget::Builtin(BuiltinFunc::ReadFile) => {
                            let dst = fb.fresh_vreg(IrType::Str);
                            fb.emit(IrInst::FileRead {
                                dst,
                                path: arg_vals[0],
                            });
                            dst
                        }
                        CallTarget::Builtin(BuiltinFunc::WriteFile) => {
                            fb.emit(IrInst::FileWrite {
                                path: arg_vals[0],
                                content: arg_vals[1],
                            });
                            fb.emit_void_zero()
                        }
                        CallTarget::Builtin(BuiltinFunc::ClockMs) => {
                            let dst = fb.fresh_vreg(IrType::Int);
                            fb.emit(IrInst::ClockMs { dst });
                            dst
                        }
                        CallTarget::Builtin(BuiltinFunc::ServeHttpOnce) => {
                            let dst = fb.fresh_vreg(IrType::Int);
                            fb.emit(IrInst::TcpServeHttpOnce {
                                dst,
                                port: arg_vals[0],
                                body: arg_vals[1],
                            });
                            dst
                        }
                        CallTarget::Builtin(BuiltinFunc::CReadI64) => {
                            let dst = fb.fresh_vreg(IrType::Int);
                            fb.emit(IrInst::CMemRead {
                                dst,
                                ptr: arg_vals[0],
                                width: CMemWidth::I64,
                            });
                            dst
                        }
                        CallTarget::Builtin(BuiltinFunc::CReadF64) => {
                            let dst = fb.fresh_vreg(IrType::Float);
                            fb.emit(IrInst::CMemRead {
                                dst,
                                ptr: arg_vals[0],
                                width: CMemWidth::F64,
                            });
                            dst
                        }
                        CallTarget::Builtin(BuiltinFunc::CReadU8) => {
                            let dst = fb.fresh_vreg(IrType::Int);
                            fb.emit(IrInst::CMemRead {
                                dst,
                                ptr: arg_vals[0],
                                width: CMemWidth::U8,
                            });
                            dst
                        }
                        CallTarget::Builtin(BuiltinFunc::CWriteI64) => {
                            fb.emit(IrInst::CMemWrite {
                                ptr: arg_vals[0],
                                val: arg_vals[1],
                                width: CMemWidth::I64,
                            });
                            fb.emit_void_zero()
                        }
                        CallTarget::Builtin(BuiltinFunc::CWriteF64) => {
                            fb.emit(IrInst::CMemWrite {
                                ptr: arg_vals[0],
                                val: arg_vals[1],
                                width: CMemWidth::F64,
                            });
                            fb.emit_void_zero()
                        }
                        CallTarget::Builtin(BuiltinFunc::CWriteU8) => {
                            fb.emit(IrInst::CMemWrite {
                                ptr: arg_vals[0],
                                val: arg_vals[1],
                                width: CMemWidth::U8,
                            });
                            fb.emit_void_zero()
                        }
                        CallTarget::Builtin(BuiltinFunc::CReadCStr) => {
                            let dst = fb.fresh_vreg(IrType::Str);
                            fb.emit(IrInst::CReadCStr {
                                dst,
                                ptr: arg_vals[0],
                            });
                            dst
                        }
                        CallTarget::Builtin(BuiltinFunc::Contains)
                            if matches!(
                                arg_types.first(),
                                Some(Type::Text | Type::TemplateLiteral(_))
                            ) =>
                        {
                            let dst = fb.fresh_vreg(IrType::Bool);
                            fb.emit(IrInst::StrContains {
                                dst,
                                haystack: arg_vals[0],
                                needle: arg_vals[1],
                            });
                            dst
                        }
                        CallTarget::Builtin(BuiltinFunc::ToText) => {
                            fb.coerce_to_str(arg_vals[0], &arg_types[0])
                        }
                        CallTarget::Builtin(BuiltinFunc::JsonEscape) => {
                            let s = fb.coerce_to_str(arg_vals[0], &arg_types[0]);
                            let qid = ctx.intern_str("\"");
                            let q1 = fb.fresh_vreg(IrType::Str);
                            fb.emit(IrInst::ConstStr { dst: q1, str_id: qid });
                            let tmp = fb.fresh_vreg(IrType::Str);
                            fb.emit(IrInst::StrConcat { dst: tmp, lhs: q1, rhs: s });
                            let q2 = fb.fresh_vreg(IrType::Str);
                            fb.emit(IrInst::ConstStr { dst: q2, str_id: qid });
                            let dst = fb.fresh_vreg(IrType::Str);
                            fb.emit(IrInst::StrConcat { dst, lhs: tmp, rhs: q2 });
                            dst
                        }
                        CallTarget::Builtin(BuiltinFunc::SqlEscape) => {
                            let s = fb.coerce_to_str(arg_vals[0], &arg_types[0]);
                            let qid = ctx.intern_str("'");
                            let q1 = fb.fresh_vreg(IrType::Str);
                            fb.emit(IrInst::ConstStr { dst: q1, str_id: qid });
                            let tmp = fb.fresh_vreg(IrType::Str);
                            fb.emit(IrInst::StrConcat { dst: tmp, lhs: q1, rhs: s });
                            let q2 = fb.fresh_vreg(IrType::Str);
                            fb.emit(IrInst::ConstStr { dst: q2, str_id: qid });
                            let dst = fb.fresh_vreg(IrType::Str);
                            fb.emit(IrInst::StrConcat { dst, lhs: tmp, rhs: q2 });
                            dst
                        }
                        CallTarget::CExtern { .. } => {
                            unreachable!("handled before generic CPS arg lowering")
                        }
                        CallTarget::ModuleFunc { module_id, name } => {
                            if let Some(canonical) = &ctx.program.modules[*module_id].node_builtin {
                                let arg_kinds: Vec<HostValKind> = args
                                    .iter()
                                    .map(|a| HostValKind::from_clarity(&a.ty))
                                    .collect();
                                let ret_kind = HostValKind::from_clarity(&expr_ty);
                                let ret_ty = IrType::from_clarity(&expr_ty);
                                let dst = if ret_ty == IrType::Void {
                                    None
                                } else {
                                    Some(fb.fresh_vreg(ret_ty))
                                };
                                fb.emit(IrInst::HostStdCall {
                                    dst,
                                    module: canonical.clone(),
                                    func: name.clone(),
                                    arg_kinds,
                                    ret_kind,
                                    args: arg_vals,
                                });
                                let v = dst.unwrap_or_else(|| fb.emit_void_zero());
                                return cont(fb, ctx, v);
                            }
                            let fid = *ctx
                                .func_ids
                                .get(&(*module_id, name.clone()))
                                .ok_or_else(|| format!("IR lowering: unknown function '{}'", name))?;
                            if let Some(target_fn) = ctx.program.modules[*module_id]
                                .functions
                                .iter()
                                .find(|f| f.name == *name)
                            {
                                for (cap_name, _) in &target_fn.runtime_caps {
                                    let (slot, _) = fb.caps.get(cap_name).cloned().ok_or_else(|| {
                                        format!("IR lowering: missing cap '{}'", cap_name)
                                    })?;
                                    let cv = fb.fresh_vreg(IrType::Ptr);
                                    fb.emit(IrInst::LoadSlot { dst: cv, slot });
                                    arg_vals.push(cv);
                                }
                            }
                            let ret_ty = IrType::from_clarity(&expr_ty);
                            let dst = if ret_ty == IrType::Void {
                                None
                            } else {
                                Some(fb.fresh_vreg(ret_ty))
                            };
                            fb.emit(IrInst::Call {
                                dst,
                                func: fid,
                                args: arg_vals,
                            });
                            dst.unwrap_or_else(|| fb.emit_void_zero())
                        }
                        _ => return Err("IR CPS lowering: unsupported call target".to_string()),
                    };
                    cont(fb, ctx, v)
                })
            }
            CheckedExprKind::Handle { bindings, body, .. } => {
                let v = self.lower_handle_expr(ctx, bindings, body, &expr.ty)?;
                cont(self, ctx, v)
            }
            _ => {
                let v = self.lower_expr(ctx, expr)?;
                cont(self, ctx, v)
            }
        }
    }

    fn lower_cps_c_args(
        &mut self,
        ctx: &mut ProgramLowerer<'_>,
        args: &[CheckedExpr],
        c_types: &[CAbiType],
        acc_tmps: Vec<String>,
        cont: &dyn Fn(&mut FnBuilder, &mut ProgramLowerer<'_>, Vec<VReg>) -> Result<(), String>,
    ) -> Result<(), String> {
        if args.is_empty() {
            let mut vals = Vec::with_capacity(acc_tmps.len());
            for tmp in &acc_tmps {
                vals.push(self.load_cps_temp(tmp)?);
            }
            return cont(self, ctx, vals);
        }
        if let Some(CAbiType::Callback {
            params: cb_params,
            ret: cb_ret,
        }) = c_types.first()
        {
            let v = self.lower_c_callback_arg(ctx, &args[0], cb_params, cb_ret)?;
            let tmp = self.stash_cps_temp(v, Type::Unknown);
            let mut next = acc_tmps;
            next.push(tmp);
            return self.lower_cps_c_args(ctx, &args[1..], &c_types[1..], next, cont);
        }
        let arg_ty = args[0].ty.clone();
        self.lower_cps_expr(ctx, &args[0], &|fb, ctx, v| {
            let tmp = fb.stash_cps_temp(v, arg_ty.clone());
            let mut next = acc_tmps.clone();
            next.push(tmp);
            fb.lower_cps_c_args(ctx, &args[1..], &c_types[1..], next, cont)
        })
    }

    fn lower_cps_args(
        &mut self,
        ctx: &mut ProgramLowerer<'_>,
        args: &[CheckedExpr],
        acc_tmps: Vec<String>,
        cont: &dyn Fn(&mut FnBuilder, &mut ProgramLowerer<'_>, Vec<VReg>) -> Result<(), String>,
    ) -> Result<(), String> {
        if args.is_empty() {
            let mut vals = Vec::with_capacity(acc_tmps.len());
            for tmp in &acc_tmps {
                vals.push(self.load_cps_temp(tmp)?);
            }
            return cont(self, ctx, vals);
        }
        let arg_ty = args[0].ty.clone();
        self.lower_cps_expr(ctx, &args[0], &|fb, ctx, v| {
            let tmp = fb.stash_cps_temp(v, arg_ty.clone());
            let mut next = acc_tmps.clone();
            next.push(tmp);
            fb.lower_cps_args(ctx, &args[1..], next, cont)
        })
    }

    fn lower_cps_interp_parts(
        &mut self,
        ctx: &mut ProgramLowerer<'_>,
        parts: &[CheckedStringPart],
        has_any: bool,
        acc_tmp: String,
        cont: &dyn Fn(&mut FnBuilder, &mut ProgramLowerer<'_>, VReg) -> Result<(), String>,
    ) -> Result<(), String> {
        if parts.is_empty() {
            let acc = self.load_cps_temp(&acc_tmp)?;
            return cont(self, ctx, acc);
        }
        match &parts[0] {
            CheckedStringPart::Literal(s) => {
                if s.is_empty() {
                    return self.lower_cps_interp_parts(ctx, &parts[1..], has_any, acc_tmp, cont);
                }
                let sid = ctx.intern_str(s);
                let piece = self.fresh_vreg(IrType::Str);
                self.emit(IrInst::ConstStr {
                    dst: piece,
                    str_id: sid,
                });
                let next_val = if !has_any {
                    piece
                } else {
                    let acc = self.load_cps_temp(&acc_tmp)?;
                    let d = self.fresh_vreg(IrType::Str);
                    self.emit(IrInst::StrConcat {
                        dst: d,
                        lhs: acc,
                        rhs: piece,
                    });
                    d
                };
                let next_tmp = self.stash_cps_temp(next_val, Type::Text);
                self.lower_cps_interp_parts(ctx, &parts[1..], true, next_tmp, cont)
            }
            CheckedStringPart::Expr(e) => {
                let ety = e.ty.clone();
                self.lower_cps_expr(ctx, e, &|fb, ctx, v| {
                    let piece = fb.coerce_to_str(v, &ety);
                    let next_val = if !has_any {
                        piece
                    } else {
                        let acc = fb.load_cps_temp(&acc_tmp)?;
                        let d = fb.fresh_vreg(IrType::Str);
                        fb.emit(IrInst::StrConcat {
                            dst: d,
                            lhs: acc,
                            rhs: piece,
                        });
                        d
                    };
                    let next_tmp = fb.stash_cps_temp(next_val, Type::Text);
                    fb.lower_cps_interp_parts(ctx, &parts[1..], true, next_tmp, cont)
                })
            }
        }
    }

    fn coerce_to_str(&mut self, val: VReg, ty: &Type) -> VReg {
        match ty {
            Type::Text | Type::TemplateLiteral(_) => val,
            Type::Flag => {
                let dst = self.fresh_vreg(IrType::Str);
                self.emit(IrInst::BoolToStr { dst, val });
                dst
            }
            Type::Decimal => {
                let dst = self.fresh_vreg(IrType::Str);
                self.emit(IrInst::FloatToStr { dst, val });
                dst
            }
            _ => {
                let dst = self.fresh_vreg(IrType::Str);
                self.emit(IrInst::IntToStr { dst, val });
                dst
            }
        }
    }

    fn emit_void_zero(&mut self) -> VReg {
        let z = self.fresh_vreg(IrType::Void);
        self.emit(IrInst::ConstInt { dst: z, value: 0 });
        z
    }
}

fn extract_proof_hints(program: &CheckedProgram, func: &CheckedFunction) -> IrProofHints {
    let mut state = crate::formal::contracts::SymState::new();
    for ((pname, pty), pref) in func.params.iter().zip(&func.param_refinements) {
        let sym = crate::formal::contracts::make_symbolic_param(program, pname, pty, &mut state);
        state.env.insert(pname.clone(), sym.clone());
        if let Some(refinement) = pref {
            let saved = state.env.clone();
            state.env.insert(refinement.binder.clone(), sym.clone());
            state.env.insert("value".to_string(), sym.clone());
            state.env.insert("self".to_string(), sym.clone());
            if let Some(f) = crate::formal::contracts::eval_formula(program, &refinement.predicate, &mut state) {
                state.assume(f);
            }
            state.env = saved;
        }
    }
    for req in &func.requires {
        if let Some(f) = crate::formal::contracts::eval_formula(program, &req.expr, &mut state) {
            state.assume(f);
        }
    }
    // Also add non-negativity for every List parameter's length.
    let mut vars = state.vars;
    for (pname, pty) in &func.params {
        if matches!(pty, Type::List(_)) {
            vars.insert(pname.clone(), VarSort::Array);
            state.path.push(Formula::Gte(
                Term::Len(Box::new(Term::Var(pname.clone()))),
                Term::IntConst(0),
            ));
        }
    }
    IrProofHints {
        vars,
        preconditions: state.path,
        is_pure: func.is_pure,
    }
}

fn to_snake(s: &str) -> String {
    let mut out = String::new();
    for (i, ch) in s.chars().enumerate() {
        if ch.is_ascii_uppercase() {
            if i > 0 {
                out.push('_');
            }
            out.push(ch.to_ascii_lowercase());
        } else {
            out.push(ch);
        }
    }
    out
}

/// Renders an `IrProgram` into human-readable textual Clarity SSA IR (for `--emit-ir`).
pub fn format_ir(program: &IrProgram) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "; Clarity SSA IR for '{}'", program.project_name);
    if !program.strings.is_empty() {
        let _ = writeln!(out, "; Strings ({}):", program.strings.len());
        for (i, s) in program.strings.iter().enumerate() {
            let _ = writeln!(out, "  @str{} = {:?}", i, s);
        }
    }
    for f in &program.functions {
        let params: Vec<String> = f
            .params
            .iter()
            .zip(&f.param_vregs)
            .map(|((n, t), v)| format!("%{} /* {} */: {}", v.0, n, t.as_str()))
            .collect();
        let entry_tag = if program.entry == Some(f.id) {
            " [entry]"
        } else {
            ""
        };
        let _ = writeln!(
            out,
            "\nfn @{}({}) -> {}{} {{",
            f.name,
            params.join(", "),
            f.return_type.as_str(),
            entry_tag
        );
        for (i, (sname, sty)) in f.slots.iter().enumerate() {
            let _ = writeln!(out, "  slot ${} ({}: {})", i, sname, sty.as_str());
        }
        for bb in &f.blocks {
            let _ = writeln!(out, "{}:", bb.label);
            for inst in &bb.insts {
                let _ = writeln!(out, "    {}", format_inst(inst));
            }
            let _ = writeln!(out, "    {}", format_term(&bb.term));
        }
        let _ = writeln!(out, "}}");
    }
    out
}

fn format_inst(inst: &IrInst) -> String {
    match inst {
        IrInst::ConstInt { dst, value } => format!("%{} = const.i64 {}", dst.0, value),
        IrInst::ConstFloat { dst, bits } => {
            format!("%{} = const.f64 {}", dst.0, f64::from_bits(*bits))
        }
        IrInst::ConstBool { dst, value } => format!("%{} = const.bool {}", dst.0, value),
        IrInst::ConstStr { dst, str_id } => format!("%{} = const.str @str{}", dst.0, str_id),
        IrInst::Copy { dst, src } => format!("%{} = copy %{}", dst.0, src.0),
        IrInst::BitcastFloatToInt { dst, src } => {
            format!("%{} = bitcast.f64_to_i64 %{}", dst.0, src.0)
        }
        IrInst::BitcastIntToFloat { dst, src } => {
            format!("%{} = bitcast.i64_to_f64 %{}", dst.0, src.0)
        }
        IrInst::Select {
            dst,
            cond,
            then_val,
            else_val,
        } => format!(
            "%{} = select %{}, %{}, %{}",
            dst.0, cond.0, then_val.0, else_val.0
        ),
        IrInst::LoadSlot { dst, slot } => format!("%{} = load ${}", dst.0, slot.0),
        IrInst::StoreSlot { slot, val } => format!("store ${}, %{}", slot.0, val.0),
        IrInst::BinOp { dst, op, lhs, rhs } => {
            format!("%{} = {} %{}, %{}", dst.0, op.as_str(), lhs.0, rhs.0)
        }
        IrInst::UnaryOp { dst, op, src } => format!("%{} = {} %{}", dst.0, op.as_str(), src.0),
        IrInst::Clamp {
            dst,
            val,
            low,
            high,
        } => format!("%{} = clamp %{}, %{}, %{}", dst.0, val.0, low.0, high.0),
        IrInst::PercentRound {
            dst,
            val,
            rate,
            subtract,
        } => format!(
            "%{} = percent_{} %{}, %{}",
            dst.0,
            if *subtract { "minus" } else { "plus" },
            val.0,
            rate.0
        ),
        IrInst::AssertNonZero { val, reason } => format!("assert.nonzero %{} {:?}", val.0, reason),
        IrInst::AssertInBounds { list, idx, reason } => {
            format!("assert.bounds %{}[%{}] {:?}", list.0, idx.0, reason)
        }
        IrInst::IntToStr { dst, val } => format!("%{} = int_to_str %{}", dst.0, val.0),
        IrInst::FloatToStr { dst, val } => format!("%{} = float_to_str %{}", dst.0, val.0),
        IrInst::BoolToStr { dst, val } => format!("%{} = bool_to_str %{}", dst.0, val.0),
        IrInst::StrConcat { dst, lhs, rhs } => format!("%{} = str_concat %{}, %{}", dst.0, lhs.0, rhs.0),
        IrInst::StrContains {
            dst,
            haystack,
            needle,
        } => format!("%{} = str_contains %{}, %{}", dst.0, haystack.0, needle.0),
        IrInst::Print { val } => format!("print %{}", val.0),
        IrInst::FileRead { dst, path } => format!("%{} = file.read %{}", dst.0, path.0),
        IrInst::FileWrite { path, content } => {
            format!("file.write %{}, %{}", path.0, content.0)
        }
        IrInst::ClockMs { dst } => format!("%{} = clock.ms", dst.0),
        IrInst::TcpServeHttpOnce { dst, port, body } => {
            format!("%{} = tcp.serve_http_once %{}, %{}", dst.0, port.0, body.0)
        }
        IrInst::AllocRecord { dst, fields } => {
            let fs: Vec<String> = fields.iter().map(|v| format!("%{}", v.0)).collect();
            format!("%{} = alloc.record [{}]", dst.0, fs.join(", "))
        }
        IrInst::LoadField {
            dst,
            ptr,
            field_idx,
        } => format!("%{} = load.field %{}[{}]", dst.0, ptr.0, field_idx),
        IrInst::ListNew { dst, elems } => {
            let es: Vec<String> = elems.iter().map(|v| format!("%{}", v.0)).collect();
            format!("%{} = list.new [{}]", dst.0, es.join(", "))
        }
        IrInst::ListLen { dst, list } => format!("%{} = list.len %{}", dst.0, list.0),
        IrInst::ListAppend { list, val } => format!("list.append %{}, %{}", list.0, val.0),
        IrInst::ListGetOrDefault {
            dst,
            list,
            idx,
            default,
        } => format!(
            "%{} = list.get_or_default %{}[%{}] else %{}",
            dst.0, list.0, idx.0, default.0
        ),
        IrInst::ListGet { dst, list, idx } => {
            format!("%{} = list.get %{}[%{}]", dst.0, list.0, idx.0)
        }
        IrInst::ListSet { list, idx, val } => {
            format!("list.set %{}[%{}] = %{}", list.0, idx.0, val.0)
        }
        IrInst::ListTake { dst, list, count } => {
            format!("%{} = list.take %{}, %{}", dst.0, list.0, count.0)
        }
        IrInst::ListSum {
            dst,
            list,
            is_float,
            associative,
        } => format!(
            "%{} = list.sum.{}{} %{}",
            dst.0,
            if *is_float { "f64" } else { "i64" },
            if *associative { ".fast" } else { "" },
            list.0
        ),
        IrInst::ListDot {
            dst,
            lhs,
            rhs,
            len,
            is_float,
            associative,
        } => format!(
            "%{} = list.dot.{}{} %{}, %{}, len=%{}",
            dst.0,
            if *is_float { "f64" } else { "i64" },
            if *associative { ".fast" } else { "" },
            lhs.0,
            rhs.0,
            len.0
        ),
        IrInst::ListWeightedSum { dst, terms, len } => {
            let ts: Vec<String> = terms
                .iter()
                .map(|(v, w)| format!("{}*%{}", w, v.0))
                .collect();
            format!(
                "%{} = list.weighted_sum [{}], len=%{}",
                dst.0,
                ts.join(", "),
                len.0
            )
        }
        IrInst::MatMulSum {
            dst,
            a,
            b,
            rows,
            inner,
            cols,
        } => format!(
            "%{} = matmul.sum %{}, %{} ({}x{}x{})",
            dst.0, a.0, b.0, rows.0, inner.0, cols.0
        ),
        IrInst::SimdFloatBatch {
            dst,
            chains,
            steps,
            inputs,
            num_regs,
            init_ops,
            body_ops,
            result_reg,
        } => {
            let ins: Vec<String> = inputs.iter().map(|v| format!("%{}", v.0)).collect();
            format!(
                "%{} = simd_float.batch chains=%{}, steps=%{}, inputs=[{}], regs={}, init={}, body={}, out=r{}",
                dst.0,
                chains.0,
                steps.0,
                ins.join(", "),
                num_regs,
                init_ops.len(),
                body_ops.len(),
                result_reg
            )
        }
        IrInst::CoupledModSum {
            dst,
            modulus,
            steps,
            lanes,
        } => {
            let ls: Vec<String> = lanes
                .iter()
                .map(|l| {
                    format!(
                        "(init=%{}, a={}, b={}, other={:?}, w={})",
                        l.init.0, l.mul, l.add, l.other, l.acc_weight
                    )
                })
                .collect();
            format!(
                "%{} = coupled_mod.sum m={}, steps=%{}, lanes=[{}]",
                dst.0,
                modulus,
                steps.0,
                ls.join(", ")
            )
        }
        IrInst::MapNew { dst, key_is_str } => format!(
            "%{} = map.new.{}",
            dst.0,
            if *key_is_str { "str" } else { "word" }
        ),
        IrInst::MapSet {
            map,
            key,
            val,
            key_is_str,
        } => format!(
            "map.set.{} %{}[%{}] = %{}",
            if *key_is_str { "str" } else { "word" },
            map.0,
            key.0,
            val.0
        ),
        IrInst::MapGetOrDefault {
            dst,
            map,
            key,
            default,
            key_is_str,
        } => format!(
            "%{} = map.get_or_default.{} %{}[%{}] else %{}",
            dst.0,
            if *key_is_str { "str" } else { "word" },
            map.0,
            key.0,
            default.0
        ),
        IrInst::MapHas {
            dst,
            map,
            key,
            key_is_str,
        } => format!(
            "%{} = map.has.{} %{}[%{}]",
            dst.0,
            if *key_is_str { "str" } else { "word" },
            map.0,
            key.0
        ),
        IrInst::MapRemove {
            map,
            key,
            key_is_str,
        } => format!(
            "map.remove.{} %{}[%{}]",
            if *key_is_str { "str" } else { "word" },
            map.0,
            key.0
        ),
        IrInst::MapLen { dst, map } => format!("%{} = map.len %{}", dst.0, map.0),
        IrInst::ModLinearSum {
            dst,
            init,
            mul,
            add,
            modulus,
            steps,
        } => format!(
            "%{} = mod_linear.sum init=%{}, a={}, b={}, m={}, steps=%{}",
            dst.0, init.0, mul, add, modulus, steps.0
        ),
        IrInst::AllocCap { dst, methods } => {
            let ms: Vec<String> = methods
                .iter()
                .map(|(fid, env)| {
                    let es: Vec<String> = env.iter().map(|v| format!("%{}", v.0)).collect();
                    format!("fn#{}[{}]", fid.0, es.join(", "))
                })
                .collect();
            format!("%{} = alloc.cap {{{}}}", dst.0, ms.join(", "))
        }
        IrInst::Call { dst, func, args } => {
            let a: Vec<String> = args.iter().map(|v| format!("%{}", v.0)).collect();
            if let Some(d) = dst {
                format!("%{} = call fn#{}({})", d.0, func.0, a.join(", "))
            } else {
                format!("call fn#{}({})", func.0, a.join(", "))
            }
        }
        IrInst::CallCap {
            dst,
            cap,
            method_idx,
            args,
        } => {
            let a: Vec<String> = args.iter().map(|v| format!("%{}", v.0)).collect();
            if let Some(d) = dst {
                format!("%{} = call.cap %{}[{}]({})", d.0, cap.0, method_idx, a.join(", "))
            } else {
                format!("call.cap %{}[{}]({})", cap.0, method_idx, a.join(", "))
            }
        }
        IrInst::CCall {
            dst,
            library,
            symbol,
            args,
            ..
        } => {
            let a: Vec<String> = args.iter().map(|v| format!("%{}", v.0)).collect();
            if let Some(d) = dst {
                format!("%{} = ccall \"{}::{}\"({})", d.0, library, symbol, a.join(", "))
            } else {
                format!("ccall \"{}::{}\"({})", library, symbol, a.join(", "))
            }
        }
        IrInst::CCallbackPtr { dst, func, .. } => {
            format!("%{} = ccallback fn#{}", dst.0, func.0)
        }
        IrInst::CMemRead { dst, ptr, width } => {
            format!("%{} = cmem.read.{:?} %{}", dst.0, width, ptr.0)
        }
        IrInst::CMemWrite { ptr, val, width } => {
            format!("cmem.write.{:?} %{}, %{}", width, ptr.0, val.0)
        }
        IrInst::CReadCStr { dst, ptr } => {
            format!("%{} = cmem.read_cstr %{}", dst.0, ptr.0)
        }
        IrInst::HostStdCall {
            dst,
            module,
            func,
            args,
            ..
        } => {
            let a: Vec<String> = args.iter().map(|v| format!("%{}", v.0)).collect();
            if let Some(d) = dst {
                format!("%{} = hoststd \"{}::{}\"({})", d.0, module, func, a.join(", "))
            } else {
                format!("hoststd \"{}::{}\"({})", module, func, a.join(", "))
            }
        }
        IrInst::Nop => "nop".to_string(),
    }
}

fn format_term(term: &IrTerminator) -> String {
    match term {
        IrTerminator::Jump(bb) => format!("jmp bb{}", bb.0),
        IrTerminator::Branch {
            cond,
            then_bb,
            else_bb,
        } => format!("br %{}, bb{}, bb{}", cond.0, then_bb.0, else_bb.0),
        IrTerminator::Return(Some(v)) => format!("ret %{}", v.0),
        IrTerminator::Return(None) => "ret".to_string(),
        IrTerminator::Trap(msg) => format!("trap {:?}", msg),
    }
}

/// Collects all `FuncId`s referenced inside `AllocCap` across a program (useful for Wasm function tables).
pub fn collect_indirect_func_ids(program: &IrProgram) -> Vec<FuncId> {
    let mut set = BTreeSet::new();
    for f in &program.functions {
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let IrInst::AllocCap { methods, .. } = inst {
                    for (fid, _) in methods {
                        set.insert(*fid);
                    }
                }
            }
        }
    }
    set.into_iter().collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::Target;

    #[test]
    fn lowers_arithmetic_loops_lists_and_capabilities_to_ssa_ir() {
        let src = r#"
public capability Audit {
    function tag(msg: Text) returns Text
}

pure function safeDiv(a: Integer, b: Integer) returns Integer
    require b != 0
{
    return a / b
}

function main() {
    let prefix = "OK"
    provide {
        Audit: {
            function tag(msg: Text) returns Text {
                return "[{prefix}:{msg}]"
            }
        }
    } {
        let q = safeDiv(20, 4)
        let tagged = Audit.tag("go")
        print("{tagged} q={q}")
    }
}
"#;
        let (_, prog) = crate::compile_source("ir_test.clarity", src, &[Target::Rust])
            .expect("should compile");
        let ir = lower_program(&prog).expect("should lower to IR");
        assert!(ir.entry.is_some());
        let text = format_ir(&ir);
        assert!(text.contains("assert.nonzero"));
        assert!(text.contains("alloc.cap"));
        assert!(text.contains("call.cap"));
    }

    #[test]
    fn lowers_formal_verification_example_to_ssa_ir() {
        let path = std::path::Path::new("examples/formal-verification");
        let (_, prog) = crate::compile_path(path, &[Target::Rust])
            .expect("formal-verification example should compile");
        let ir = lower_program(&prog).expect("formal-verification example should lower to IR");
        assert!(ir.entry.is_some());
        assert!(ir.functions.iter().any(|f| f.name == "main"));
        assert!(ir.functions.iter().any(|f| f.name.contains("applyDiscount")));
        assert!(ir.functions.iter().any(|f| f.name.contains("clampPercent")));
        assert!(ir.functions.iter().any(|f| f.name.contains("formatReceipt")));
    }
}
