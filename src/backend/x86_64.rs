//! Direct x86-64 encoding for the Clarity register ABI and Linux syscalls.

use std::collections::BTreeMap;

use crate::ir::{
    BlockId, CAbiType, CMemWidth, FuncId, HostValKind, IrBinOp, IrFunction, IrInst, IrProgram,
    IrTerminator, IrType, IrUnaryOp, SysVEightbyte, VReg, c_struct_layout, resolve_c_arg_types,
    resolve_c_ret_type,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CImport {
    pub library: String,
    pub symbol: String,
}

#[derive(Debug, Clone)]
pub struct GotFixup {
    pub code_offset: usize,
    pub import_idx: usize,
}

#[derive(Debug, Clone)]
pub struct CodeFixup {
    pub code_offset: usize,
    pub target_code_offset: usize,
}

#[derive(Debug, Clone)]
pub struct RodataFixup {
    pub code_offset: usize,
    pub rodata_offset: usize,
}

#[derive(Debug, Clone, Default)]
pub struct NativeCodegenStats {
    pub functions: usize,
    pub instructions: usize,
    pub code_bytes: usize,
    pub rodata_bytes: usize,
}

#[derive(Debug, Clone)]
pub struct CompiledX86_64 {
    pub code: Vec<u8>,
    pub rodata: Vec<u8>,
    pub entry_offset: usize,
    pub func_offsets: BTreeMap<String, usize>,
    pub code_fixups: Vec<CodeFixup>,
    pub rodata_fixups: Vec<RodataFixup>,
    pub c_imports: Vec<CImport>,
    pub got_fixups: Vec<GotFixup>,
    pub has_c_callbacks: bool,
    pub cb_state_fixups: Vec<usize>,
    pub stats: NativeCodegenStats,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Label {
    Function(FuncId),
    Block(FuncId, bool, BlockId),
    Local(usize),
    Alloc,
    Collect,
    ReadFile,
    WriteFile,
    WriteAll,
    Clock,
    Serve,
    PrintStr,
    PrintInt,
    PrintFloat,
    IntToStr,
    BoolToStr,
    Concat,
    StrEq,
    StrContains,
    Percent,
    ListNew,
    ListAppend,
    FloatToStr,
    ListSum(usize),
    ListDot(usize),
    Map(bool),
    MapGetWord,
    MapSetWord,
    Dispatch,
    PoolSize,
    MatrixProduct,
    Prefix,
    ListTake,
    StrToCstr,
    CstrToStr,
    CallbackTrampoline(usize),
    HostEnsure,
    HostWriteRaw,
    HostReadRaw,
    HostWriteScalar,
    HostReadScalar,
    HostWriteStr,
    HostReadStr,
    HostEncodeVal,
    HostDecodeVal,
    HostCall,
    HostTrap,
    Trap,
}
use Label::*;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
enum Reg {
    Rax,
    Rcx,
    Rdx,
    Rbx,
    Rsp,
    Rbp,
    Rsi,
    Rdi,
    R8,
    R9,
    R10,
    R11 = 11,
    R12 = 12,
    R13,
    R14 = 14,
    R15 = 15,
}
use Reg::*;

const BELOW: u8 = 2;
const ABOVE_EQUAL: u8 = 3;
const EQUAL: u8 = 4;
const NOT_EQUAL: u8 = 5;
const ABOVE: u8 = 7;
const PARITY: u8 = 10;
const SIGN: u8 = 8;
const NOT_SIGN: u8 = 9;
const LESS: u8 = 12;
const GREATER_EQUAL: u8 = 13;
const LESS_EQUAL: u8 = 14;
const GREATER: u8 = 15;

fn operands(inst: &IrInst, mut visit: impl FnMut(&VReg)) {
    use IrInst::*;
    match inst {
        ConstInt { .. }
        | ConstFloat { .. }
        | ConstBool { .. }
        | ConstStr { .. }
        | LoadSlot { .. }
        | CCallbackPtr { .. }
        | Nop => {}
        Copy { src, .. }
        | BitcastFloatToInt { src, .. }
        | BitcastIntToFloat { src, .. }
        | UnaryOp { src, .. }
        | CMemRead { ptr: src, .. }
        | CReadCStr { ptr: src, .. } => visit(src),
        CMemWrite { ptr, val, .. } => {
            visit(ptr);
            visit(val);
        }
        Select {
            cond,
            then_val,
            else_val,
            ..
        } => {
            visit(cond);
            visit(then_val);
            visit(else_val);
        }
        StoreSlot { val, .. }
        | AssertNonZero { val, .. }
        | IntToStr { val, .. }
        | FloatToStr { val, .. }
        | BoolToStr { val, .. }
        | Print { val }
        | FileRead { path: val, .. } => visit(val),
        ClockMs { .. } => {}
        BinOp { lhs, rhs, .. }
        | StrConcat { lhs, rhs, .. }
        | StrContains {
            haystack: lhs,
            needle: rhs,
            ..
        }
        | FileWrite {
            path: lhs,
            content: rhs,
        }
        | TcpServeHttpOnce {
            port: lhs,
            body: rhs,
            ..
        } => {
            visit(lhs);
            visit(rhs);
        }
        Clamp { val, low, high, .. } => {
            visit(val);
            visit(low);
            visit(high);
        }
        PercentRound { val, rate, .. } => {
            visit(val);
            visit(rate);
        }
        LoadField { ptr, .. } => visit(ptr),
        ListLen { list, .. } | ListSum { list, .. } | MapLen { map: list, .. } => visit(list),
        MapNew { .. } => {}
        ModLinearSum { init, steps, .. } => {
            visit(init);
            visit(steps);
        }
        AssertInBounds { list, idx, .. }
        | ListAppend { list, val: idx }
        | ListGet { list, idx, .. }
        | ListTake {
            list, count: idx, ..
        }
        | MapHas {
            map: list,
            key: idx,
            ..
        }
        | MapRemove {
            map: list,
            key: idx,
            ..
        } => {
            visit(list);
            visit(idx);
        }
        ListGetOrDefault {
            list, idx, default, ..
        }
        | ListSet {
            list,
            idx,
            val: default,
        }
        | ListDot {
            lhs: list,
            rhs: idx,
            len: default,
            ..
        }
        | MapSet {
            map: list,
            key: idx,
            val: default,
            ..
        }
        | MapGetOrDefault {
            map: list,
            key: idx,
            default,
            ..
        } => {
            visit(list);
            visit(idx);
            visit(default);
        }
        ListWeightedSum { terms, len, .. } => {
            for (list, _) in terms {
                visit(list);
            }
            visit(len);
        }
        MatMulSum {
            a,
            b,
            rows,
            inner,
            cols,
            ..
        } => {
            visit(a);
            visit(b);
            visit(rows);
            visit(inner);
            visit(cols);
        }
        SimdFloatBatch {
            chains,
            steps,
            inputs,
            ..
        } => {
            visit(chains);
            visit(steps);
            inputs.iter().for_each(visit);
        }
        CoupledModSum { steps, lanes, .. } => {
            visit(steps);
            for lane in lanes {
                visit(&lane.init);
            }
        }
        AllocRecord { fields: args, .. }
        | ListNew { elems: args, .. }
        | Call { args, .. }
        | CCall { args, .. }
        | HostStdCall { args, .. } => args.iter().for_each(visit),
        CallCap { cap, args, .. } => {
            visit(cap);
            args.iter().for_each(visit);
        }
        AllocCap { methods, .. } => {
            for (_, captures) in methods {
                captures.iter().for_each(&mut visit);
            }
        }
    }
}

const ARGUMENTS: [Reg; 6] = [Rdi, Rsi, Rdx, Rcx, R8, R9];
const PRESERVED: [Reg; 3] = [Rbx, R14, R15];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Home {
    Register(Reg),
    Xmm(u8),
    Stack(i32),
    Constant(i64),
}

#[derive(Default)]
struct Layout {
    homes: Vec<Home>,
    saved: Vec<Reg>,
    saved_xmm: Vec<u8>,
    float_consts: Vec<(u8, u64)>,
    uses: Vec<usize>,
    spills: usize,
    arena_rewind: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum NativeTarget {
    LinuxX86_64,
    Aarch64,
    Pe64,
}

#[derive(Default)]
pub(super) struct RuntimeNeeds {
    pub functions: std::collections::BTreeSet<FuncId>,
    pub strings: std::collections::BTreeSet<u32>,
    pub list_sum: [bool; 3],
    list_dot: [bool; 3],
    pub maps: [bool; 2],
    pub alloc: bool,
    pub copy: bool,
    pub trap: bool,
    pub print_str: bool,
    pub print_int: bool,
    pub print_float: bool,
    mod_simd: bool,
    pool: bool,
    ordered: bool,
    pub coupled: bool,
    pub int_to_str: bool,
    pub float_string: bool,
    pub bool_to_str: bool,
    pub str_eq: bool,
    pub str_contains: bool,
    pub concat: bool,
    pub percent: bool,
    pub list_new: bool,
    pub list_append: bool,
    pub list_get: bool,
    pub list_take: bool,
    pub file_read: bool,
    pub file_write: bool,
    pub clock: bool,
    pub serve_http: bool,
    pub c_ffi: bool,
    pub c_ffi_str: bool,
    pub c_callbacks: bool,
    pub host_std: bool,
}

pub(super) fn use_counts(f: &IrFunction) -> Vec<usize> {
    let mut uses = vec![0; f.vreg_types.len()];
    for b in &f.blocks {
        for inst in &b.insts {
            operands(inst, |v| uses[v.0 as usize] += 1);
        }
        if let IrTerminator::Branch { cond: v, .. } | IrTerminator::Return(Some(v)) = b.term {
            uses[v.0 as usize] += 1;
        }
    }
    uses
}

fn validate_function(f: &IrFunction) -> Result<(), String> {
    if f.blocks.is_empty() || f.params.len() != f.param_vregs.len() {
        return Err(format!("invalid body or parameters for {}", f.name));
    }
    let valid = |v: VReg| (v.0 as usize) < f.vreg_types.len();
    if f.param_vregs.iter().any(|&v| !valid(v)) {
        return Err("unknown parameter".into());
    }
    for b in &f.blocks {
        for inst in &b.insts {
            let mut bad = inst.dst().is_some_and(|v| !valid(v));
            operands(inst, |&v| bad |= !valid(v));
            if bad {
                return Err("unknown operand".into());
            }
            if let IrInst::StoreSlot { slot, .. } | IrInst::LoadSlot { slot, .. } = inst
                && slot.0 as usize >= f.slots.len()
            {
                return Err("unknown slot".into());
            }
        }
        if let IrTerminator::Branch { cond: v, .. } | IrTerminator::Return(Some(v)) = b.term
            && !valid(v)
        {
            return Err("unknown operand".into());
        }
    }
    Ok(())
}

impl RuntimeNeeds {
    pub fn used_by(program: &IrProgram, target: NativeTarget) -> Result<Self, String> {
        use IrInst::*;
        let mut h = Self::default();
        let functions: BTreeMap<_, _> = program.functions.iter().map(|f| (f.id, f)).collect();
        if functions.len() != program.functions.len() {
            return Err("duplicate function id".into());
        }
        let mut pending = vec![program.entry.ok_or("missing entry function")?];
        while let Some(id) = pending.pop() {
            if !h.functions.insert(id) {
                continue;
            }
            let f = functions
                .get(&id)
                .ok_or_else(|| format!("unknown function {id:?}"))?;
            validate_function(f)?;
            let uses = use_counts(f);
            for b in &f.blocks {
                h.trap |= matches!(b.term, IrTerminator::Trap(_));
                let mut code = b.insts.as_slice();
                while let Some((inst, rest)) = code.split_first() {
                    if target != NativeTarget::Pe64 && fused_print_float(code, &uses).is_some() {
                        h.print_float = true;
                        code = &code[2..];
                        continue;
                    }
                    if fused_print_int(code, &uses).is_some() {
                        h.print_int = true;
                        code = &code[2..];
                        continue;
                    }
                    code = rest;
                    if let CoupledModSum { modulus, lanes, .. } = inst {
                        h.coupled |= coupled_safe(*modulus, lanes);
                    }
                    h.ordered |= matches!(inst, MatMulSum { .. } | SimdFloatBatch { .. });
                    h.pool |= matches!(
                        inst,
                        ModLinearSum { .. }
                            | MatMulSum { .. }
                            | SimdFloatBatch { .. }
                            | CoupledModSum { .. }
                            | ListWeightedSum { .. }
                            | ListSum {
                                is_float: false,
                                ..
                            }
                            | ListSum {
                                associative: true,
                                ..
                            }
                            | ListDot {
                                is_float: false,
                                ..
                            }
                            | ListDot {
                                associative: true,
                                ..
                            }
                    );
                    match inst {
                        Call { func, .. } => pending.push(*func),
                        AllocCap { methods, .. } => {
                            h.alloc = true;
                            pending.extend(methods.iter().map(|m| m.0));
                        }
                        ConstStr { dst, str_id } if uses[dst.0 as usize] != 0 => {
                            h.strings.insert(*str_id);
                        }
                        AllocRecord { .. } => h.alloc = true,
                        AssertNonZero { .. } | AssertInBounds { .. } => h.trap = true,
                        BinOp { lhs, .. } if f.vreg_types[lhs.0 as usize] == IrType::Str => {
                            h.str_eq = true
                        }
                        Print { .. } => h.print_str = true,
                        IntToStr { .. } => h.int_to_str = true,
                        ModLinearSum { modulus, .. } if *modulus <= SIMD_LIMIT => h.mod_simd = true,
                        FloatToStr { .. } => h.float_string = true,
                        BoolToStr { .. } => h.bool_to_str = true,
                        StrConcat { .. } => h.concat = true,
                        StrContains { .. } => h.str_contains = true,
                        PercentRound { .. } => h.percent = true,
                        MapNew { key_is_str, .. }
                        | MapSet { key_is_str, .. }
                        | MapGetOrDefault { key_is_str, .. }
                        | MapHas { key_is_str, .. }
                        | MapRemove { key_is_str, .. } => {
                            h.maps[*key_is_str as usize] = true;
                            h.alloc = true;
                        }
                        ListNew { .. } => h.list_new = true,
                        ListAppend { .. } => h.list_append = true,
                        ListGetOrDefault { .. } => h.list_get = true,
                        ListTake { .. } => h.list_take = true,
                        ListSum {
                            is_float,
                            associative,
                            ..
                        } => h.list_sum[reduction_mode(*is_float, *associative)] = true,
                        ListWeightedSum { .. } => h.list_sum[0] = true,
                        ListDot {
                            is_float,
                            associative,
                            ..
                        } => h.list_dot[reduction_mode(*is_float, *associative)] = true,
                        FileRead { .. } => h.file_read = true,
                        FileWrite { .. } => h.file_write = true,
                        ClockMs { .. } => h.clock = true,
                        TcpServeHttpOnce { .. } => h.serve_http = true,
                        CCall {
                            arg_types,
                            ret_type,
                            c_arg_types,
                            c_ret_type,
                            ..
                        } => {
                            h.c_ffi = true;
                            let resolved_args = resolve_c_arg_types(arg_types, c_arg_types);
                            let resolved_ret = resolve_c_ret_type(*ret_type, c_ret_type.as_ref());
                            if resolved_ret.contains_str()
                                || resolved_args.iter().any(CAbiType::contains_str)
                            {
                                h.c_ffi_str = true;
                            }
                            if resolved_ret.contains_struct()
                                || resolved_args.iter().any(CAbiType::contains_struct)
                            {
                                h.alloc = true;
                            }
                        }
                        CCallbackPtr {
                            func,
                            param_types,
                            ret_type,
                            ..
                        } => {
                            pending.push(*func);
                            h.c_callbacks = true;
                            h.alloc = true;
                            if ret_type.contains_str()
                                || param_types.iter().any(CAbiType::contains_str)
                            {
                                h.c_ffi_str = true;
                            }
                        }
                        CReadCStr { .. } => {
                            h.c_ffi_str = true;
                            h.alloc = true;
                        }
                        HostStdCall { .. } => {
                            h.host_std = true;
                        }
                        _ => {}
                    }
                }
            }
        }
        match target {
            NativeTarget::Pe64 => {
                // PE formats floats using IntToStr for whole/fractional digits.
                h.int_to_str |= h.float_string;
            }
            NativeTarget::Aarch64 => h.alloc |= h.file_write, // NUL-terminated path copy
            NativeTarget::LinuxX86_64 => {}
        }
        h.int_to_str |= h.serve_http;
        h.concat |= h.serve_http;
        h.list_new |= h.list_take || h.host_std;
        h.copy = h.concat
            || h.list_append
            || h.list_take
            || h.file_read
            || h.file_write
            || h.int_to_str
            || h.float_string
            || h.c_ffi_str
            || h.host_std;
        h.alloc |= h.int_to_str
            || h.float_string
            || h.concat
            || h.list_new
            || h.list_append
            || h.file_read
            || h.c_ffi_str
            || h.host_std;
        Ok(h)
    }
}

pub(super) fn loop_weight(label: &str, in_loop: bool) -> usize {
    if !in_loop {
        1
    } else if label.starts_with("cyc_") || label.starts_with("fcyc_") {
        10
    } else {
        100
    }
}
fn uses_avx(f: &IrFunction) -> bool {
    f.blocks.iter().zip(loop_blocks(f)).any(|(b, in_loop)| {
        in_loop
            && b.insts.iter().any(|i| match i {
                IrInst::Select { dst, .. } | IrInst::BinOp { dst, .. } => {
                    f.vreg_types[dst.0 as usize] == IrType::Float
                }
                _ => false,
            })
    })
}

// If-conversion emits the comparison before computing both arms. Schedule
// the flag producers last, before allocation, so their inputs stay live.
pub(super) fn schedule_selects(f: &IrFunction) -> std::borrow::Cow<'_, IrFunction> {
    use IrInst::*;
    let mut result = std::borrow::Cow::Borrowed(f);
    for (bi, block) in f.blocks.iter().enumerate() {
        let code = &block.insts;
        for (end, inst) in code.iter().enumerate() {
            let Select { cond, .. } = *inst else { continue };
            let Some(cmp) = code[..end].iter().rposition(|i| {
                !matches!(
                    i,
                    ConstInt { .. }
                        | ConstFloat { .. }
                        | ConstBool { .. }
                        | LoadSlot { .. }
                        | Copy { .. }
                        | UnaryOp { .. }
                        | BinOp {
                            op: IrBinOp::Add | IrBinOp::Sub | IrBinOp::Mul | IrBinOp::Div,
                            ..
                        }
                )
            }) else {
                continue;
            };
            let BinOp { dst, op, lhs, rhs } = code[cmp] else {
                continue;
            };
            if cmp + 1 == end
                || dst != cond
                || condition(op).is_none()
                || f.vreg_types[lhs.0 as usize] == IrType::Str
            {
                continue;
            }
            let remainder = code[..cmp]
                .iter()
                .rposition(|i| !matches!(i, ConstInt { .. }))
                .filter(
                    |&j| matches!(code[j],BinOp{dst,op:IrBinOp::Mod,..} if dst==lhs || dst==rhs),
                );
            let rem_dst = remainder.and_then(|j| code[j].dst());
            let mut used = false;
            for arm in &code[cmp + 1..end] {
                operands(arm, |v| used |= *v == cond || Some(*v) == rem_dst);
            }
            if used {
                continue;
            }
            let insts = &mut result.to_mut().blocks[bi].insts;
            insts[cmp..end].rotate_left(1);
            if let Some(j) = remainder {
                insts[j..end - 1].rotate_left(1);
            }
        }
    }
    result
}

pub(super) fn fused_comparison(
    f: &IrFunction,
    block: &crate::ir::IrBlock,
    index: usize,
    uses: &[usize],
) -> bool {
    let IrInst::BinOp { dst, op, lhs, .. } = block.insts[index] else {
        return false;
    };
    if uses[dst.0 as usize] != 1
        || condition(op).is_none()
        || f.vreg_types[lhs.0 as usize] == IrType::Str
    {
        return false;
    }
    match block.insts.get(index + 1) {
        Some(IrInst::Select { cond, .. }) => *cond == dst,
        None => matches!(block.term,IrTerminator::Branch{cond,..} if cond==dst),
        _ => false,
    }
}

pub(super) fn fused_print_float(insts: &[IrInst], uses: &[usize]) -> Option<VReg> {
    match insts {
        [
            IrInst::FloatToStr { dst, val },
            IrInst::Print { val: p },
            ..,
        ] if dst == p && uses[dst.0 as usize] == 1 => Some(*val),
        _ => None,
    }
}

pub(super) fn fused_print_int(insts: &[IrInst], uses: &[usize]) -> Option<VReg> {
    match insts {
        [IrInst::IntToStr { dst, val }, IrInst::Print { val: p }, ..]
            if dst == p && uses[dst.0 as usize] == 1 =>
        {
            Some(*val)
        }
        _ => None,
    }
}

pub(super) fn parity_test(
    insts: &[IrInst],
    uses: &[usize],
    constant: impl Fn(VReg, i64) -> bool,
) -> Option<VReg> {
    use IrInst::*;
    let [
        BinOp {
            dst,
            op: IrBinOp::Mod,
            lhs,
            rhs,
        },
        rest @ ..,
    ] = insts
    else {
        return None;
    };
    if !constant(*rhs, 2) || uses[dst.0 as usize] != 1 {
        return None;
    }
    let next = rest.iter().find(|i| !matches!(i, ConstInt { .. }))?;
    let BinOp {
        op: IrBinOp::Eq | IrBinOp::Neq,
        lhs: a,
        rhs: b,
        ..
    } = next
    else {
        return None;
    };
    ((a == dst && constant(*b, 0)) || (b == dst && constant(*a, 0))).then_some(*lhs)
}

/// Identifies `Div(x, 2)` VRegs whose value is only observed inside the even arm
/// of a `Select` guarded by `x % 2 == 0` (or `!= 0` for the else arm).
/// For all 64-bit even signed integers (including `i64::MIN`), truncating `x / 2`
/// is identical to arithmetic right shift `x >> 1`.
pub(super) fn even_half_div_vregs(
    block: &crate::ir::IrBlock,
    f: &IrFunction,
    uses: &[usize],
    constant: impl Fn(VReg, i64) -> bool,
) -> std::collections::HashSet<VReg> {
    use IrInst::*;
    let mut result = std::collections::HashSet::new();
    let insts = &block.insts;
    let mut def_idx: BTreeMap<VReg, usize> = BTreeMap::new();
    for (idx, inst) in insts.iter().enumerate() {
        if let Some(dst) = inst.dst() {
            def_idx.insert(dst, idx);
        }
    }
    let slot_of = |v: VReg| -> Option<(crate::ir::SlotId, usize)> {
        let &idx = def_idx.get(&v)?;
        if let LoadSlot { slot, .. } = insts[idx] {
            Some((slot, idx))
        } else {
            None
        }
    };
    let same_val = |a: VReg, b: VReg, limit: usize| -> bool {
        if a == b {
            return true;
        }
        let (Some((sa, ia)), Some((sb, ib))) = (slot_of(a), slot_of(b)) else {
            return false;
        };
        if sa != sb {
            return false;
        }
        let lo = ia.min(ib);
        let hi = ia.max(ib).min(limit);
        !insts[lo..hi]
            .iter()
            .any(|i| matches!(*i, StoreSlot { slot, .. } if slot == sa))
    };

    for (s, inst) in insts.iter().enumerate() {
        let Select {
            cond,
            then_val,
            else_val,
            ..
        } = *inst
        else {
            continue;
        };
        if s < 2 || uses[cond.0 as usize] != 1 {
            continue;
        }
        let BinOp {
            dst: cmp_dst,
            op: cmp_op @ (IrBinOp::Eq | IrBinOp::Neq),
            ..
        } = insts[s - 1]
        else {
            continue;
        };
        if cmp_dst != cond {
            continue;
        }
        let Some(p) = insts[..s - 1]
            .iter()
            .rposition(|i| !matches!(i, ConstInt { .. }))
        else {
            continue;
        };
        let Some(tested) = parity_test(&insts[p..s], uses, &constant) else {
            continue;
        };
        let even_arm = if cmp_op == IrBinOp::Eq {
            then_val
        } else {
            else_val
        };
        let mut stack = vec![even_arm];
        while let Some(v) = stack.pop() {
            if uses[v.0 as usize] != 1 {
                continue;
            }
            let Some(&k) = def_idx.get(&v) else {
                continue;
            };
            if k >= p {
                continue;
            }
            match insts[k] {
                BinOp {
                    dst,
                    op: IrBinOp::Div,
                    lhs,
                    rhs,
                } if f.vreg_types[lhs.0 as usize] == IrType::Int
                    && constant(rhs, 2)
                    && same_val(lhs, tested, p) =>
                {
                    result.insert(dst);
                }
                BinOp {
                    op: IrBinOp::Add | IrBinOp::Sub | IrBinOp::Mul,
                    lhs,
                    rhs,
                    ..
                } => {
                    stack.push(lhs);
                    stack.push(rhs);
                }
                Copy { src, .. } | UnaryOp { src, .. } => stack.push(src),
                _ => {}
            }
        }
    }
    result
}

fn fused_mul_add(
    f: &IrFunction,
    insts: &[IrInst],
    homes: &[Home],
    uses: &[usize],
) -> Option<(VReg, VReg, u8, i32)> {
    use IrInst::*;
    let [
        BinOp {
            dst: m,
            op: IrBinOp::Mul,
            lhs: ml,
            rhs: mr,
        },
        BinOp {
            dst: out_v,
            op: add_op @ (IrBinOp::Add | IrBinOp::Sub),
            lhs: al,
            rhs: ar,
        },
        ..,
    ] = *insts
    else {
        return None;
    };
    if uses[m.0 as usize] != 1 || f.vreg_types[ml.0 as usize] != IrType::Int {
        return None;
    }
    let (x, c) = match (homes[ml.0 as usize], homes[mr.0 as usize]) {
        (_, Home::Constant(c @ (2 | 3 | 5 | 9))) => (ml, c),
        (Home::Constant(c @ (2 | 3 | 5 | 9)), _) => (mr, c),
        _ => return None,
    };
    let disp = if al == m {
        if let Home::Constant(k) = homes[ar.0 as usize] {
            let signed = if add_op == IrBinOp::Sub {
                k.checked_neg()?
            } else {
                k
            };
            i32::try_from(signed).ok()?
        } else {
            return None;
        }
    } else if add_op == IrBinOp::Add && ar == m {
        if let Home::Constant(k) = homes[al.0 as usize] {
            i32::try_from(k).ok()?
        } else {
            return None;
        }
    } else {
        return None;
    };
    Some((out_v, x, (c - 1).trailing_zeros() as u8, disp))
}

fn condition(op: IrBinOp) -> Option<u8> {
    use IrBinOp::*;
    Some(match op {
        Eq => EQUAL,
        Neq => NOT_EQUAL,
        Lt => LESS,
        Lte => LESS_EQUAL,
        Gt => GREATER,
        Gte => GREATER_EQUAL,
        _ => return None,
    })
}

fn calls_runtime(i: &IrInst, f: &IrFunction) -> bool {
    use IrInst::*;
    match i {
        BinOp { lhs, op, .. } => {
            matches!(op, IrBinOp::Eq | IrBinOp::Neq)
                && f.vreg_types.get(lhs.0 as usize) == Some(&IrType::Str)
        }
        Call { .. }
        | CallCap { .. }
        | CCall { .. }
        | HostStdCall { .. }
        | PercentRound { .. }
        | IntToStr { .. }
        | BoolToStr { .. }
        | StrConcat { .. }
        | StrContains { .. }
        | Print { .. }
        | FileRead { .. }
        | FileWrite { .. }
        | ClockMs { .. }
        | TcpServeHttpOnce { .. }
        | AllocRecord { .. }
        | ListNew { .. }
        | ListAppend { .. }
        | FloatToStr { .. }
        | ListSum { .. }
        | ListDot { .. }
        | ListWeightedSum { .. }
        | MatMulSum { .. }
        | SimdFloatBatch { .. }
        | CoupledModSum { .. }
        | MapNew { .. }
        | MapSet { .. }
        | MapGetOrDefault { .. }
        | MapHas { .. }
        | MapRemove { .. }
        | MapLen { .. }
        | ModLinearSum { .. }
        | ListTake { .. }
        | AllocCap { .. } => true,
        _ => false,
    }
}

#[derive(Default, Clone, Copy)]
pub(super) struct ArenaBlock {
    pub member: bool,
    pub save: bool,
    pub restore: bool,
    // If only one arm leaves the iteration, select the saved watermark
    // with the same condition as the branch.
    pub restore_if: Option<bool>,
}

pub(super) fn arena_blocks(f: &IrFunction, uses: &[usize]) -> Vec<ArenaBlock> {
    use IrInst::*;
    use std::collections::BTreeSet;
    let pointer = |v: VReg| matches!(f.vreg_types[v.0 as usize], IrType::Str | IrType::Ptr);
    let mut result = vec![ArenaBlock::default(); f.blocks.len()];
    let indices: BTreeMap<_, _> = f
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id, i))
        .collect();
    let mut preds = vec![vec![]; f.blocks.len()];
    let mut latches = BTreeMap::<usize, Vec<usize>>::new();
    for (i, b) in f.blocks.iter().enumerate() {
        let mut edge = |id| {
            let j = indices[&id];
            preds[j].push(i);
            if j <= i {
                latches.entry(j).or_default().push(i);
            }
        };
        match b.term {
            IrTerminator::Jump(t) => edge(t),
            IrTerminator::Branch {
                then_bb, else_bb, ..
            } => {
                edge(then_bb);
                edge(else_bb);
            }
            _ => {}
        }
    }
    let mut claimed = BTreeSet::new();
    for (head, mut stack) in latches.into_iter().rev() {
        let mut region = BTreeSet::from([head]);
        while let Some(i) = stack.pop() {
            if region.insert(i) {
                stack.extend(&preds[i]);
            }
        }
        // Reverse traversal must stop at the header on every entry path.
        if (head != 0 && region.contains(&0)) || !region.is_disjoint(&claimed) {
            continue;
        }
        let mut local = BTreeSet::new();
        let mut slots = BTreeSet::new();
        let mut allocates = false;
        let mut safe = true;
        for &idx in &region {
            let b = &f.blocks[idx];
            for (i, inst) in b.insts.iter().enumerate() {
                if let Some(v) = inst.dst()
                    && pointer(v)
                {
                    local.insert(v);
                }
                match *inst {
                    IntToStr { .. } if fused_print_int(&b.insts[i..], uses).is_some() => {}
                    FloatToStr { .. } if fused_print_float(&b.insts[i..], uses).is_some() => {}
                    IntToStr { .. }
                    | FloatToStr { .. }
                    | StrConcat { .. }
                    | AllocRecord { .. }
                    | ListNew { .. } => allocates = true,
                    StoreSlot { slot, val } if pointer(val) => {
                        slots.insert(slot);
                    }
                    ListSet { val, .. } if pointer(val) => safe = false,
                    ListAppend { .. }
                    | MapSet { .. }
                    | Call { .. }
                    | CallCap { .. }
                    | CCall { .. }
                    | CCallbackPtr { .. }
                    | CMemWrite { .. }
                    | CReadCStr { .. }
                    | HostStdCall { .. }
                    | AllocCap { .. } => safe = false,
                    _ => {}
                }
            }
        }
        if !safe || !allocates {
            continue;
        }
        for (i, b) in f.blocks.iter().enumerate() {
            if let IrTerminator::Return(Some(v)) = b.term
                && local.contains(&v)
            {
                safe = false;
            }
            if region.contains(&i) {
                continue;
            }
            for inst in &b.insts {
                operands(inst, |v| safe &= !local.contains(v));
                if let LoadSlot { slot, .. } = inst
                    && slots.contains(slot)
                {
                    safe = false;
                }
            }
        }
        // A read reachable from the header before the first overwrite
        // would carry the previous iteration's allocation around the loop.
        for &slot in &slots {
            let mut work = vec![head];
            let mut visited = BTreeSet::new();
            while let Some(i) = work.pop() {
                if !region.contains(&i) || !visited.insert(i) {
                    continue;
                }
                let b = &f.blocks[i];
                let first = b.insts.iter().find(
                    |inst| matches!(inst,LoadSlot{slot:s,..}|StoreSlot{slot:s,..} if *s==slot),
                );
                if let Some(inst) = first {
                    safe &= matches!(inst, StoreSlot { .. });
                    continue;
                }
                match b.term {
                    IrTerminator::Jump(t) => work.push(indices[&t]),
                    IrTerminator::Branch {
                        then_bb, else_bb, ..
                    } => work.extend([indices[&then_bb], indices[&else_bb]]),
                    _ => {}
                }
            }
        }
        if !safe {
            continue;
        }
        claimed.extend(region.iter().copied());
        result[head].save = true;
        let exits = |id| indices[&id] == head || !region.contains(&indices[&id]);
        for &i in &region {
            let (yes, no) = match f.blocks[i].term {
                IrTerminator::Jump(id) => (exits(id), exits(id)),
                IrTerminator::Branch {
                    then_bb, else_bb, ..
                } => (exits(then_bb), exits(else_bb)),
                _ => (true, true),
            };
            result[i].member = true;
            result[i].restore = yes && no;
            result[i].restore_if = (yes != no).then_some(yes);
        }
    }
    result
}

fn reclaimable(f: &IrFunction, uses: &[usize]) -> bool {
    use IrInst::*;
    let scalar = |ty| {
        matches!(
            ty,
            IrType::Int | IrType::Float | IrType::Bool | IrType::Void
        )
    };
    if !scalar(f.return_type) {
        return false;
    }
    let mut allocates = false;
    let mut local = std::collections::BTreeSet::new();
    let mut local_slots = std::collections::BTreeSet::new();
    let instructions = || f.blocks.iter().flat_map(|b| &b.insts);
    for block in &f.blocks {
        for (index, inst) in block.insts.iter().enumerate() {
            if fused_print_int(&block.insts[index..], uses).is_some()
                || fused_print_float(&block.insts[index..], uses).is_some()
            {
                continue;
            }
            match inst {
                ListNew { dst, .. } | ListTake { dst, .. } => {
                    local.insert(*dst);
                    allocates = true;
                }
                AllocRecord { .. }
                | IntToStr { .. }
                | FloatToStr { .. }
                | StrConcat { .. }
                | FileRead { .. }
                | AllocCap { .. }
                | MapNew { .. }
                | MapSet { .. } => allocates = true,
                CallCap { .. }
                | CCall { .. }
                | CCallbackPtr { .. }
                | CMemWrite { .. }
                | CReadCStr { .. }
                | HostStdCall { .. } => return false,
                Call { args, .. } if args.iter().any(|a| !scalar(f.vreg_types[a.0 as usize])) => {
                    return false;
                }
                _ => {}
            }
        }
    }
    if !allocates {
        return false;
    }
    // A slot is local only if every possible writer stores a fresh list.
    for i in instructions() {
        if let StoreSlot { slot, val } = i
            && local.contains(val)
        {
            local_slots.insert(*slot);
        }
    }
    for i in instructions() {
        if let StoreSlot { slot, val } = i
            && !local.contains(val)
        {
            local_slots.remove(slot);
        }
    }
    for i in instructions() {
        if let LoadSlot { slot, dst } = i
            && local_slots.contains(slot)
        {
            local.insert(*dst);
        }
    }
    !instructions().any(|i| {
        matches!(i,ListAppend{list,..}|ListSet{list,..} if !local.contains(list))
            || matches!(i, MapSet { .. })
    })
}

#[derive(Default, Clone)]
struct Lifetime {
    first: usize,
    last: usize,
    weight: usize,
    block: Option<BlockId>,
    global: bool,
}
impl Lifetime {
    fn touch(&mut self, block: BlockId, pos: usize, weight: usize) {
        if self.block.is_none() {
            self.first = pos;
            self.block = Some(block);
        }
        self.global |= self.block != Some(block);
        self.last = pos;
        self.weight += weight;
    }
}

// Only cache deterministic integer computations with multiple recursive
// calls on the same path. No access to ambient state or captured pointers.
fn branching_recursion(f: &IrFunction) -> bool {
    use IrInst::*;
    if !(1..=3).contains(&f.params.len())
        || f.params.iter().any(|(_, ty)| *ty != IrType::Int)
        || f.return_type != IrType::Int
    {
        return false;
    }
    let mut branching = false;
    for block in &f.blocks {
        let mut calls = 0;
        for i in &block.insts {
            match i {
                Call { func, args, .. } if *func == f.id && args.len() == f.params.len() => {
                    calls += 1
                }
                ConstInt { .. }
                | ConstBool { .. }
                | Copy { .. }
                | LoadSlot { .. }
                | StoreSlot { .. }
                | UnaryOp { .. }
                | Clamp { .. }
                | Nop
                | AssertNonZero { .. } => {}
                BinOp { .. } if !calls_runtime(i, f) => {}
                _ => return false,
            }
        }
        branching |= calls > 1;
    }
    branching
}

// Keep rotated arms, latch and exit contiguous. Prefer an empty fallthrough arm.
pub(super) fn emission_order(f: &IrFunction) -> Vec<usize> {
    let mut order: Vec<_> = (0..f.blocks.len()).collect();
    for (latch, block) in f.blocks.iter().enumerate() {
        let IrTerminator::Branch {
            then_bb, else_bb, ..
        } = block.term
        else {
            continue;
        };
        let Some(head) = f.blocks[..latch].iter().position(|b| b.id == then_bb) else {
            continue;
        };
        let IrTerminator::Branch {
            then_bb: yes,
            else_bb: no,
            ..
        } = f.blocks[head].term
        else {
            continue;
        };
        let mut arms: Vec<_> = (head + 1..latch)
            .filter(|&i| {
                let b = &f.blocks[i];
                (b.id == yes || b.id == no) && b.term == IrTerminator::Jump(block.id)
            })
            .collect();
        if arms.is_empty() {
            continue;
        }
        arms.sort_by_key(|&i| !f.blocks[i].insts.is_empty());
        if f.blocks[arms[0]].insts.is_empty() {
            arms.truncate(1);
        } else if arms.len() != 2 {
            continue;
        }
        let Some(exit) = f.blocks.iter().position(|b| b.id == else_bb) else {
            continue;
        };
        if exit <= head || arms.contains(&exit) || exit == latch {
            continue;
        }
        arms.extend([latch, exit]);
        order.retain(|i| !arms.contains(i));
        let at = order.iter().position(|&i| i == head).unwrap() + 1;
        order.splice(at..at, arms);
    }
    order
}

pub(super) fn back_edges(f: &IrFunction, order: &[usize]) -> Vec<(usize, usize)> {
    let positions: std::collections::HashMap<_, _> = order
        .iter()
        .enumerate()
        .map(|(i, &b)| (f.blocks[b].id, i))
        .collect();
    let mut edges = Vec::new();
    for (i, &b) in order.iter().enumerate() {
        let mut edge = |target| {
            if let Some(&j) = positions.get(&target)
                && j <= i
            {
                edges.push((j, i));
            }
        };
        match f.blocks[b].term {
            IrTerminator::Jump(t) => edge(t),
            IrTerminator::Branch {
                then_bb, else_bb, ..
            } => {
                edge(then_bb);
                edge(else_bb);
            }
            _ => {}
        }
    }
    edges
}

pub(super) fn loop_blocks(f: &IrFunction) -> Vec<bool> {
    let mut loops = vec![false; f.blocks.len()];
    for (head, latch) in back_edges(f, &(0..f.blocks.len()).collect::<Vec<_>>()) {
        loops[head..=latch].fill(true);
    }
    loops
}

/// Sound flow-insensitive interval fixed point over 64-bit signed integers.
/// Returns `true` for each `VReg` proved to stay in `[0, i64::MAX]` without
/// wrapping on every dynamic execution path.
pub(super) fn non_negative_vregs(f: &IrFunction) -> Vec<bool> {
    const MIN: i128 = i64::MIN as i128;
    const MAX: i128 = i64::MAX as i128;
    const TOP: Option<(i128, i128)> = Some((MIN, MAX));

    fn join(a: Option<(i128, i128)>, b: Option<(i128, i128)>) -> Option<(i128, i128)> {
        match (a, b) {
            (None, x) | (x, None) => x,
            (Some((a0, a1)), Some((b0, b1))) => Some((a0.min(b0), a1.max(b1))),
        }
    }

    let n = f.vreg_types.len();
    let ns = f.slots.len();
    let mut slot_range: Vec<Option<(i128, i128)>> = vec![TOP; ns];

    // Only slots definitely stored before any load in entry start at Bottom;
    // any other slot starts at TOP so uninitialized or partial-init slots stay sound.
    if let Some(entry) = f.blocks.first() {
        let mut seen_load = vec![false; ns];
        let mut init_in_entry = vec![false; ns];
        for inst in &entry.insts {
            match *inst {
                IrInst::LoadSlot { slot, .. } => {
                    if !init_in_entry[slot.0 as usize] {
                        seen_load[slot.0 as usize] = true;
                    }
                }
                IrInst::StoreSlot { slot, .. } => {
                    if !seen_load[slot.0 as usize] {
                        init_in_entry[slot.0 as usize] = true;
                    }
                }
                _ => {}
            }
        }
        for s in 0..ns {
            if init_in_entry[s] && f.slots[s].1 == IrType::Int {
                slot_range[s] = None;
            }
        }
    }

    let mut vreg_range: Vec<Option<(i128, i128)>> = vec![None; n];
    for &pv in &f.param_vregs {
        if let Some(r) = vreg_range.get_mut(pv.0 as usize) {
            *r = TOP;
        }
    }

    let mut converged = false;
    for iter in 0..16 {
        let prev_slots = slot_range.clone();
        let prev_vregs = vreg_range.clone();
        for blk in &f.blocks {
            for inst in &blk.insts {
                match *inst {
                    IrInst::ConstInt { dst, value } => {
                        vreg_range[dst.0 as usize] = Some((value as i128, value as i128));
                    }
                    IrInst::ConstBool { dst, value } => {
                        let v = value as i128;
                        vreg_range[dst.0 as usize] = Some((v, v));
                    }
                    IrInst::Copy { dst, src } => {
                        if f.vreg_types[dst.0 as usize] == IrType::Int {
                            vreg_range[dst.0 as usize] = vreg_range[src.0 as usize];
                        } else {
                            vreg_range[dst.0 as usize] = TOP;
                        }
                    }
                    IrInst::LoadSlot { dst, slot } => {
                        if f.vreg_types[dst.0 as usize] == IrType::Int {
                            vreg_range[dst.0 as usize] = slot_range[slot.0 as usize];
                        } else {
                            vreg_range[dst.0 as usize] = TOP;
                        }
                    }
                    IrInst::StoreSlot { slot, val } => {
                        if f.slots[slot.0 as usize].1 == IrType::Int {
                            if let Some(vr) = vreg_range[val.0 as usize] {
                                slot_range[slot.0 as usize] =
                                    join(slot_range[slot.0 as usize], Some(vr));
                            }
                        }
                    }
                    IrInst::ListLen { dst, .. } => {
                        vreg_range[dst.0 as usize] = Some((0, MAX));
                    }
                    IrInst::Select {
                        dst,
                        then_val,
                        else_val,
                        ..
                    } => {
                        if f.vreg_types[dst.0 as usize] == IrType::Int {
                            if let (Some(a), Some(b)) = (
                                vreg_range[then_val.0 as usize],
                                vreg_range[else_val.0 as usize],
                            ) {
                                vreg_range[dst.0 as usize] = join(Some(a), Some(b));
                            }
                        } else {
                            vreg_range[dst.0 as usize] = TOP;
                        }
                    }
                    IrInst::Clamp { dst, low, high, .. } => {
                        if f.vreg_types[dst.0 as usize] == IrType::Int {
                            if let (Some((l0, l1)), Some((h0, h1))) =
                                (vreg_range[low.0 as usize], vreg_range[high.0 as usize])
                            {
                                vreg_range[dst.0 as usize] = Some((l0.min(h0), l1.max(h1)));
                            }
                        } else {
                            vreg_range[dst.0 as usize] = TOP;
                        }
                    }
                    IrInst::BinOp { dst, op, lhs, rhs } => {
                        if f.vreg_types[dst.0 as usize] != IrType::Int
                            || f.vreg_types[lhs.0 as usize] != IrType::Int
                            || f.vreg_types[rhs.0 as usize] != IrType::Int
                        {
                            vreg_range[dst.0 as usize] = TOP;
                            continue;
                        }
                        let (Some((a0, a1)), Some((b0, b1))) =
                            (vreg_range[lhs.0 as usize], vreg_range[rhs.0 as usize])
                        else {
                            continue;
                        };
                        let res = match op {
                            IrBinOp::Add => {
                                let lo = a0 + b0;
                                let hi = a1 + b1;
                                if (MIN..=MAX).contains(&lo) && (MIN..=MAX).contains(&hi) {
                                    Some((lo, hi))
                                } else {
                                    TOP
                                }
                            }
                            IrBinOp::Sub => {
                                let lo = a0 - b1;
                                let hi = a1 - b0;
                                if (MIN..=MAX).contains(&lo) && (MIN..=MAX).contains(&hi) {
                                    Some((lo, hi))
                                } else {
                                    TOP
                                }
                            }
                            IrBinOp::Mul => {
                                let ps = [a0 * b0, a0 * b1, a1 * b0, a1 * b1];
                                let lo = *ps.iter().min().unwrap();
                                let hi = *ps.iter().max().unwrap();
                                if (MIN..=MAX).contains(&lo) && (MIN..=MAX).contains(&hi) {
                                    Some((lo, hi))
                                } else {
                                    TOP
                                }
                            }
                            IrBinOp::Div if b0 == b1 && b0 > 0 => Some((a0 / b0, a1 / b0)),
                            IrBinOp::Mod if b0 == b1 && b0 > 0 => {
                                if a0 >= 0 {
                                    Some((0, a1.min(b0 - 1)))
                                } else {
                                    Some((-(b0 - 1), b0 - 1))
                                }
                            }
                            _ => TOP,
                        };
                        vreg_range[dst.0 as usize] = res;
                    }
                    _ => {
                        if let Some(dst) = inst.dst() {
                            vreg_range[dst.0 as usize] = TOP;
                        }
                    }
                }
            }
        }
        if iter >= 8 {
            for s in 0..ns {
                if let (Some((p0, p1)), Some((n0, n1))) = (prev_slots[s], slot_range[s]) {
                    let lo = if n0 < p0 { MIN } else { n0 };
                    let hi = if n1 > p1 { MAX } else { n1 };
                    slot_range[s] = Some((lo, hi));
                }
            }
        }
        if slot_range == prev_slots && vreg_range == prev_vregs {
            converged = true;
            break;
        }
    }

    if !converged {
        return vec![false; n];
    }
    // If any store still had an unresolved Bottom value, invalidate soundly.
    for blk in &f.blocks {
        for inst in &blk.insts {
            if let IrInst::StoreSlot { slot, val } = *inst
                && f.slots[slot.0 as usize].1 == IrType::Int
                && vreg_range[val.0 as usize].is_none()
            {
                return vec![false; n];
            }
        }
    }
    vreg_range
        .into_iter()
        .map(|r| matches!(r, Some((lo, _)) if lo >= 0))
        .collect()
}

impl Layout {
    #[cfg(test)]
    fn allocate(f: &IrFunction, cached: bool) -> Self {
        Self::allocate_with_extra(f, cached, false, false)
    }

    fn allocate_with_extra(f: &IrFunction, cached: bool, free_r12: bool, free_r13: bool) -> Self {
        use IrInst::*;
        let n = f.vreg_types.len();
        let count = n + f.slots.len();
        let mut layout = Self {
            homes: vec![Home::Stack(0); count],
            uses: vec![0; n],
            ..Self::default()
        };
        let mut lives = vec![Lifetime::default(); count];
        let mut calls = Vec::new();
        let mut aliases = vec![None; n];
        let mut writes = vec![Vec::new(); f.slots.len()];
        let mut uses_div_scratch = false;
        // Even positions read inputs, odd positions define outputs.
        // This permits a dying input and the result to share a register.
        let mut pos = 0;
        for v in &f.param_vregs {
            lives[v.0 as usize].touch(f.blocks[0].id, 0, 1);
        }
        let mut starts = Vec::new();
        for (b, in_loop) in f.blocks.iter().zip(loop_blocks(f)) {
            starts.push(pos);
            let weight = loop_weight(&b.label, in_loop);
            for i in &b.insts {
                pos += 2;
                if calls_runtime(i, f) {
                    // Record/list payloads are read after allocation. Ordinary call
                    // arguments die before the call unless they overlap R8 or R9.
                    let early = matches!(i, AllocRecord { .. } | AllocCap { .. } | ListNew { .. })
                        || matches!(i,Call{args,..}|CallCap{args,..} if args.len()>=4);
                    calls.push(if early { pos } else { pos + 1 });
                }
                operands(i, |v| {
                    layout.uses[v.0 as usize] += 1;
                    lives[v.0 as usize].touch(b.id, pos, weight);
                });
                if let Some(v) = i.dst() {
                    let index = v.0 as usize;
                    lives[index].touch(
                        b.id,
                        if matches!(i, AllocCap { .. }) {
                            pos - 1
                        } else {
                            pos + 1
                        },
                        weight,
                    );
                    if matches!(i, AllocCap { .. }) {
                        lives[index].last = pos + 1;
                    }
                    if let ConstFloat { bits, .. } = i {
                        layout.homes[index] = Home::Constant(*bits as i64);
                    } else if let ConstInt { value, .. } = i {
                        layout.homes[index] = Home::Constant(*value);
                    }
                }
                if let LoadSlot { slot, dst } = i {
                    let index = dst.0 as usize;
                    aliases[index] = Some((slot.0 as usize, pos));
                }
                if let StoreSlot { slot, .. } = i {
                    writes[slot.0 as usize].push(pos);
                }
                if let LoadSlot { slot, .. } | StoreSlot { slot, .. } = i {
                    let life = &mut lives[n + slot.0 as usize];
                    life.global = true;
                    life.touch(b.id, pos, weight);
                }
            }
            pos += 2;
            if let IrTerminator::Branch { cond: v, .. } | IrTerminator::Return(Some(v)) = b.term {
                layout.uses[v.0 as usize] += 1;
                lives[v.0 as usize].touch(b.id, pos, weight);
            }
        }

        for block in &f.blocks {
            for (j, inst) in block.insts.iter().enumerate() {
                if let BinOp { dst, op, lhs, rhs } = *inst {
                    let constant = |v: VReg, c| layout.homes[v.0 as usize] == Home::Constant(c);
                    if parity_test(&block.insts[j..], &layout.uses, constant).is_some()
                        || fused_comparison(f, block, j, &layout.uses)
                        || fused_mul_add(f, &block.insts[j..], &layout.homes, &layout.uses)
                            .is_some()
                    {
                        // This value exists only in flags or a fused LEA.
                        lives[dst.0 as usize].block = None;
                    } else if matches!(op, IrBinOp::Div | IrBinOp::Mod)
                        && f.vreg_types[lhs.0 as usize] != IrType::Float
                        && !(op == IrBinOp::Div && constant(rhs, 2))
                    {
                        uses_div_scratch = true;
                    }
                } else if matches!(inst, Clamp { .. }) {
                    uses_div_scratch = true;
                }
            }
            // An arithmetic or select result can use the following store's slot until its next write.
            for pair in block.insts.windows(2) {
                if let [
                    BinOp {
                        dst,
                        op: IrBinOp::Add | IrBinOp::Sub | IrBinOp::Mul,
                        ..
                    }
                    | Select { dst, .. },
                    StoreSlot { slot, val },
                ] = pair
                    && dst == val
                {
                    let index = dst.0 as usize;
                    let slot = slot.0 as usize;
                    aliases[index] = Some((slot, lives[index].first + 1));
                }
            }
        }
        let is_float = |i: usize| {
            if i < n {
                f.vreg_types[i] == IrType::Float
            } else {
                f.slots[i - n].1 == IrType::Float
            }
        };
        // A coalesced result starts before its store, and a snapshot can
        // outlive its load. Reserve each slot across both kinds of aliases.
        for (i, alias) in aliases.iter().enumerate() {
            if let Some((slot, _)) = alias
                && !lives[i].global
            {
                lives[n + slot].first = lives[n + slot].first.min(lives[i].first);
                lives[n + slot].last = lives[n + slot].last.max(lives[i].last);
            }
        }
        // A newly live-in value is live-out of every predecessor. Only
        // propagate past a predecessor when it doesn't define that value.
        starts.push(pos);
        let indices: BTreeMap<_, _> = f
            .blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.id, i))
            .collect();
        let mut preds = vec![vec![]; f.blocks.len()];
        let mut defs = vec![std::collections::BTreeSet::new(); f.blocks.len()];
        defs[0].extend(f.param_vregs.iter().map(|v| v.0 as usize));
        let mut pending = Vec::new();
        for (i, b) in f.blocks.iter().enumerate() {
            let mut edge = |id| preds[indices[&id]].push(i);
            match b.term {
                IrTerminator::Jump(id) => edge(id),
                IrTerminator::Branch {
                    then_bb, else_bb, ..
                } => {
                    edge(then_bb);
                    edge(else_bb);
                }
                _ => {}
            }
            for inst in &b.insts {
                operands(inst, |v| {
                    let v = v.0 as usize;
                    if !defs[i].contains(&v) {
                        pending.push((i, v));
                    }
                });
                if let LoadSlot { slot, .. } = inst {
                    let v = n + slot.0 as usize;
                    if !defs[i].contains(&v) {
                        pending.push((i, v));
                    }
                }
                if let StoreSlot { slot, .. } = inst {
                    defs[i].insert(n + slot.0 as usize);
                }
                if let Some(v) = inst.dst() {
                    defs[i].insert(v.0 as usize);
                }
            }
            if let IrTerminator::Return(Some(v)) | IrTerminator::Branch { cond: v, .. } = b.term
                && !defs[i].contains(&(v.0 as usize))
            {
                pending.push((i, v.0 as usize));
            }
        }
        let mut live_in = std::collections::BTreeSet::new();
        let mut live_out = std::collections::BTreeSet::new();
        while let Some((i, v)) = pending.pop() {
            if !live_in.insert((i, v)) {
                continue;
            }
            lives[v].first = lives[v].first.min(starts[i] + 1);
            for &pred in &preds[i] {
                if live_out.insert((pred, v)) {
                    lives[v].last = lives[v].last.max(starts[pred + 1]);
                    if !defs[pred].contains(&v) {
                        pending.push((pred, v));
                    }
                }
            }
        }
        let mut order: Vec<_> = (0..count).collect();
        order.sort_by_key(|&i| std::cmp::Reverse((i >= n, lives[i].global, lives[i].weight)));
        let mut occupied_stack: Vec<BTreeMap<usize, usize>> = Vec::new();
        let mut spill = |start, end| {
            let slot = occupied_stack
                .iter()
                .position(|ranges| {
                    ranges
                        .range(..=end)
                        .next_back()
                        .is_none_or(|(_, last)| *last < start)
                })
                .unwrap_or_else(|| {
                    occupied_stack.push(BTreeMap::new());
                    occupied_stack.len() - 1
                });
            occupied_stack[slot].insert(start, end);
            Home::Stack(-8 * (slot as i32 + 1))
        };
        let mut occupied: [BTreeMap<usize, usize>; 16] = Default::default();
        let mut occupied_xmm: [BTreeMap<usize, usize>; 16] = Default::default();
        let mut volatile = vec![R10, R8, R9];
        if !uses_div_scratch {
            volatile.push(R11);
        }
        // Single-argument output helpers never need parallel argument moves.
        if calls.is_empty()
            || f.blocks.iter().flat_map(|b| &b.insts).all(|i| {
                !calls_runtime(i, f)
                    || matches!(i, Print { .. } | FloatToStr { .. } | IntToStr { .. })
            })
        {
            volatile.extend([Rsi, Rdi]);
            if !uses_div_scratch {
                volatile.push(Rdx);
            }
        }
        let mut preserved = PRESERVED.to_vec();
        if free_r12 {
            preserved.push(R12);
        }
        if free_r13 {
            preserved.push(R13);
        }
        // First pass: allocate hot slots (both GPR and callee-saved XMM6..XMM15).
        for &i in &order {
            if i < n {
                continue;
            }
            let life = &lives[i];
            if life.block.is_none() {
                continue;
            }
            let (start, end) = (life.first, life.last);
            let crosses = calls
                .get(calls.partition_point(|&p| p <= start))
                .is_some_and(|&p| p <= end);
            if is_float(i) {
                if let Some(x) = (6u8..=15).chain((2..=5).filter(|_| !crosses)).find(|&x| {
                    occupied_xmm[x as usize]
                        .range(..=end)
                        .next_back()
                        .is_none_or(|(_, last)| *last < start)
                }) {
                    occupied_xmm[x as usize].insert(start, end);
                    layout.homes[i] = Home::Xmm(x);
                } else {
                    layout.homes[i] = spill(start, end);
                }
                continue;
            }
            let candidates = volatile
                .iter()
                .filter(|_| !crosses)
                .chain(preserved.iter().filter(|&&r| !cached || r != R15));
            let reg = candidates.copied().find(|&r| {
                if start == 0 && ARGUMENTS.iter().take(f.params.len()).any(|&a| a == r) {
                    return false;
                }
                occupied[r as usize]
                    .range(..=end)
                    .next_back()
                    .is_none_or(|(_, last)| *last < start)
            });
            if let Some(r) = reg {
                occupied[r as usize].insert(start, end);
                layout.homes[i] = Home::Register(r);
            } else {
                layout.homes[i] = spill(start, end);
            }
        }
        // Hoist loop-used ConstFloat bit patterns into callee-saved XMM6..XMM13
        // (reserving XMM14..XMM15 for loop temporaries) so hot float loops stay
        // 100% in XMM registers with zero movabs/movq reloads.
        let mut const_float_groups: BTreeMap<u64, (usize, Vec<usize>)> = BTreeMap::new();
        for b in &f.blocks {
            for inst in &b.insts {
                if let ConstFloat { dst, bits } = *inst {
                    let idx = dst.0 as usize;
                    let w = lives[idx].weight;
                    if w >= 16 {
                        let entry = const_float_groups.entry(bits).or_insert((0, Vec::new()));
                        entry.0 += w;
                        entry.1.push(idx);
                    }
                }
            }
        }
        let mut cf_order: Vec<(u64, usize, Vec<usize>)> = const_float_groups
            .into_iter()
            .map(|(bits, (w, idxs))| (bits, w, idxs))
            .collect();
        cf_order.sort_by_key(|&(_, w, _)| std::cmp::Reverse(w));
        for (bits, _, idxs) in cf_order {
            if let Some(x) = (6u8..=13).find(|&x| occupied_xmm[x as usize].is_empty()) {
                occupied_xmm[x as usize].insert(0, pos);
                layout.float_consts.push((x, bits));
                for idx in idxs {
                    layout.homes[idx] = Home::Xmm(x);
                }
            }
        }
        // Second pass: allocate VRegs (float VRegs prefer XMM6..XMM15).
        for i in order {
            if i >= n || matches!(layout.homes[i], Home::Constant(_) | Home::Xmm(_)) {
                continue;
            }
            let life = &lives[i];
            if life.block.is_none() {
                continue;
            }
            if !life.global
                && let Some(&Some((slot, at))) = aliases.get(i)
            {
                let stores = &writes[slot];
                let next = stores.partition_point(|&p| p <= at);
                if stores.get(next).is_none_or(|&p| p >= life.last) {
                    layout.homes[i] = layout.homes[n + slot];
                    continue;
                }
            }
            let (start, end) = (life.first, life.last);
            let crosses = calls
                .get(calls.partition_point(|&p| p <= start))
                .is_some_and(|&p| p <= end);
            if is_float(i) {
                if let Some(x) = (6u8..=15).chain((2..=5).filter(|_| !crosses)).find(|&x| {
                    occupied_xmm[x as usize]
                        .range(..=end)
                        .next_back()
                        .is_none_or(|(_, last)| *last < start)
                }) {
                    occupied_xmm[x as usize].insert(start, end);
                    layout.homes[i] = Home::Xmm(x);
                } else {
                    layout.homes[i] = spill(start, end);
                }
                continue;
            }
            let candidates = volatile
                .iter()
                .filter(|_| !crosses)
                .chain(preserved.iter().filter(|&&r| !cached || r != R15));
            let reg = candidates.copied().find(|&r| {
                if start == 0 && ARGUMENTS.iter().take(f.params.len()).any(|&a| a == r) {
                    return false;
                }
                occupied[r as usize]
                    .range(..=end)
                    .next_back()
                    .is_none_or(|(_, last)| *last < start)
            });
            if let Some(r) = reg {
                occupied[r as usize].insert(start, end);
                layout.homes[i] = Home::Register(r);
            } else {
                layout.homes[i] = spill(start, end);
            }
        }

        layout.spills = occupied_stack.len();
        layout.saved.extend(
            preserved
                .into_iter()
                .filter(|r| !occupied[*r as usize].is_empty()),
        );
        layout
            .saved_xmm
            .extend((6u8..=15).filter(|&x| !occupied_xmm[x as usize].is_empty()));
        if !free_r12 && reclaimable(f, &layout.uses) {
            layout.saved.push(R12);
            layout.arena_rewind = true;
        }
        layout
    }
}

// Coefficients of acc, i and the constant term, modulo 2^64.
type Affine = [i64; 3];

struct CountedLoop {
    acc: usize,
    counter: usize,
    bound: VReg,
    inclusive: bool,
    update: Affine,
}

// A rotated latch must retest the stored counter with the original bound
// and exit. Account for that use before checking for escaping definitions.
pub(super) fn affine_body<'a>(
    head: &crate::ir::IrBlock,
    body: &'a crate::ir::IrBlock,
    counter: crate::ir::SlotId,
    total: &[usize],
    uses: &mut [usize],
) -> Option<&'a [IrInst]> {
    if body.term == IrTerminator::Jump(head.id) {
        return Some(&body.insts);
    }
    let IrTerminator::Branch {
        then_bb,
        else_bb,
        cond,
    } = body.term
    else {
        return None;
    };
    let IrTerminator::Branch { else_bb: exit, .. } = head.term else {
        return None;
    };
    let IrInst::BinOp { op, rhs, .. } = *head.insts.last()? else {
        return None;
    };
    let (test, updates) = body.insts.split_last()?;
    let IrInst::BinOp {
        dst,
        op: cmp,
        lhs,
        rhs: bound,
    } = *test
    else {
        return None;
    };
    if then_bb != body.id
        || else_bb != exit
        || dst != cond
        || total[cond.0 as usize] != 1
        || cmp != op
        || bound != rhs
        || !matches!(updates.last()?, IrInst::StoreSlot { slot, val } if *slot == counter && *val == lhs)
    {
        return None;
    }
    uses[lhs.0 as usize] += 1;
    Some(updates)
}

fn affine_loop(f: &IrFunction, index: usize, layout: &Layout) -> Option<CountedLoop> {
    use IrInst::*;
    let head = &f.blocks[index];
    let IrTerminator::Branch { cond, then_bb, .. } = head.term else {
        return None;
    };
    let [
        LoadSlot { dst, slot: counter },
        BinOp {
            dst: test,
            op,
            lhs,
            rhs,
        },
    ] = head.insts.as_slice()
    else {
        return None;
    };
    let body = f.blocks.get(index + 1)?;
    if *test != cond
        || dst != lhs
        || !matches!(op, IrBinOp::Lt | IrBinOp::Lte)
        || body.id != then_bb
        || !f.param_vregs.contains(rhs)
        || layout.uses[dst.0 as usize] != 1
        || layout.uses[test.0 as usize] != 1
    {
        return None;
    }
    let mut stores = body.insts.iter().filter_map(|inst| match inst {
        StoreSlot { slot, .. } => Some(*slot),
        _ => None,
    });
    let acc = stores.next()?;
    if acc == *counter || stores.next() != Some(*counter) || stores.next().is_some() {
        return None;
    }
    if f.slots[acc.0 as usize].1 != IrType::Int
        || f.slots[counter.0 as usize].1 != IrType::Int
        || f.vreg_types[rhs.0 as usize] != IrType::Int
    {
        return None;
    }
    let n = f.vreg_types.len();
    let mut uses = vec![0; n];
    let mut values = vec![None; n];
    let mut records = BTreeMap::new();
    let mut update = None;
    let updates = affine_body(head, body, *counter, &layout.uses, &mut uses)?;
    for inst in updates {
        operands(inst, |v| uses[v.0 as usize] += 1);
        let value = |v: VReg| match layout.homes[v.0 as usize] {
            Home::Constant(x) => Some([0, 0, x]),
            _ => values[v.0 as usize],
        };
        let expr = match *inst {
            ConstInt { .. } => continue,
            LoadSlot { slot, .. } if slot == *counter => [0, 1, 0],
            LoadSlot { slot, .. } if slot == acc => update.unwrap_or([1, 0, 0]),
            AllocRecord { dst, ref fields } => {
                records.insert(dst, fields);
                continue;
            }
            LoadField { ptr, field_idx, .. } => {
                value(*records.get(&ptr)?.get(field_idx as usize)?)?
            }
            BinOp { op, lhs, rhs, .. } => {
                let x: Affine = value(lhs)?;
                let y = value(rhs)?;
                match op {
                    IrBinOp::Add => std::array::from_fn(|j| x[j].wrapping_add(y[j])),
                    IrBinOp::Sub => std::array::from_fn(|j| x[j].wrapping_sub(y[j])),
                    IrBinOp::Mul if x[..2] == [0, 0] => y.map(|v| v.wrapping_mul(x[2])),
                    IrBinOp::Mul if y[..2] == [0, 0] => x.map(|v| v.wrapping_mul(y[2])),
                    _ => return None,
                }
            }
            StoreSlot { slot, val } if slot == acc => {
                update = Some(value(val)?);
                continue;
            }
            StoreSlot { val, .. } if value(val)? == [0, 1, 1] => continue,
            _ => return None,
        };
        values[inst.dst()?.0 as usize] = Some(expr);
    }
    // Skipping the body must not skip a definition used after the loop.
    for v in updates.iter().filter_map(IrInst::dst) {
        if uses[v.0 as usize] != layout.uses[v.0 as usize] {
            return None;
        }
    }
    Some(CountedLoop {
        counter: n + counter.0 as usize,
        acc: n + acc.0 as usize,
        bound: *rhs,
        inclusive: *op == IrBinOp::Lte,
        update: update?,
    })
}

#[derive(Default)]
struct Asm {
    avx: bool,
    free_r12: bool,
    free_r13: bool,
    has_list_sum_cache: bool,
    layout: Layout,
    non_negative: Vec<bool>,
    recursive_entry: Option<Label>,
    append_stubs: Vec<(Label, Label)>,

    code: Vec<u8>,
    data: Vec<u8>,
    strings: Vec<usize>,
    rodata_fixups: Vec<RodataFixup>,
    c_imports: Vec<CImport>,
    got_fixups: Vec<GotFixup>,
    has_c_callbacks: bool,
    c_callbacks: Vec<(FuncId, Vec<CAbiType>, CAbiType)>,
    cb_state_fixups: Vec<usize>,
    absolute: Vec<(usize, FuncId)>,
    relative: Vec<(usize, Label)>,
    labels: BTreeMap<Label, usize>,
    next_label: usize,
}

const CPU_FEATURES: u8 = 24;
// Rewinds must leave mapped list owners available to the collector.
const REWIND_FLOOR: i32 = CPU_FEATURES as i32 + 8;
const POOL: i32 = REWIND_FLOOR + 8;
const HOST_WFD: i32 = POOL + 8;
const HOST_RFD: i32 = HOST_WFD + 8;
const HEAP_START: i32 = HOST_RFD + 8;
const AVX: u8 = 1;
const AVX2: u8 = 2;
const AVX2_FMA: u8 = 4;
const AVX512F: u8 = 8;
const AVX512DQ: u8 = 16;
pub(super) fn reduction_mode(float: bool, associative: bool) -> usize {
    if float { 1 + associative as usize } else { 0 }
}

pub(super) fn emit_imm(code: &mut Vec<u8>, r: u8, value: i64) {
    if let Ok(v) = u32::try_from(value) {
        if r >= 8 {
            code.push(0x41);
        }
        code.push(0xb8 | (r & 7));
        code.extend(v.to_le_bytes());
    } else if let Ok(v) = i32::try_from(value) {
        code.extend([0x48 | (r >> 3), 0xc7, 0xc0 | (r & 7)]);
        code.extend(v.to_le_bytes());
    } else {
        imm64_fixed(code, r, value);
    }
}

pub(super) fn imm64_fixed(code: &mut Vec<u8>, r: u8, value: i64) {
    code.extend([0x48 | (r >> 3), 0xb8 | (r & 7)]);
    code.extend(value.to_le_bytes());
}
pub(super) const SIMD_LIMIT: i64 = 1 << 25;

#[derive(Clone, Copy)]
pub(super) struct Recurrence {
    pub mul: i64,
    pub add: i64,
    pub modulus: i64,
}
impl Recurrence {
    pub fn advance(self, n: usize) -> Self {
        let (mut a, mut b) = (1u128, 0u128);
        let m = self.modulus as u128;
        for _ in 0..n {
            a = a * self.mul as u128 % m;
            b = (b * self.mul as u128 + self.add as u128) % m;
        }
        Self {
            mul: a as i64,
            add: b as i64,
            ..self
        }
    }
    pub fn constants(self, lanes: usize) -> [f64; 5] {
        let step = self.advance(lanes);
        let (a, b, m) = (step.mul as f64, step.add as f64, self.modulus as f64);
        // Center the quotient between boundaries. For m <= 2^25 the gap is
        // >= 2^-26, larger than rounding both ratios and one fused multiply-add.
        [a, b, m, a / m, (b + 0.5) / m]
    }
    pub fn reciprocal(self) -> (u64, u32) {
        // t < 2^62. Rounding up contributes less than 1/m to t/m.
        let m = self.modulus as u128;
        let shift = (m - 1).ilog2();
        ((1u128 << (64 + shift)).div_ceil(m) as u64, shift)
    }
}

// PE enters with RSI = seed, RCX = steps and preserves RSI/RDI around this fragment.
pub(super) fn integer_sum_code(f: Recurrence) -> Vec<u8> {
    let mut a = Asm::default();
    a.mod_sum(f, false);
    for (at, label) in a.relative {
        let delta = a.labels[&label] as i32 - (at + 4) as i32;
        a.code[at..at + 4].copy_from_slice(&delta.to_le_bytes());
    }
    a.code
}

fn default_native_rt_bin() -> String {
    if let Ok(exe) = std::env::current_exe() {
        let is_clarity_bin = exe
            .file_name()
            .and_then(|n| n.to_str())
            .is_some_and(|n| n == "clarity" || n == "clarity.exe");
        if is_clarity_bin {
            return exe.to_string_lossy().into_owned();
        }
        if let Some(parent) = exe.parent() {
            if let Some(profile_dir) = parent.parent() {
                let candidate = profile_dir.join("clarity");
                if candidate.is_file() {
                    return candidate.to_string_lossy().into_owned();
                }
            }
            let candidate = parent.join("clarity");
            if candidate.is_file() {
                return candidate.to_string_lossy().into_owned();
            }
        }
        return exe.to_string_lossy().into_owned();
    }
    "/usr/local/bin/clarity".to_string()
}

pub fn compile_x86_64(program: &IrProgram) -> Result<CompiledX86_64, String> {
    compile_with_cpu(program, Asm::detect_features)
}

fn compile_with_cpu(
    program: &IrProgram,
    detect: impl FnOnce(&mut Asm),
) -> Result<CompiledX86_64, String> {
    let entry = program.entry.ok_or("no entry function")?;
    let mut a = Asm::default();
    let h = RuntimeNeeds::used_by(program, NativeTarget::LinuxX86_64)?;
    let functions = program
        .functions
        .iter()
        .filter(|f| h.functions.contains(&f.id));
    let dispatch = h.coupled
        || h.ordered
        || h.mod_simd
        || h.list_sum[0]
        || h.list_sum[2]
        || h.list_dot[0]
        || h.list_dot[2]
        || functions.clone().any(uses_avx);
    a.free_r12 = !h.alloc;
    a.free_r13 = !h.alloc && !dispatch && !h.pool;
    a.has_list_sum_cache = h.list_sum[0];
    a.has_c_callbacks = h.c_callbacks;
    for (i, s) in program.strings.iter().enumerate() {
        let offset = if h.strings.contains(&(i as u32)) {
            a.string(s)
        } else {
            0
        };
        a.strings.push(offset);
    }
    if h.alloc {
        a.imm(Rax, 12);
        a.imm(Rdi, 0);
        a.bytes(&[0x0f, 0x05]); // brk(0)
        // Stable brk base holds stack top, committed end, free list head and CPU mask.
        a.mov(R13, Rax);
        a.lea(Rdi, R13, 256 * 1024);
        a.syscall(12);
        a.cmp(Rax, Rdi);
        a.branch(NOT_EQUAL, Trap);
        a.store(R13, 0, Rsp);
        a.store(R13, 8, Rax);
        a.lea(R12, R13, HEAP_START);
        a.store(R13, REWIND_FLOOR, R12);
        if h.c_callbacks {
            a.save_cb_state();
        }
    } else if dispatch || h.pool {
        // Feature-only programs need a stable mask but no heap.
        a.lea(Rsp, Rsp, if h.pool { -48 } else { -32 });
        a.mov(R13, Rsp);
    }
    if dispatch {
        detect(&mut a);
        a.store(R13, CPU_FEATURES.into(), R9);
    }
    if h.pool {
        a.lea(Rsp, Rsp, -128);
        a.store(R13, POOL, Rsp);
        a.imm(Rax, 0);
        a.store(Rsp, 0, Rax);
        a.store(Rsp, 16, Rax);
    }
    a.call(Function(entry));
    if program.func(entry).return_type == IrType::Int {
        a.exit_with_result();
    } else {
        a.exit(0);
    }
    a.runtime(&h);
    if h.pool {
        a.worker_pool();
    }
    if h.coupled {
        a.matrix_product();
    }

    let mut func_offsets = BTreeMap::new();
    let mut stats = NativeCodegenStats::default();
    for f in functions {
        if f.id == entry && !f.params.is_empty() {
            return Err("entry function must take no arguments".into());
        }
        if a.labels.contains_key(&Function(f.id))
            || func_offsets.insert(f.name.clone(), a.code.len()).is_some()
        {
            return Err(format!("duplicate function {}", f.name));
        }
        a.function(&schedule_selects(f))?;
        stats.functions += 1;
        stats.instructions += f.blocks.iter().map(|b| b.insts.len()).sum::<usize>();
    }

    let c_callbacks = a.c_callbacks.clone();
    for (idx, (func, param_types, ret_type)) in c_callbacks.into_iter().enumerate() {
        a.emit_c_callback_trampoline(idx, func, &param_types, &ret_type);
    }

    // Constant division and proven checks can remove the last trap edge.
    if a.relative.iter().any(|&(_, label)| label == Trap) {
        a.trap();
    }
    for (at, label) in a.relative {
        let target = a
            .labels
            .get(&label)
            .ok_or_else(|| format!("unknown target {label:?}"))?;
        let delta =
            i32::try_from(*target as i64 - (at + 4) as i64).map_err(|_| "branch exceeds rel32")?;
        a.code[at..at + 4].copy_from_slice(&delta.to_le_bytes());
    }
    let mut code_fixups = Vec::new();
    for (code_offset, id) in a.absolute {
        let target_code_offset = *a
            .labels
            .get(&Function(id))
            .ok_or_else(|| format!("unknown handler {id:?}"))?;
        code_fixups.push(CodeFixup {
            code_offset,
            target_code_offset,
        });
    }
    stats.code_bytes = a.code.len();
    stats.rodata_bytes = a.data.len();
    Ok(CompiledX86_64 {
        code: a.code,
        rodata: a.data,
        entry_offset: 0,
        func_offsets,
        code_fixups,
        rodata_fixups: a.rodata_fixups,
        c_imports: a.c_imports,
        got_fixups: a.got_fixups,
        has_c_callbacks: a.has_c_callbacks,
        cb_state_fixups: a.cb_state_fixups,
        stats,
    })
}

impl Asm {
    fn bytes(&mut self, bytes: &[u8]) {
        self.code.extend(bytes);
    }

    fn string(&mut self, s: &str) -> usize {
        let offset = self.data.len();
        self.data.extend((s.len() as u64).to_le_bytes());
        self.data.extend(s.as_bytes());
        self.data.resize(self.data.len().next_multiple_of(8), 0);
        offset
    }

    fn local(&mut self) -> Label {
        self.next_label += 1;
        Local(self.next_label)
    }

    fn bind(&mut self, label: Label) {
        self.labels.insert(label, self.code.len());
    }

    fn relative(&mut self, op: &[u8], label: Label) {
        self.bytes(op);
        self.relative.push((self.code.len(), label));
        self.bytes(&[0; 4]);
    }

    // R8 holds the reciprocal. MUL writes the high half to RDX.
    fn advance_states(&mut self, states: &[Reg], f: Recurrence) {
        for &r in states {
            self.operand(&[0x69], r, r, None);
            self.bytes(&(f.mul as i32).to_le_bytes());
            self.immediate(r, Rax, f.add as i32);
        }
        for &r in states {
            self.mov(Rax, r);
            self.bytes(&[0x49, 0xf7, 0xe0]);
            self.bytes(&[0x48, 0xc1, 0xea, f.reciprocal().1 as u8]);
            self.operand(&[0x69], Rdx, Rdx, None);
            self.bytes(&(f.modulus as i32).to_le_bytes());
            self.operand(&[0x29], Rdx, r, None);
            self.operand(&[1], r, R11, None);
        }
    }

    fn mod_sum(&mut self, f: Recurrence, simd: bool) {
        let done = self.local();
        let tail = self.local();
        let four = self.local();
        self.imm(R11, 0);
        self.test(Rcx);
        self.branch(LESS_EQUAL, done);
        self.imm(R8, f.reciprocal().0 as i64);
        if simd {
            let narrow = self.local();
            self.immediate(Rcx, Rdi, 64);
            self.branch(LESS, narrow);
            self.require_feature(AVX512F, narrow);
            self.vector_sum_avx512(f);
            self.jump(four);
            self.bind(narrow);
            self.immediate(Rcx, Rdi, 16);
            self.branch(LESS, four);
            self.require_feature(AVX2_FMA, four);
            self.vector_sum(f);
        }
        self.bind(four);
        self.immediate(Rcx, Rdi, 4);
        self.branch(LESS, tail);
        for r in [R9, R10, Rdi, Rsi] {
            self.advance_states(&[Rsi], f);
            self.mov(r, Rsi);
        }
        self.immediate(Rcx, Rbp, 4);
        let lp = self.local();
        let check = self.local();
        self.jump(check);
        self.bind(lp);
        self.advance_states(&[R9, R10, Rdi, Rsi], f.advance(4));
        self.immediate(Rcx, Rbp, 4);
        self.bind(check);
        self.immediate(Rcx, Rdi, 4);
        self.branch(GREATER_EQUAL, lp);
        self.bind(tail);
        self.test(Rcx);
        self.branch(EQUAL, done);
        let scalar = self.local();
        self.bind(scalar);
        self.advance_states(&[Rsi], f);
        self.immediate(Rcx, Rbp, 1);
        self.branch(NOT_EQUAL, scalar);
        self.bind(done);
        self.mov(Rax, R11);
    }

    // VEX.256.66 with inverted R, B and vvvv. FMA packed doubles require W=1.
    fn packed(&mut self, map: u8, op: u8, d: u8, l: u8, r: u8) {
        let w = if map == 2 && op != 0x19 { 128 } else { 0 };
        self.bytes(&[
            0xc4,
            0xe0 ^ ((d & 8) << 4) ^ ((r & 8) << 2) | map,
            w | ((15 - l) << 3) | 5,
            op,
            0xc0 | ((d & 7) << 3) | (r & 7),
        ]);
    }

    // EVEX.512.66.W1 register operands. ModRM.reg bits 3 and 4
    // occupy inverted P0 bits 7 and 4 respectively.
    fn zmm(&mut self, map: u8, op: u8, d: u8, l: u8, r: u8) {
        let p0 = 0xf0 ^ ((d & 8) << 4) ^ (d & 16) ^ ((r & 8) << 2) ^ ((r & 16) << 2);
        self.bytes(&[
            0x62,
            p0 | map,
            0x85 | ((!l & 15) << 3),
            0x48 ^ ((l & 16) >> 1),
            op,
            0xc0 | ((d & 7) << 3) | (r & 7),
        ]);
    }

    fn vector_sum_avx512(&mut self, f: Recurrence) {
        self.vector_chunks(f, true);
    }

    fn vector_sum(&mut self, f: Recurrence) {
        self.vector_chunks(f, false);
    }

    fn vector_chunks(&mut self, f: Recurrence, wide: bool) {
        let shift = if wide { 6 } else { 4 };
        let lanes = 1 << shift;
        let buffer = lanes * 8;
        // Even registers absent from this layout may hold the caller's live doubles.
        let frame = buffer + 10 * 8;
        self.lea(Rsp, Rsp, -frame);
        for (i, x) in (6..=15).enumerate() {
            self.store_sd(Rsp, buffer + i as i32 * 8, x);
        }
        self.mov(Rdi, Rsp);
        self.imm(R9, lanes.into());
        let seed = self.local();
        self.bind(seed);
        self.advance_states(&[Rsi], f);
        self.bytes(&[0xf2, 0x48, 0x0f, 0x2a, 0xc6]); // cvtsi2sd xmm0,rsi
        self.store_sd(Rdi, 0, 0);
        self.lea(Rdi, Rdi, 8);
        self.immediate(R9, Rbp, 1);
        self.branch(NOT_EQUAL, seed);
        if wide {
            for i in 0..8 {
                // VMOVUPD uses disp8 scaled by 64.
                self.bytes(&[0x62, 0xf1, 0xfd, 0x48, 0x10, 0x44 | (i << 3), 0x24, i]);
            }
        } else {
            for i in 0..4 {
                self.bytes(&[0xc5, 0xfd, 0x10, 0x44 | (i << 3), 0x24, i * 32]);
            }
        }
        for (i, c) in f.constants(lanes as usize).into_iter().enumerate() {
            self.imm(Rax, c.to_bits() as i64);
            if wide {
                self.bytes(&[0xc4, 0x61, 0xf9, 0x6e, 0xc0]); // vmovq xmm8,rax
                self.zmm(2, 0x19, 12 + i as u8, 0, 8);
            } else {
                self.bytes(&[0xc4, 0xe1, 0xf9, 0x6e, 0xe0]); // vmovq xmm4,rax
                self.packed(2, 0x19, [8, 9, 10, 11, 7][i], 0, 4);
            }
        }
        self.immediate(Rcx, Rbp, lanes);
        self.mov(R9, Rcx);
        self.immediate(Rcx, Rsp, lanes - 1);
        self.bytes(&[0x49, 0xc1, 0xe9, shift]);
        let flush = self.local();
        self.branch(EQUAL, flush);
        let chunk = self.local();
        self.bind(chunk);
        self.imm(R10, 4096);
        self.cmp(R9, R10);
        self.cmov(BELOW, R10, R9);
        self.operand(&[0x29], R10, R9, None);
        // AVX2 keeps beta in ymm7 and uses two sums. Both paths add
        // two states per lane per iteration, below 2^38 per chunk.
        let (chains, sum, tmp, a, beta) = if wide {
            (8, 8, 17, 12, 16)
        } else {
            (4, 4, 12, 8, 7)
        };
        let emit = if wide { Self::zmm } else { Self::packed };
        for i in sum..sum + chains / 2 {
            // VPXORD is in AVX-512F. VXORPD would require AVX-512DQ.
            if wide {
                self.bytes(&[
                    0x62,
                    0x51,
                    0x7d ^ (i << 3),
                    0x48,
                    0xef,
                    0xc0 | ((i & 7) * 9),
                ]);
            } else {
                self.packed(1, 0x57, i, i, i);
            }
        }
        let lp = self.local();
        self.bind(lp);
        for i in 0..chains {
            emit(self, 1, 0x28, tmp + i, 0, beta);
        }
        for i in 0..chains {
            emit(self, 2, 0xb8, tmp + i, i, a + 3);
        }
        for i in 0..chains {
            emit(self, 2, 0xa8, i, a, a + 1);
        }
        for i in 0..chains {
            emit(self, 3, 9, tmp + i, 0, tmp + i);
            self.bytes(&[1]);
        }
        for i in 0..chains {
            emit(self, 2, 0xbc, i, tmp + i, a + 2);
        }
        for i in 0..chains {
            let d = sum + i % (chains / 2);
            emit(self, 1, 0x58, d, d, i);
        }
        self.immediate(R10, Rbp, 1);
        self.branch(NOT_EQUAL, lp);
        if wide {
            for (d, r) in [(8, 9), (10, 11), (8, 10)] {
                self.zmm(1, 0x58, d, d, r);
            }
            self.bytes(&[0x62, 0x53, 0xfd, 0x48, 0x1b, 0xc1, 1]); // vextractf64x4
            self.packed(1, 0x58, 8, 8, 9);
            self.bytes(&[
                0xc4, 0x43, 0x7d, 0x19, 0xc1, 1, 0xc4, 0x41, 0x39, 0x58, 0xc1, 0xc4, 0x41, 0x39,
                0x7c, 0xc0, 0xc4, 0xc1, 0xfb, 0x2c, 0xc0,
            ]);
        } else {
            self.packed(1, 0x58, 4, 4, 5);
            self.bytes(&[
                0xc4, 0xe3, 0x7d, 0x19, 0xe5, 1, 0xc5, 0xd9, 0x58, 0xe5, 0xc5, 0xd9, 0x7c, 0xe4,
                0xc4, 0xe1, 0xfb, 0x2c, 0xc4,
            ]);
        }
        self.operand(&[1], Rax, R11, None);
        self.test(R9);
        self.branch(NOT_EQUAL, chunk);
        self.bind(flush);
        if wide {
            self.bytes(&[0x62, 0xf3, 0xfd, 0x48, 0x1b, 0xfc, 1]);
        }
        self.bytes(&[
            0xc4,
            0xe3,
            0x7d,
            0x19,
            if wide { 0xe4 } else { 0xdc },
            1,
            0xc5,
            0xd9,
            0x15,
            0xe4,
            0xc4,
            0xe1,
            0xfb,
            0x2c,
            0xf4,
        ]);
        let old = self.avx;
        self.avx = true;
        self.clear_upper();
        self.avx = old;
        for (i, x) in (6..=15).enumerate() {
            self.load_sd(x, Rsp, buffer + i as i32 * 8);
        }
        self.lea(Rsp, Rsp, frame);
    }
    fn detect_features(&mut self) {
        let done = self.local();
        self.imm(R9, 0);
        self.bytes(&[0x31, 0xc0, 0x0f, 0xa2]); // CPUID(0)
        self.mov(R8, Rax);
        self.test(R8);
        self.branch(EQUAL, done);
        self.imm(Rax, 1);
        self.bytes(&[0x0f, 0xa2]);
        self.mov(R10, Rcx);
        self.immediate(Rcx, Rsp, 3 << 27); // AND OSXSAVE | AVX
        self.immediate(Rcx, Rdi, 3 << 27);
        self.branch(NOT_EQUAL, done);
        self.bytes(&[0x31, 0xc9, 0x0f, 0x01, 0xd0]); // XGETBV(0)
        self.mov(R11, Rax);
        self.immediate(Rax, Rsp, 6);
        self.immediate(Rax, Rdi, 6);
        self.branch(NOT_EQUAL, done);
        self.imm(R9, AVX.into());
        self.immediate(R8, Rdi, 7);
        self.branch(BELOW, done);
        self.imm(Rax, 7);
        self.bytes(&[0x31, 0xc9, 0x0f, 0xa2, 0xf6, 0xc3, 32]); // CPUID(7,0), test BL, AVX2
        let wide = self.local();
        self.branch(EQUAL, wide);
        self.imm(R9, (AVX | AVX2).into());
        self.immediate(R10, Rsp, 1 << 12);
        self.branch(EQUAL, wide);
        self.imm(R9, (AVX | AVX2 | AVX2_FMA).into());
        self.bind(wide);
        self.immediate(R11, Rsp, 0xe6);
        self.immediate(R11, Rdi, 0xe6);
        self.branch(NOT_EQUAL, done);
        self.bytes(&[0xf7, 0xc3, 0, 0, 1, 0]);
        self.branch(EQUAL, done);
        self.immediate(R9, Rcx, AVX512F.into());
        self.immediate(Rbx, Rsp, 1 << 17);
        self.branch(EQUAL, done);
        self.immediate(R9, Rcx, AVX512DQ.into());
        self.bind(done);
    }

    fn require_feature(&mut self, bit: u8, fallback: Label) {
        self.bytes(&[0x41, 0xf6, 0x45, CPU_FEATURES, bit]); // test byte [r13+24], bit
        self.branch(EQUAL, fallback);
    }

    fn clear_upper(&mut self) {
        if self.avx {
            self.bytes(&[0xc5, 0xf8, 0x77]);
        }
    }

    fn call(&mut self, label: Label) {
        self.clear_upper();
        self.relative(&[0xe8], label);
    }
    fn jump(&mut self, label: Label) {
        self.relative(&[0xe9], label);
    }
    fn branch(&mut self, cc: u8, label: Label) {
        self.relative(&[0x0f, 0x80 | cc], label);
    }

    fn imm(&mut self, dst: Reg, value: i64) {
        emit_imm(&mut self.code, dst as u8, value);
    }

    fn imm64_fixed(&mut self, dst: Reg, value: i64) {
        imm64_fixed(&mut self.code, dst as u8, value);
    }

    fn address(&mut self, dst: Reg, rodata_offset: usize) {
        self.imm64_fixed(dst, 0);
        self.rodata_fixups.push(RodataFixup {
            code_offset: self.code.len() - 8,
            rodata_offset,
        });
    }

    // REX.W and ModR/M for a register or a base register with signed displacement.
    fn operand(&mut self, op: &[u8], reg: Reg, base: Reg, disp: Option<i32>) {
        let (r, b) = (reg as u8, base as u8);
        self.code.push(0x48 | ((r >> 3) << 2) | (b >> 3));
        self.bytes(op);
        let mode = match disp {
            None => 0xc0,
            Some(d) if i8::try_from(d).is_ok() => 0x40,
            Some(_) => 0x80,
        };
        self.code.push(mode | ((r & 7) << 3) | (b & 7));
        if let Some(d) = disp {
            if b & 7 == 4 {
                self.code.push(0x24);
            }
            if mode == 0x40 {
                self.code.push(d as u8);
            } else {
                self.bytes(&d.to_le_bytes());
            }
        }
    }

    fn mov(&mut self, dst: Reg, src: Reg) {
        if dst != src {
            self.operand(&[0x89], src, dst, None);
        }
    }
    fn load(&mut self, dst: Reg, base: Reg, offset: i32) {
        self.operand(&[0x8b], dst, base, Some(offset));
    }
    fn load_u32(&mut self, dst: Reg, base: Reg, disp: i32) {
        let (r, b) = (dst as u8, base as u8);
        let rex = 0x40 | ((r >> 3) << 2) | (b >> 3);
        if rex != 0x40 {
            self.code.push(rex);
        }
        self.code.push(0x8b);
        let mode = if i8::try_from(disp).is_ok() {
            0x40
        } else {
            0x80
        };
        self.code.push(mode | ((r & 7) << 3) | (b & 7));
        if b & 7 == 4 {
            self.code.push(0x24);
        }
        if mode == 0x40 {
            self.code.push(disp as u8);
        } else {
            self.bytes(&disp.to_le_bytes());
        }
    }
    fn load_i32(&mut self, dst: Reg, base: Reg, disp: i32) {
        self.operand(&[0x63], dst, base, Some(disp)); // movsxd
    }
    fn store_u32(&mut self, base: Reg, disp: i32, val: Reg) {
        self.narrow_store(0x89, base, disp, val);
    }
    fn load_u8(&mut self, dst: Reg, base: Reg, disp: i32) {
        self.operand(&[0x0f, 0xb6], dst, base, Some(disp));
    }
    fn store_u8(&mut self, base: Reg, disp: i32, val: Reg) {
        self.narrow_store(0x88, base, disp, val);
    }
    // Store without REX.W. The plain REX prefix selects SIL and DIL for bytes.
    fn narrow_store(&mut self, op: u8, base: Reg, disp: i32, val: Reg) {
        let (r, b) = (val as u8, base as u8);
        self.code.push(0x40 | ((r >> 3) << 2) | (b >> 3));
        self.code.push(op);
        let mode = if i8::try_from(disp).is_ok() {
            0x40
        } else {
            0x80
        };
        self.code.push(mode | ((r & 7) << 3) | (b & 7));
        if b & 7 == 4 {
            self.code.push(0x24);
        }
        if mode == 0x40 {
            self.code.push(disp as u8);
        } else {
            self.bytes(&disp.to_le_bytes());
        }
    }
    // C leaves the upper half of a 32-bit integer register undefined.
    fn sign_extend_eax(&mut self) {
        self.bytes(&[0x48, 0x63, 0xc0]); // movsxd rax, eax
    }
    fn lea_rip_label(&mut self, dst: Reg, label: Label) {
        let r = dst as u8;
        self.bytes(&[0x48 | ((r >> 3) << 2), 0x8d, 0x05 | ((r & 7) << 3)]);
        self.relative.push((self.code.len(), label));
        self.bytes(&[0; 4]);
    }
    fn save_cb_state(&mut self) {
        self.imm64_fixed(R11, 0);
        self.cb_state_fixups.push(self.code.len() - 8);
        self.store(R11, 0, R12);
        self.store(R11, 8, R13);
    }
    fn load_cb_state(&mut self) {
        self.imm64_fixed(R11, 0);
        self.cb_state_fixups.push(self.code.len() - 8);
        self.load(R12, R11, 0);
        self.load(R13, R11, 8);
    }
    fn intern_c_callback(
        &mut self,
        func: FuncId,
        param_types: &[CAbiType],
        ret_type: &CAbiType,
    ) -> usize {
        if let Some(pos) = self
            .c_callbacks
            .iter()
            .position(|(f, ps, rt)| *f == func && ps == param_types && rt == ret_type)
        {
            return pos;
        }
        let idx = self.c_callbacks.len();
        self.c_callbacks
            .push((func, param_types.to_vec(), ret_type.clone()));
        idx
    }
    /// Marshal Clarity record (in `Rdi`) into C-layout buffer (in `Rax`).
    /// Preserves `Rbx`, `Rbp`, `R12`, `R13`, `R14`, `R15` and 16-byte stack alignment.
    fn marshal_clarity_struct_to_c(&mut self, fields: &[CAbiType]) {
        let layout = c_struct_layout(fields, 8);
        self.stack_reg(R14, false);
        self.stack_reg(R15, false);
        self.mov(R14, Rax); // dst C buffer
        self.mov(R15, Rdi); // src Clarity record
        self.imm(Rax, 0);
        let mut zoff = 0usize;
        while zoff + 8 <= layout.size {
            self.store(R14, zoff as i32, Rax);
            zoff += 8;
        }
        while zoff < layout.size {
            self.store_u8(R14, zoff as i32, Rax);
            zoff += 1;
        }
        for (idx, field) in fields.iter().enumerate() {
            let c_off = layout.offsets[idx] as i32;
            let rec_off = (idx * 8) as i32;
            match field {
                CAbiType::Void => {}
                CAbiType::Int | CAbiType::Float | CAbiType::Ptr | CAbiType::Callback { .. } => {
                    self.load(Rax, R15, rec_off);
                    self.store(R14, c_off, Rax);
                }
                CAbiType::Int32 => {
                    self.load(Rax, R15, rec_off);
                    self.store_u32(R14, c_off, Rax);
                }
                CAbiType::Bool => {
                    self.load(Rax, R15, rec_off);
                    self.test(Rax);
                    self.boolean(NOT_EQUAL);
                    self.store_u8(R14, c_off, Rax);
                }
                CAbiType::Str => {
                    self.load(Rdi, R15, rec_off);
                    self.call(StrToCstr);
                    self.store(R14, c_off, Rax);
                }
                CAbiType::Struct(sub) => {
                    self.load(Rdi, R15, rec_off);
                    self.lea(Rax, R14, c_off);
                    self.marshal_clarity_struct_to_c(sub);
                }
            }
        }
        self.stack_reg(R15, true);
        self.stack_reg(R14, true);
    }
    /// Unmarshal C-layout buffer (in `Rdi`) into a freshly allocated Clarity record (returned in `Rax`).
    /// Zero-initializes all record slots before sub-allocations so GC never sees uninitialized pointers.
    fn unmarshal_c_struct_to_clarity(&mut self, fields: &[CAbiType]) {
        let layout = c_struct_layout(fields, 8);
        let n_fields = fields.len().max(1);
        self.stack_reg(R14, false);
        self.stack_reg(R15, false);
        self.mov(R14, Rdi); // src C buffer
        self.imm(Rdi, (n_fields * 8) as i64);
        self.call(Alloc);
        self.mov(R15, Rax); // dst Clarity record
        self.imm(Rax, 0);
        for i in 0..n_fields {
            self.store(R15, (i * 8) as i32, Rax);
        }
        for (idx, field) in fields.iter().enumerate() {
            let c_off = layout.offsets[idx] as i32;
            let rec_off = (idx * 8) as i32;
            match field {
                CAbiType::Void => {}
                CAbiType::Int | CAbiType::Float | CAbiType::Ptr | CAbiType::Callback { .. } => {
                    self.load(Rax, R14, c_off);
                    self.store(R15, rec_off, Rax);
                }
                CAbiType::Int32 => {
                    self.load_i32(Rax, R14, c_off);
                    self.store(R15, rec_off, Rax);
                }
                CAbiType::Bool => {
                    self.load_u8(Rax, R14, c_off);
                    self.bytes(&[0x84, 0xc0]); // test al, al
                    self.boolean(NOT_EQUAL);
                    self.store(R15, rec_off, Rax);
                }
                CAbiType::Str => {
                    self.load(Rdi, R14, c_off);
                    self.call(CstrToStr);
                    self.store(R15, rec_off, Rax);
                }
                CAbiType::Struct(sub) => {
                    self.lea(Rdi, R14, c_off);
                    self.unmarshal_c_struct_to_clarity(sub);
                    self.store(R15, rec_off, Rax);
                }
            }
        }
        self.mov(Rax, R15);
        self.stack_reg(R15, true);
        self.stack_reg(R14, true);
    }
    /// Emit an AOT System V AMD64 C-ABI callback trampoline invoking Clarity `Function(func)`.
    fn emit_c_callback_trampoline(
        &mut self,
        idx: usize,
        func: FuncId,
        param_types: &[CAbiType],
        ret_type: &CAbiType,
    ) {
        self.bind(CallbackTrampoline(idx));
        // On entry: RSP % 16 == 8. Push 6 callee-saved regs (48B) -> RSP % 16 == 8.
        for r in [Rbp, Rbx, R12, R13, R14, R15] {
            self.stack_reg(r, false);
        }
        self.mov(Rbp, Rsp); // C stack args start at [Rbp + 56]

        let ret_layout = match ret_type {
            CAbiType::Struct(fs) => Some(c_struct_layout(fs, 8)),
            _ => None,
        };
        let ret_is_sret = ret_layout.as_ref().is_some_and(|l| l.size > 16);

        // Scratch layout at [Rbx + ...]:
        //   0..48:    saved incoming GPRs (Rdi, Rsi, Rdx, Rcx, R8, R9)
        //   48..112:  saved incoming XMMs (Xmm0..Xmm7)
        //   112..120: saved hidden sret pointer (if ret_is_sret)
        //   128..:    clarity_args (param_types.len() * 8)
        //   tmp_struct_off: 16B staging buffer for <=16B struct params
        //   ret_buf_off:    ret struct staging buffer (<=16B)
        let clarity_args_off = 128i32;
        let clarity_args_bytes = (param_types.len() * 8).next_multiple_of(16) as i32;
        let tmp_struct_off = clarity_args_off + clarity_args_bytes;
        let ret_buf_off = tmp_struct_off + 16;
        let ret_buf_bytes = ret_layout
            .as_ref()
            .map(|l| l.size.next_multiple_of(16).max(16) as i32)
            .unwrap_or(16);
        let raw_frame = ((ret_buf_off + ret_buf_bytes) as usize).next_multiple_of(16) as i32;
        // Subtract raw_frame + 8 so RSP % 16 == 0 (since Rbp % 16 == 8).
        let alloc_frame = raw_frame + 8;
        self.lea(Rsp, Rsp, -alloc_frame);
        self.mov(Rbx, Rsp);

        for (i, &r) in ARGUMENTS.iter().enumerate() {
            self.store(Rbx, (i * 8) as i32, r);
        }
        for x in 0..8u8 {
            self.store_sd(Rbx, 48 + (x as i32) * 8, x);
        }
        self.load_cb_state();

        let mut gpr_idx = 0usize;
        let mut xmm_idx = 0usize;
        let mut c_stack_slot = 0usize;
        if ret_is_sret {
            self.load(Rax, Rbx, 0);
            self.store(Rbx, 112, Rax);
            gpr_idx = 1;
        }

        for (i, pty) in param_types.iter().enumerate() {
            let dst_off = clarity_args_off + (i * 8) as i32;
            match pty {
                CAbiType::Void => {
                    self.imm(Rax, 0);
                    self.store(Rbx, dst_off, Rax);
                }
                CAbiType::Int | CAbiType::Int32 | CAbiType::Ptr | CAbiType::Callback { .. } => {
                    if gpr_idx < 6 {
                        self.load(Rax, Rbx, (gpr_idx * 8) as i32);
                        gpr_idx += 1;
                    } else {
                        self.load(Rax, Rbp, 56 + (c_stack_slot * 8) as i32);
                        c_stack_slot += 1;
                    }
                    if *pty == CAbiType::Int32 {
                        self.sign_extend_eax();
                    }
                    self.store(Rbx, dst_off, Rax);
                }
                CAbiType::Bool => {
                    if gpr_idx < 6 {
                        self.load(Rax, Rbx, (gpr_idx * 8) as i32);
                        gpr_idx += 1;
                    } else {
                        self.load(Rax, Rbp, 56 + (c_stack_slot * 8) as i32);
                        c_stack_slot += 1;
                    }
                    self.bytes(&[0x84, 0xc0]); // test al, al
                    self.boolean(NOT_EQUAL);
                    self.store(Rbx, dst_off, Rax);
                }
                CAbiType::Float => {
                    if xmm_idx < 8 {
                        self.load(Rax, Rbx, 48 + (xmm_idx * 8) as i32);
                        xmm_idx += 1;
                    } else {
                        self.load(Rax, Rbp, 56 + (c_stack_slot * 8) as i32);
                        c_stack_slot += 1;
                    }
                    self.store(Rbx, dst_off, Rax);
                }
                CAbiType::Str => {
                    if gpr_idx < 6 {
                        self.load(Rdi, Rbx, (gpr_idx * 8) as i32);
                        gpr_idx += 1;
                    } else {
                        self.load(Rdi, Rbp, 56 + (c_stack_slot * 8) as i32);
                        c_stack_slot += 1;
                    }
                    self.call(CstrToStr);
                    self.store(Rbx, dst_off, Rax);
                }
                CAbiType::Struct(fs) => {
                    let layout = c_struct_layout(fs, 8);
                    let n_qwords = layout.size.div_ceil(8).max(1);
                    let need_gpr = layout
                        .sysv_classes
                        .iter()
                        .filter(|&&c| c == SysVEightbyte::Integer)
                        .count();
                    let need_xmm = layout
                        .sysv_classes
                        .iter()
                        .filter(|&&c| c == SysVEightbyte::Sse)
                        .count();
                    if !layout.sysv_classes.is_empty()
                        && gpr_idx + need_gpr <= 6
                        && xmm_idx + need_xmm <= 8
                    {
                        self.imm(Rax, 0);
                        self.store(Rbx, tmp_struct_off, Rax);
                        self.store(Rbx, tmp_struct_off + 8, Rax);
                        for (eb, &cls) in layout.sysv_classes.iter().enumerate() {
                            match cls {
                                SysVEightbyte::Integer => {
                                    self.load(Rax, Rbx, (gpr_idx * 8) as i32);
                                    gpr_idx += 1;
                                }
                                SysVEightbyte::Sse => {
                                    self.load(Rax, Rbx, 48 + (xmm_idx * 8) as i32);
                                    xmm_idx += 1;
                                }
                            }
                            self.store(Rbx, tmp_struct_off + (eb * 8) as i32, Rax);
                        }
                        self.lea(Rdi, Rbx, tmp_struct_off);
                        self.unmarshal_c_struct_to_clarity(fs);
                        self.store(Rbx, dst_off, Rax);
                    } else {
                        self.lea(Rdi, Rbp, 56 + (c_stack_slot * 8) as i32);
                        self.unmarshal_c_struct_to_clarity(fs);
                        self.store(Rbx, dst_off, Rax);
                        c_stack_slot += n_qwords;
                    }
                }
            }
        }

        // Invoke Clarity function using Clarity's calling convention (ARGUMENTS[0..6] + stack).
        let overflow_count = param_types.len().saturating_sub(ARGUMENTS.len());
        let overflow_bytes = 8 * overflow_count.next_multiple_of(2) as i32;
        if overflow_count % 2 == 1 {
            self.stack_reg(Rax, false);
        }
        for i in (ARGUMENTS.len()..param_types.len()).rev() {
            self.load(Rax, Rbx, clarity_args_off + (i * 8) as i32);
            self.stack_reg(Rax, false);
        }
        for (i, &r) in ARGUMENTS.iter().enumerate().take(param_types.len()) {
            self.load(r, Rbx, clarity_args_off + (i * 8) as i32);
        }
        self.call(Function(func));
        if overflow_bytes > 0 {
            self.lea(Rsp, Rsp, overflow_bytes);
        }

        // Marshal Clarity return value (in Rax) back to System V AMD64 C ABI.
        match ret_type {
            CAbiType::Void
            | CAbiType::Int
            | CAbiType::Int32
            | CAbiType::Ptr
            | CAbiType::Callback { .. } => {}
            CAbiType::Bool => {
                self.test(Rax);
                self.boolean(NOT_EQUAL);
            }
            CAbiType::Float => {
                self.movq_xmm_gpr(0, Rax);
            }
            CAbiType::Str => {
                self.mov(Rdi, Rax);
                self.call(StrToCstr);
            }
            CAbiType::Struct(fs) => {
                let layout = c_struct_layout(fs, 8);
                if layout.size > 16 {
                    self.mov(Rdi, Rax);
                    self.load(Rax, Rbx, 112);
                    self.marshal_clarity_struct_to_c(fs);
                    self.load(Rax, Rbx, 112);
                } else {
                    self.mov(Rdi, Rax);
                    self.imm(Rax, 0);
                    self.store(Rbx, ret_buf_off, Rax);
                    self.store(Rbx, ret_buf_off + 8, Rax);
                    self.lea(Rax, Rbx, ret_buf_off);
                    self.marshal_clarity_struct_to_c(fs);
                    let mut gpr_ret = 0usize;
                    let mut xmm_ret = 0u8;
                    for (eb, &cls) in layout.sysv_classes.iter().enumerate() {
                        let qoff = ret_buf_off + (eb * 8) as i32;
                        match cls {
                            SysVEightbyte::Integer => {
                                let dst = if gpr_ret == 0 { Rax } else { Rdx };
                                self.load(dst, Rbx, qoff);
                                gpr_ret += 1;
                            }
                            SysVEightbyte::Sse => {
                                self.load_sd(xmm_ret, Rbx, qoff);
                                xmm_ret += 1;
                            }
                        }
                    }
                }
            }
        }

        // Persist updated Clarity heap cursor (R12/R13) back to cb_state before restoring C regs.
        self.save_cb_state();
        self.mov(Rsp, Rbp);
        for r in [R15, R14, R13, R12, Rbx, Rbp] {
            self.stack_reg(r, true);
        }
        self.bytes(&[0xc3]);
    }
    fn intern_c_import(&mut self, library: &str, symbol: &str) -> usize {
        if let Some(pos) = self
            .c_imports
            .iter()
            .position(|c| c.library == library && c.symbol == symbol)
        {
            return pos;
        }
        let idx = self.c_imports.len();
        self.c_imports.push(CImport {
            library: library.to_string(),
            symbol: symbol.to_string(),
        });
        idx
    }
    fn intern_cstr(&mut self, s: &str) -> usize {
        let offset = self.data.len();
        self.data.extend(s.as_bytes());
        self.data.push(0);
        self.data.resize(self.data.len().next_multiple_of(8), 0);
        offset
    }
    fn intern_host_desc(
        &mut self,
        module: &str,
        func: &str,
        ret_kind: HostValKind,
        arg_kinds: &[HostValKind],
    ) -> usize {
        let offset = self.data.len();
        let header_len = 4 + module.len() + 4 + func.len() + 1 + 1;
        self.data.extend((header_len as u32).to_le_bytes());
        self.data.extend((module.len() as u32).to_le_bytes());
        self.data.extend(module.as_bytes());
        self.data.extend((func.len() as u32).to_le_bytes());
        self.data.extend(func.as_bytes());
        self.data.push(ret_kind as u8);
        self.data.push(arg_kinds.len() as u8);
        for &k in arg_kinds {
            self.data.push(k as u8);
        }
        self.data.resize(self.data.len().next_multiple_of(8), 0);
        offset
    }
    fn store(&mut self, base: Reg, offset: i32, val: Reg) {
        self.operand(&[0x89], val, base, Some(offset));
    }
    fn lea(&mut self, dst: Reg, base: Reg, offset: i32) {
        self.operand(&[0x8d], dst, base, Some(offset));
    }
    fn cmp(&mut self, lhs: Reg, rhs: Reg) {
        self.operand(&[0x39], rhs, lhs, None);
    }
    fn test(&mut self, r: Reg) {
        self.operand(&[0x85], r, r, None);
    }
    fn cmov(&mut self, cc: u8, dst: Reg, src: Reg) {
        self.operand(&[0x0f, 0x40 | cc], dst, src, None);
    }
    fn boolean(&mut self, cc: u8) {
        self.bytes(&[0x0f, 0x90 | cc, 0xc0, 0x0f, 0xb6, 0xc0]); // setcc al, movzx eax, al
    }

    fn movq_xmm_gpr(&mut self, xmm: u8, gpr: Reg) {
        let r = gpr as u8;
        self.bytes(&[
            0x66,
            0x48 | ((xmm >> 3) << 2) | (r >> 3),
            0x0f,
            0x6e,
            0xc0 | ((xmm & 7) << 3) | (r & 7),
        ]);
    }
    fn movq_gpr_xmm(&mut self, gpr: Reg, xmm: u8) {
        let r = gpr as u8;
        self.bytes(&[
            0x66,
            0x48 | ((xmm >> 3) << 2) | (r >> 3),
            0x0f,
            0x7e,
            0xc0 | ((xmm & 7) << 3) | (r & 7),
        ]);
    }
    fn xmm_op(&mut self, prefix: u8, op: u8, dst: u8, src: u8) {
        self.code.push(prefix);
        let rex = 0x40 | ((dst >> 3) << 2) | (src >> 3);
        if rex != 0x40 {
            self.code.push(rex);
        }
        self.bytes(&[0x0f, op, 0xc0 | ((dst & 7) << 3) | (src & 7)]);
    }
    fn movapd(&mut self, dst: u8, src: u8) {
        if dst != src {
            self.xmm_op(0x66, 0x28, dst, src);
        }
    }
    fn sd_mem(&mut self, op: u8, xmm: u8, base: Reg, disp: i32) {
        let b = base as u8;
        self.code.push(0xf2);
        let rex = 0x40 | ((xmm >> 3) << 2) | (b >> 3);
        if rex != 0x40 {
            self.code.push(rex);
        }
        self.bytes(&[0x0f, op]);
        let mode = if i8::try_from(disp).is_ok() {
            0x40
        } else {
            0x80
        };
        self.code.push(mode | ((xmm & 7) << 3) | (b & 7));
        if b & 7 == 4 {
            self.code.push(0x24);
        }
        if mode == 0x40 {
            self.code.push(disp as u8);
        } else {
            self.bytes(&disp.to_le_bytes());
        }
    }
    fn load_sd(&mut self, xmm: u8, base: Reg, disp: i32) {
        self.sd_mem(0x10, xmm, base, disp);
    }
    fn store_sd(&mut self, base: Reg, disp: i32, xmm: u8) {
        self.sd_mem(0x11, xmm, base, disp);
    }
    fn vex_scalar(&mut self, op: u8, dst: u8, lhs: u8, rhs: u8) {
        // VEX.R/X/B and vvvv encode inverted register bits.
        let map = if op == 0x4b { 3 } else { 1 };
        let pp = if map == 3 || op == 0x2e { 1 } else { 3 };
        self.bytes(&[
            0xc4,
            0xe0 ^ ((dst & 8) << 4) ^ ((rhs & 8) << 2) | map,
            ((!lhs & 15) << 3) | pp,
            op,
            0xc0 | ((dst & 7) << 3) | (rhs & 7),
        ]);
    }

    fn cmpsd(&mut self, dst: u8, src: u8, imm: u8) {
        self.xmm_op(0xf2, 0xc2, dst, src);
        self.code.push(imm);
    }
    fn xmm_input(&mut self, v: VReg, scratch: u8) -> u8 {
        match self.layout.homes[v.0 as usize] {
            Home::Xmm(x) => x,
            Home::Register(r) => {
                self.movq_xmm_gpr(scratch, r);
                scratch
            }
            Home::Stack(d) => {
                self.load_sd(scratch, Rbp, d);
                scratch
            }
            Home::Constant(c) => {
                self.imm(Rax, c);
                self.movq_xmm_gpr(scratch, Rax);
                scratch
            }
        }
    }
    fn put_xmm(&mut self, v: VReg, src: u8) {
        match self.layout.homes[v.0 as usize] {
            Home::Xmm(d) => self.movapd(d, src),
            Home::Stack(d) => self.store_sd(Rbp, d, src),
            Home::Register(r) => self.movq_gpr_xmm(r, src),
            Home::Constant(_) => unreachable!(),
        }
    }
    fn copy_home(&mut self, dst_idx: usize, src_idx: usize) {
        let (dst, src) = (self.layout.homes[dst_idx], self.layout.homes[src_idx]);
        if dst == src {
            return;
        }
        match (dst, src) {
            (Home::Xmm(d), Home::Xmm(s)) => self.movapd(d, s),
            (Home::Xmm(d), Home::Stack(off)) => self.load_sd(d, Rbp, off),
            (Home::Stack(off), Home::Xmm(s)) => self.store_sd(Rbp, off, s),
            (Home::Xmm(d), Home::Register(r)) => self.movq_xmm_gpr(d, r),
            (Home::Register(r), Home::Xmm(s)) => self.movq_gpr_xmm(r, s),
            (Home::Xmm(d), Home::Constant(c)) => {
                self.imm(Rax, c);
                self.movq_xmm_gpr(d, Rax);
            }
            (Home::Register(d), Home::Register(s)) => self.mov(d, s),
            (Home::Register(d), Home::Constant(c)) => self.imm(d, c),
            (Home::Register(d), Home::Stack(off)) => self.load(d, Rbp, off),
            (Home::Stack(off), Home::Register(s)) => self.store(Rbp, off, s),
            _ => {
                self.read_home(Rax, src_idx);
                self.write_home(dst_idx, Rax);
            }
        }
    }

    fn read_home(&mut self, dst: Reg, index: usize) {
        match self.layout.homes[index] {
            Home::Constant(c) => self.imm(dst, c),
            Home::Register(r) => self.mov(dst, r),
            Home::Xmm(x) => self.movq_gpr_xmm(dst, x),
            Home::Stack(d) => self.load(dst, Rbp, d),
        }
    }
    fn write_home(&mut self, index: usize, src: Reg) {
        match self.layout.homes[index] {
            Home::Register(r) => self.mov(r, src),
            Home::Xmm(x) => self.movq_xmm_gpr(x, src),
            Home::Stack(d) => self.store(Rbp, d, src),
            Home::Constant(_) => unreachable!(),
        }
    }
    fn get(&mut self, dst: Reg, v: VReg) {
        self.read_home(dst, v.0 as usize)
    }
    fn put(&mut self, v: VReg, src: Reg) {
        self.write_home(v.0 as usize, src)
    }
    fn stack_reg(&mut self, r: Reg, pop: bool) {
        if r as u8 >= 8 {
            self.bytes(&[0x41]);
        }
        self.bytes(&[if pop { 0x58 } else { 0x50 } | (r as u8 & 7)]);
    }
    fn exit(&mut self, status: i64) {
        if status == 0 {
            self.bytes(&[0x31, 0xff, 0xb8, 231, 0, 0, 0, 0x0f, 0x05]);
            return;
        }
        self.imm(Rdi, status);
        self.imm(Rax, 231);
        self.bytes(&[0x0f, 0x05, 0x0f, 0x0b]);
    }

    // The Int result in EAX is the exit status. Same size as `exit(0)`.
    fn exit_with_result(&mut self) {
        self.bytes(&[0x89, 0xc7, 0xb8, 231, 0, 0, 0, 0x0f, 0x05]);
    }

    fn cache_address(&mut self, keys: &[Reg]) {
        self.mov(Rcx, Rdi);
        for &key in &keys[1..] {
            self.bytes(&[0x48, 0x6b, 0xc9, 37]);
            self.operand(&[1], key, Rcx, None);
        }
        self.immediate(Rcx, Rsp, if keys.len() == 1 { 63 } else { 1023 });
        self.bytes(&[0x48, 0xc1, 0xe1, 6]);
        self.operand(&[1], R15, Rcx, None);
    }

    // One direct-mapped table per outer call. Check validity and every
    // argument because the recursive call may replace a colliding entry.
    fn recursive_cache(&mut self, arity: usize) -> Label {
        let keys = &ARGUMENTS[..arity];
        let bytes = if arity == 1 { 4096 } else { 65536 };
        let lookup = self.local();
        let miss = self.local();
        let body = self.local();
        self.stack_reg(R15, false);
        self.lea(Rsp, Rsp, -bytes);
        self.mov(R15, Rsp);
        self.mov(R11, Rdi);
        self.mov(Rdi, Rsp);
        self.imm(Rcx, (bytes / 8).into());
        self.imm(Rax, 0);
        self.bytes(&[0xf3, 0x48, 0xab]);
        self.mov(Rdi, R11);
        self.call(lookup);
        self.lea(Rsp, Rsp, bytes);
        self.stack_reg(R15, true);
        self.bytes(&[0xc3]);
        self.bind(lookup);
        self.cache_address(keys);
        self.load(Rax, Rcx, 32);
        self.test(Rax);
        self.branch(EQUAL, miss);
        for (i, &key) in keys.iter().enumerate() {
            self.load(Rax, Rcx, 8 * i as i32);
            self.cmp(Rax, key);
            self.branch(NOT_EQUAL, miss);
        }
        self.load(Rax, Rcx, 24);
        self.bytes(&[0xc3]);
        self.bind(miss);
        if arity == 2 {
            self.stack_reg(Rax, false);
        }
        for &key in keys {
            self.stack_reg(key, false);
        }
        self.call(body);
        for &key in keys.iter().rev() {
            self.stack_reg(key, true);
        }
        if arity == 2 {
            self.stack_reg(R11, true);
        }
        self.cache_address(keys);
        for (i, &key) in keys.iter().enumerate() {
            self.store(Rcx, 8 * i as i32, key);
        }
        self.store(Rcx, 24, Rax);
        self.imm(R11, 1);
        self.store(Rcx, 32, R11);
        self.bytes(&[0xc3]);
        self.bind(body);
        lookup
    }

    // Apply powers of the affine transition for the set bits of the trip count.
    // Leave the original test in place for empty loops and inclusive MAX bounds.
    fn accelerate(&mut self, plan: CountedLoop) {
        let skip = self.local();
        let done = self.local();
        self.read_home(Rax, plan.counter);
        self.get(Rcx, plan.bound);
        self.cmp(Rax, Rcx);
        self.branch(
            if plan.inclusive {
                GREATER
            } else {
                GREATER_EQUAL
            },
            skip,
        );
        if plan.inclusive {
            self.immediate(Rcx, Rax, 1);
            self.branch(0, skip); // overflow
        }
        self.operand(&[0x29], Rax, Rcx, None);
        let saved = [Rdx, Rdi, Rsi, R8, R9, R10, R11];
        for r in saved {
            self.stack_reg(r, false);
        }
        self.mov(Rdx, Rax);
        self.read_home(Rax, plan.acc);
        // RAX and RDX hold acc and i. R8 through R11 hold a, b, c and stride.
        let [a, b, c] = plan.update;
        self.imm(R8, a);
        self.imm(R9, b);
        self.imm(R10, c);
        self.imm(R11, 1);
        let bit = self.local();
        let square = self.local();
        self.bind(bit);
        self.bytes(&[0x48, 0xd1, 0xe9]); // shr rcx, 1
        self.branch(ABOVE_EQUAL, square);
        self.operand(&[0x0f, 0xaf], Rax, R8, None);
        self.mov(Rdi, R9);
        self.operand(&[0x0f, 0xaf], Rdi, Rdx, None);
        self.operand(&[0x01], Rdi, Rax, None);
        self.operand(&[0x01], R10, Rax, None);
        self.operand(&[0x01], R11, Rdx, None);
        self.bind(square);
        self.test(Rcx);
        self.branch(EQUAL, done);
        // Two strides give (a*a, (a+1)*b, (a+1)*c + b*stride).
        self.lea(Rdi, R8, 1);
        self.operand(&[0x0f, 0xaf], R10, Rdi, None);
        self.operand(&[0x0f, 0xaf], R8, R8, None);
        self.mov(Rsi, R9);
        self.operand(&[0x0f, 0xaf], R9, Rdi, None);
        self.operand(&[0x0f, 0xaf], Rsi, R11, None);
        self.operand(&[0x01], Rsi, R10, None);
        self.operand(&[0x01], R11, R11, None);
        self.jump(bit);
        self.bind(done);
        self.mov(Rcx, Rdx);
        for r in saved.into_iter().rev() {
            self.stack_reg(r, true);
        }
        self.write_home(plan.acc, Rax);
        self.write_home(plan.counter, Rcx);
        self.bind(skip);
    }

    // In wrapping arithmetic x + y - z equals (x - z) + y. Start
    // the subtraction independently of the preceding computation of y.
    fn update_slot(&mut self, f: &IrFunction, insts: &[IrInst]) -> bool {
        use IrInst::*;
        let [
            BinOp {
                dst: sum,
                op: IrBinOp::Add,
                lhs: x,
                rhs: y,
            },
            LoadSlot {
                dst: z,
                slot: source,
            },
            BinOp {
                dst: result,
                op: IrBinOp::Sub,
                lhs,
                rhs,
            },
            StoreSlot { slot, val },
            ..,
        ] = insts
        else {
            return false;
        };
        if f.vreg_types[x.0 as usize] != IrType::Int
            || sum != lhs
            || z != rhs
            || result != val
            || [sum, z].iter().any(|v| self.layout.uses[v.0 as usize] != 1)
        {
            return false;
        }
        let n = f.vreg_types.len();
        let Home::Register(out) = self.layout.homes[n + slot.0 as usize] else {
            return false;
        };
        if self.layout.homes[x.0 as usize] != Home::Register(out)
            || self.layout.homes[y.0 as usize] == Home::Register(out)
        {
            return false;
        }
        let Home::Register(sub) = self.layout.homes[n + source.0 as usize] else {
            return false;
        };
        if self.layout.homes[result.0 as usize] != Home::Register(out) {
            return false;
        }
        let add = self.input(*y, Rax);
        self.operand(&[0x29], sub, out, None);
        self.operand(&[0x01], add, out, None);
        true
    }
    fn function(&mut self, f: &IrFunction) -> Result<(), String> {
        self.bind(Function(f.id));
        if uses_avx(f) {
            // Share the cycle detector and dispatch at the original loop.
            let order = emission_order(f);
            if let Some(pre) = order
                .iter()
                .position(|&i| f.blocks[i].label.starts_with("fcyc_tail_pre_"))
                && let Some(&first) = order.get(pre + 1)
                && f.blocks[order[pre]].term == IrTerminator::Jump(f.blocks[first].id)
                && let Some(end) = back_edges(f, &order)
                    .into_iter()
                    .filter(|&(head, _)| head > pre)
                    .map(|(_, latch)| latch + 1)
                    .max()
                && order[..pre]
                    .iter()
                    .all(|&i| f.blocks[i].label.starts_with("fcyc_") || i == 0)
            {
                return self.function_body(f, pre + 1..end);
            }
            let fallback = self.local();
            self.require_feature(AVX, fallback);
            self.avx = true;
            self.function_body(f, 0..0)?;
            self.avx = false;
            self.bind(fallback);
        }
        self.function_body(f, 0..0)
    }

    fn rewind_arena(&mut self) {
        self.load(Rcx, R13, REWIND_FLOOR);
        self.cmp(R12, Rcx);
        self.cmov(BELOW, R12, Rcx);
    }

    fn align_loop(&mut self) {
        // Both ELF header layouts place code at 0 modulo 32.
        const NOPS: [&[u8]; 9] = [
            &[],
            &[0x90],
            &[0x66, 0x90],
            &[0x0f, 0x1f, 0],
            &[0x0f, 0x1f, 0x40, 0],
            &[0x0f, 0x1f, 0x44, 0, 0],
            &[0x66, 0x0f, 0x1f, 0x44, 0, 0],
            &[0x0f, 0x1f, 0x80, 0, 0, 0, 0],
            &[0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0],
        ];
        let mut remaining = (0usize.wrapping_sub(self.code.len())) & 31;
        while remaining > 0 {
            let len = remaining.min(8);
            self.bytes(NOPS[len]);
            remaining -= len;
        }
    }

    fn function_body(
        &mut self,
        f: &IrFunction,
        tail: std::ops::Range<usize>,
    ) -> Result<(), String> {
        self.recursive_entry = branching_recursion(f).then(|| self.recursive_cache(f.params.len()));
        self.layout = Layout::allocate_with_extra(
            f,
            self.recursive_entry.is_some(),
            self.free_r12,
            self.free_r13,
        );
        self.non_negative = non_negative_vregs(f);
        let saved = self.layout.saved.clone();
        let saved_xmm = self.layout.saved_xmm.clone();
        let float_consts = self.layout.float_consts.clone();
        let resets = arena_blocks(f, &self.layout.uses);
        if resets.iter().any(|b| b.save) {
            self.layout.spills += 1;
        }
        let watermark = -8 * (self.layout.spills as i32);
        let framed = self.layout.spills > 0 || f.params.len() > 6;
        if framed {
            self.stack_reg(Rbp, false);
            self.mov(Rbp, Rsp);
        }
        let mut frame = self.layout.spills * 8 + saved_xmm.len() * 8;
        if (frame / 8 + saved.len() + usize::from(framed)) % 2 == 0
            && f.blocks
                .iter()
                .flat_map(|b| &b.insts)
                .any(|i| calls_runtime(i, f))
        {
            frame += 8;
        }
        let size = i32::try_from(frame).map_err(|_| "frame exceeds disp32")?;
        if size > 0 {
            self.lea(Rsp, Rsp, -size);
        }
        for (i, &x) in saved_xmm.iter().enumerate() {
            self.store_sd(Rsp, i as i32 * 8, x);
        }
        for &r in &saved {
            self.stack_reg(r, false);
        }
        for &(x, bits) in &float_consts {
            self.imm(Rax, bits as i64);
            self.movq_xmm_gpr(x, Rax);
        }
        for (i, &v) in f.param_vregs.iter().enumerate() {
            if let Some(&r) = ARGUMENTS.get(i) {
                self.put(v, r);
            } else {
                self.load(Rax, Rbp, 16 + 8 * (i - 6) as i32);
                self.put(v, Rax);
            }
        }
        let order = emission_order(f);
        let edges = back_edges(f, &order);
        let variant = self.avx;
        let blocks = (0..order.len())
            .map(|pos| (pos, variant))
            .chain(tail.clone().map(|pos| (pos, true)));
        'blocks: for (pos, avx) in blocks {
            self.avx = avx;
            let index = order[pos];
            let block = &f.blocks[index];
            let next = if avx && pos + 1 == tail.end {
                None
            } else {
                order.get(pos + 1).map(|&i| f.blocks[i].id)
            };
            let label = Block(f.id, self.avx, block.id);
            if self.labels.contains_key(&label) {
                return Err(format!("duplicate block {label:?}"));
            }
            if edges.iter().any(|&(head, _)| head == pos) {
                self.align_loop();
            }
            self.bind(label);
            if !tail.is_empty() && !tail.contains(&pos) {
                self.bind(Block(f.id, true, block.id));
            }
            if let Some(plan) = affine_loop(f, index, &self.layout) {
                self.accelerate(plan);
            }

            if resets[index].save {
                self.store(Rbp, watermark, R12);
            }
            let even_halves = even_half_div_vregs(block, f, &self.layout.uses, |v, c| {
                self.layout.homes[v.0 as usize] == Home::Constant(c)
            });
            let mut fused = None;
            let mut skip_until = 0;
            let mut parity = false;
            for (j, inst) in block.insts.iter().enumerate() {
                if j < skip_until {
                    continue;
                }
                if matches!(inst, IrInst::ConstInt { .. }) {
                    continue;
                }
                if let Some((out_v, x, scale, disp)) =
                    fused_mul_add(f, &block.insts[j..], &self.layout.homes, &self.layout.uses)
                {
                    let xr = self.input(x, Rax);
                    let out = match self.layout.homes[out_v.0 as usize] {
                        Home::Register(r) => r,
                        _ => Rax,
                    };
                    self.indexed_disp(0x8d, out, xr, xr, scale, disp);
                    self.put(out_v, out);
                    skip_until = j + 2;
                    continue;
                }
                if let Some(val) = fused_print_float(&block.insts[j..], &self.layout.uses) {
                    self.helper(PrintFloat, &[val]);
                    skip_until = j + 2;
                    continue;
                }
                if let Some(val) = fused_print_int(&block.insts[j..], &self.layout.uses) {
                    self.helper(PrintInt, &[val]);
                    skip_until = j + 2;
                    continue;
                }
                if let Some(x) = parity_test(&block.insts[j..], &self.layout.uses, |v, c| {
                    self.layout.homes[v.0 as usize] == Home::Constant(c)
                }) {
                    let r = self.input(x, Rax);
                    self.operand(&[0xf7], Rax, r, None);
                    self.bytes(&1i32.to_le_bytes());
                    parity = true;
                    continue;
                }
                if let IrInst::BinOp { dst, op, lhs, rhs } = *inst
                    && let Some(mut cc) = condition(op)
                    && !calls_runtime(inst, f)
                {
                    let float = f.vreg_types[lhs.0 as usize] == IrType::Float;
                    let fuse = fused_comparison(f, block, j, &self.layout.uses);
                    if float && !fuse {
                        self.instruction(f, inst)?;
                        continue;
                    }
                    let unordered = float && matches!(op, IrBinOp::Eq | IrBinOp::Neq);
                    if float
                        && let Some(&IrInst::Select {
                            dst: sel_dst,
                            then_val,
                            else_val,
                            ..
                        }) = block.insts.get(j + 1)
                        && f.vreg_types[sel_dst.0 as usize] == IrType::Float
                    {
                        self.float_select_cmp(sel_dst, op, lhs, rhs, then_val, else_val);
                        skip_until = j + 2;
                        continue;
                    }
                    if float {
                        cc = self.float_compare(op, lhs, rhs);
                    } else if !parity {
                        self.compare(lhs, rhs);
                    }
                    parity = false;
                    if fuse {
                        if let Some(&IrInst::Select {
                            dst,
                            then_val,
                            else_val,
                            ..
                        }) = block.insts.get(j + 1)
                        {
                            self.select(dst, then_val, else_val, cc, unordered);
                            skip_until = j + 2;
                            continue;
                        }
                        if unordered
                            && let IrTerminator::Branch {
                                then_bb, else_bb, ..
                            } = block.term
                        {
                            self.branch(
                                PARITY,
                                Block(f.id, self.avx, if cc == EQUAL { else_bb } else { then_bb }),
                            );
                        }
                        fused = Some(cc);
                        break;
                    }
                    self.boolean(cc);
                    self.put(dst, Rax);
                    continue;
                }
                if self.update_slot(f, &block.insts[j..]) {
                    skip_until = j + 4;
                    continue;
                }
                if let IrInst::BinOp {
                    dst,
                    op: IrBinOp::Div,
                    lhs,
                    ..
                } = *inst
                    && even_halves.contains(&dst)
                {
                    let out = match self.layout.homes[dst.0 as usize] {
                        Home::Register(r) => r,
                        _ => Rax,
                    };
                    self.get(out, lhs);
                    self.operand(&[0xd1], Rdi, out, None); // sar out, 1
                    self.put(dst, out);
                    continue;
                }
                if j + 1 == block.insts.len() {
                    if let (IrInst::Call { func, args, dst }, IrTerminator::Return(ret)) =
                        (inst, &block.term)
                        && *func == f.id
                        && dst == ret
                        && args.len() == f.params.len()
                    {
                        // Snapshot parallel assignments, including cycles and stack arguments.
                        for &v in args {
                            self.get(Rax, v);
                            self.stack_reg(Rax, false);
                        }
                        for &v in f.param_vregs.iter().rev() {
                            self.stack_reg(Rax, true);
                            self.put(v, Rax);
                        }
                        if saved.last() == Some(&R12) {
                            self.load(R12, Rsp, 0);
                            self.rewind_arena();
                        }
                        self.jump(Block(f.id, self.avx, f.blocks[0].id));
                        continue 'blocks;
                    }
                }
                self.instruction(f, inst)?;
            }
            if resets[index].restore {
                self.load(R12, Rbp, watermark);
            }
            match block.term {
                IrTerminator::Jump(id) => {
                    if pos + 1 == tail.start {
                        self.bytes(&[0x41, 0xf6, 0x45, CPU_FEATURES, AVX]);
                        self.branch(NOT_EQUAL, Block(f.id, true, id));
                    }
                    if Some(id) != next {
                        self.jump(Block(f.id, self.avx, id));
                    }
                }
                IrTerminator::Branch {
                    cond,
                    then_bb,
                    else_bb,
                } => {
                    let cc = fused.unwrap_or_else(|| {
                        self.get(Rax, cond);
                        self.test(Rax);
                        NOT_EQUAL
                    });
                    if let Some(yes) = resets[index].restore_if {
                        self.operand(
                            &[0x0f, 0x40 | (cc ^ u8::from(!yes))],
                            R12,
                            Rbp,
                            Some(watermark),
                        );
                    }
                    if Some(then_bb) == next {
                        self.branch(cc ^ 1, Block(f.id, self.avx, else_bb));
                    } else {
                        self.branch(cc, Block(f.id, self.avx, then_bb));
                        if Some(else_bb) != next {
                            self.jump(Block(f.id, self.avx, else_bb));
                        }
                    }
                }
                IrTerminator::Return(v) => {
                    if let Some(v) = v {
                        self.get(Rax, v);
                    } else {
                        self.imm(Rax, 0);
                    }
                    for &r in saved.iter().rev() {
                        self.stack_reg(r, true);
                        if r == R12 && self.layout.arena_rewind {
                            self.rewind_arena();
                        }
                    }
                    for (i, &x) in saved_xmm.iter().enumerate() {
                        self.load_sd(x, Rsp, i as i32 * 8);
                    }
                    if framed {
                        self.bytes(&[0xc9]);
                    } else if size > 0 {
                        self.lea(Rsp, Rsp, size);
                    }
                    self.clear_upper();
                    self.bytes(&[0xc3]);
                }
                IrTerminator::Trap(_) => self.jump(Trap),
            }
        }
        self.avx = variant;
        for (grow, done) in std::mem::take(&mut self.append_stubs) {
            self.bind(grow);
            self.call(ListAppend);
            self.jump(done);
        }
        Ok(())
    }

    fn record(&mut self, fields: &[VReg]) {
        self.imm(Rdi, 8 * fields.len().max(1) as i64);
        self.call(Alloc);
        self.fill(Rax, fields);
    }

    fn fill(&mut self, base: Reg, fields: &[VReg]) {
        for (i, &v) in fields.iter().enumerate() {
            self.get(Rcx, v);
            self.store(base, i as i32 * 8, Rcx);
        }
    }

    fn push_args(&mut self, args: &[VReg], env: bool) -> i32 {
        let regs = &ARGUMENTS[usize::from(env)..];
        let count = args.len().saturating_sub(regs.len());
        if count % 2 == 1 {
            self.stack_reg(Rax, false);
        }
        for &v in args.iter().skip(regs.len()).rev() {
            self.get(Rax, v);
            self.stack_reg(Rax, false);
        }
        for (&r, &v) in regs.iter().zip(args) {
            self.get(r, v);
        }
        8 * count.next_multiple_of(2) as i32
    }
    fn instruction(&mut self, f: &IrFunction, inst: &IrInst) -> Result<(), String> {
        let slot_index = |slot: u32| f.vreg_types.len() + slot as usize;
        match *inst {
            IrInst::ConstInt { .. } => return Ok(()),
            IrInst::ConstBool { value, .. } => self.imm(Rax, value as i64),
            IrInst::ConstStr { dst, .. } if self.layout.uses[dst.0 as usize] == 0 => return Ok(()),
            IrInst::ConstStr { str_id, .. } => {
                self.address(
                    Rax,
                    *self.strings.get(str_id as usize).ok_or("unknown string")?,
                );
            }
            IrInst::Copy { dst, src }
            | IrInst::BitcastFloatToInt { dst, src }
            | IrInst::BitcastIntToFloat { dst, src } => {
                self.copy_home(dst.0 as usize, src.0 as usize);
                return Ok(());
            }
            IrInst::LoadSlot { slot, dst } => {
                self.copy_home(dst.0 as usize, slot_index(slot.0));
                return Ok(());
            }
            IrInst::StoreSlot { slot, val } => {
                self.copy_home(slot_index(slot.0), val.0 as usize);
                return Ok(());
            }
            IrInst::BinOp { dst, op, lhs, rhs } => {
                let ty = f.vreg_types.get(lhs.0 as usize).ok_or("unknown operand")?;
                if *ty == IrType::Float {
                    if condition(op).is_some() {
                        let cc = self.float_compare(op, lhs, rhs);
                        self.boolean(cc);
                        if matches!(op, IrBinOp::Eq | IrBinOp::Neq) {
                            // SETcc and MOVZX preserve PF from UCOMISD.
                            self.imm(Rcx, (cc == NOT_EQUAL) as i64);
                            self.cmov(PARITY, Rax, Rcx);
                        }
                        self.put(dst, Rax);
                        return Ok(());
                    }
                    let opcode = match op {
                        IrBinOp::Add => 0x58,
                        IrBinOp::Sub => 0x5c,
                        IrBinOp::Mul => 0x59,
                        IrBinOp::Div => 0x5e,
                        _ => return Err("unsupported float operation".into()),
                    };
                    let a = self.xmm_input(lhs, 0);
                    let b = self.xmm_input(rhs, 1);
                    let home = self.layout.homes[dst.0 as usize];
                    if self.avx {
                        let out = if let Home::Xmm(d) = home { d } else { 0 };
                        self.vex_scalar(opcode, out, a, b);
                        self.put_xmm(dst, out);
                    } else if let Home::Xmm(out) = home {
                        if b != out {
                            self.movapd(out, a);
                            self.xmm_op(0xf2, opcode, out, b);
                        } else {
                            self.movapd(0, a);
                            self.xmm_op(0xf2, opcode, 0, b);
                            self.movapd(out, 0);
                        }
                    } else {
                        self.movapd(0, a);
                        self.xmm_op(0xf2, opcode, 0, b);
                        self.put_xmm(dst, 0);
                    }
                    return Ok(());
                } else if *ty == IrType::Str && matches!(op, IrBinOp::Eq | IrBinOp::Neq) {
                    self.helper(StrEq, &[lhs, rhs]);
                    if op == IrBinOp::Neq {
                        self.bytes(&[0x48, 0x83, 0xf0, 1]);
                    }
                } else {
                    let out = match self.layout.homes[dst.0 as usize] {
                        Home::Register(r)
                            if op == IrBinOp::Div
                                && self.layout.homes[rhs.0 as usize] == Home::Constant(2) =>
                        {
                            r
                        }
                        Home::Register(r)
                            if matches!(op, IrBinOp::Add | IrBinOp::Sub | IrBinOp::Mul)
                                && self.layout.homes[rhs.0 as usize] != Home::Register(r) =>
                        {
                            r
                        }
                        _ => Rax,
                    };
                    self.binary(out, op, lhs, rhs);
                    self.put(dst, out);
                    return Ok(());
                }
            }
            IrInst::UnaryOp { op, src, .. } => {
                self.get(Rax, src);
                match op {
                    IrUnaryOp::Neg if f.vreg_types[src.0 as usize] == IrType::Float => {
                        self.bytes(&[0x48, 0x0f, 0xba, 0xf8, 63])
                    }
                    IrUnaryOp::Neg => self.bytes(&[0x48, 0xf7, 0xd8]),
                    IrUnaryOp::Not => self.bytes(&[0x48, 0x83, 0xf0, 1]),
                }
            }
            IrInst::Clamp { val, low, high, .. } => {
                self.get(Rax, val);
                self.get(Rcx, low);
                self.get(Rdx, high);
                self.cmp(Rax, Rcx);
                self.cmov(LESS, Rax, Rcx);
                self.cmp(Rax, Rdx);
                self.cmov(GREATER, Rax, Rdx);
            }
            IrInst::PercentRound {
                val,
                rate,
                subtract,
                ..
            } => {
                self.imm(Rdx, subtract as i64);
                self.helper(Percent, &[val, rate]);
            }
            IrInst::AssertNonZero { val, .. } => {
                if matches!(self.layout.homes[val.0 as usize], Home::Constant(c) if c!=0) {
                    return Ok(());
                }
                self.get(Rax, val);
                self.test(Rax);
                self.branch(EQUAL, Trap);
            }
            IrInst::AssertInBounds { list, idx, .. } => {
                self.get(Rax, list);
                self.load(Rax, Rax, 0);
                self.get(Rcx, idx);
                self.cmp(Rcx, Rax);
                self.branch(ABOVE_EQUAL, Trap);
            }
            IrInst::IntToStr { val, .. } => self.helper(IntToStr, &[val]),
            IrInst::BoolToStr { val, .. } => self.helper(BoolToStr, &[val]),
            IrInst::StrConcat { lhs, rhs, .. } => self.helper(Concat, &[lhs, rhs]),
            IrInst::StrContains {
                haystack, needle, ..
            } => self.helper(StrContains, &[haystack, needle]),
            IrInst::Print { val } => self.helper(PrintStr, &[val]),
            IrInst::FileRead { path, .. } => self.helper(ReadFile, &[path]),
            IrInst::FileWrite { path, content } => self.helper(WriteFile, &[path, content]),
            IrInst::ClockMs { .. } => self.call(Clock),
            IrInst::TcpServeHttpOnce { port, body, .. } => self.helper(Serve, &[port, body]),
            IrInst::AllocRecord { ref fields, .. } => self.record(fields),
            IrInst::LoadField { ptr, field_idx, .. } => {
                self.get(Rax, ptr);
                self.load(Rax, Rax, field_idx as i32 * 8);
            }
            IrInst::ListNew { ref elems, .. } => {
                self.imm(Rdi, elems.len() as i64);
                self.call(ListNew);
                self.load(Rdx, Rax, 16);
                self.fill(Rdx, elems);
            }
            IrInst::ListLen { list, .. } => {
                self.get(Rax, list);
                self.load(Rax, Rax, 0);
            }
            IrInst::ListAppend { list, val } => {
                self.get(Rdi, list);
                self.get(Rsi, val);
                let grow = self.local();
                let done = self.local();
                self.load(Rax, Rdi, 0);
                self.operand(&[0x3b], Rax, Rdi, Some(8));
                self.branch(ABOVE_EQUAL, grow);
                self.append_stubs.push((grow, done));
                self.load(Rcx, Rdi, 16);
                self.bytes(&[0x48, 0x89, 0x34, 0xc1]); // mov [rcx+rax*8], rsi
                self.lea(Rax, Rax, 1);
                self.store(Rdi, 0, Rax);
                self.bind(done);
            }
            IrInst::ListGetOrDefault {
                dst,
                list,
                idx,
                default,
            } => {
                let base = self.input(list, Rax);
                let index = self.input(idx, Rcx);
                let out = match self.layout.homes[dst.0 as usize] {
                    Home::Register(r) if r != base && r != index => r,
                    _ if index != Rcx => Rcx,
                    _ => Rax,
                };
                // Delay the default load only when both address operands need scratch registers.
                let delayed = out == base;
                if !delayed {
                    self.get(out, default);
                }
                self.operand(&[0x3b], index, base, Some(0));
                let missing = self.local();
                self.branch(ABOVE_EQUAL, missing);
                self.load(out, base, 16);
                self.indexed(0x8b, out, out, index, 3);
                if delayed {
                    let done = self.local();
                    self.jump(done);
                    self.bind(missing);
                    self.get(out, default);
                    self.bind(done);
                } else {
                    self.bind(missing);
                }
                self.put(dst, out);
                return Ok(());
            }
            IrInst::ListTake { list, count, .. } => self.helper(ListTake, &[list, count]),
            IrInst::AllocCap { dst, ref methods } => {
                self.imm(Rdi, methods.len().max(1) as i64 * 16);
                self.call(Alloc);
                self.put(dst, Rax);
                for (i, (func, fields)) in methods.iter().enumerate() {
                    self.record(fields);
                    self.get(Rdx, dst);
                    self.store(Rdx, i as i32 * 16 + 8, Rax);
                    self.imm64_fixed(Rcx, 0);
                    self.absolute.push((self.code.len() - 8, *func));
                    self.store(Rdx, i as i32 * 16, Rcx);
                }
                return Ok(());
            }
            IrInst::Call { func, ref args, .. } => {
                let bytes = self.push_args(args, false);
                let target = if func == f.id {
                    self.recursive_entry.unwrap_or(Function(func))
                } else {
                    Function(func)
                };
                self.call(target);
                if bytes > 0 {
                    self.lea(Rsp, Rsp, bytes);
                }
            }
            IrInst::CallCap {
                cap,
                method_idx,
                ref args,
                ..
            } => {
                let bytes = self.push_args(args, true);
                self.get(Rax, cap);
                self.load(Rdi, Rax, method_idx as i32 * 16 + 8);
                self.load(Rax, Rax, method_idx as i32 * 16);
                self.clear_upper();
                self.bytes(&[0xff, 0xd0]); // call rax
                if bytes > 0 {
                    self.lea(Rsp, Rsp, bytes);
                }
            }
            IrInst::CCallbackPtr {
                func,
                ref param_types,
                ref ret_type,
                ..
            } => {
                let idx = self.intern_c_callback(func, param_types, ret_type);
                self.lea_rip_label(Rax, CallbackTrampoline(idx));
            }
            IrInst::CMemRead { ptr, width, .. } => {
                self.get(Rdi, ptr);
                match width {
                    CMemWidth::I64 | CMemWidth::F64 => self.load(Rax, Rdi, 0),
                    CMemWidth::U8 => self.load_u8(Rax, Rdi, 0),
                }
            }
            IrInst::CMemWrite { ptr, val, width } => {
                self.get(Rdi, ptr);
                self.get(Rax, val);
                match width {
                    CMemWidth::I64 | CMemWidth::F64 => self.store(Rdi, 0, Rax),
                    CMemWidth::U8 => self.store_u8(Rdi, 0, Rax),
                }
            }
            IrInst::CReadCStr { ptr, .. } => {
                self.get(Rdi, ptr);
                self.call(CstrToStr);
            }
            IrInst::CCall {
                ref library,
                ref symbol,
                ref arg_types,
                ret_type,
                ref c_arg_types,
                ref c_ret_type,
                ref args,
                ..
            } => {
                let c_args = resolve_c_arg_types(arg_types, c_arg_types);
                let c_ret = resolve_c_ret_type(ret_type, c_ret_type.as_ref());
                let ret_layout = match &c_ret {
                    CAbiType::Struct(fs) => Some(c_struct_layout(fs, 8)),
                    _ => None,
                };
                let ret_is_sret = ret_layout.as_ref().is_some_and(|l| l.size > 16);

                // Stage all Clarity argument values onto the stack before touching Rbx or marshaling.
                let arg_bytes = (args.len() * 8) as i32;
                if arg_bytes > 0 {
                    self.lea(Rsp, Rsp, -arg_bytes);
                    for (i, &v) in args.iter().enumerate() {
                        self.get(Rax, v);
                        self.store(Rsp, (i * 8) as i32, Rax);
                    }
                }
                // Preserve callee-saved Rbx (frame anchor) and align RSP to 16 bytes.
                self.stack_reg(Rbx, false);
                self.mov(Rbx, Rsp);
                self.bytes(&[0x48, 0x83, 0xe4, 0xf0]); // and rsp, -16

                // Scratch area layout at [Rsp + ...]:
                //   0..80: saved XMM6..XMM15
                //   sret_off..: return C-struct staging buffer (if struct return)
                //   arg_buf_offs[i]..: marshaled C value/struct buffer for argument i
                let sret_off = 80i32;
                let sret_bytes = ret_layout
                    .as_ref()
                    .map(|l| l.size.next_multiple_of(16).max(16) as i32)
                    .unwrap_or(0);
                let mut cur_off = sret_off + sret_bytes;
                let mut arg_buf_offs = Vec::with_capacity(c_args.len());
                for ty in &c_args {
                    arg_buf_offs.push(cur_off);
                    let bytes = match ty {
                        CAbiType::Struct(fs) => {
                            c_struct_layout(fs, 8).size.next_multiple_of(8).max(8) as i32
                        }
                        _ => 8,
                    };
                    cur_off += bytes;
                }
                let scratch_bytes = (cur_off as usize).next_multiple_of(16) as i32;
                self.lea(Rsp, Rsp, -scratch_bytes);
                for (i, x) in (6..=15).enumerate() {
                    self.store_sd(Rsp, i as i32 * 8, x);
                }

                // Marshal Clarity values into C buffers at [Rsp + arg_buf_offs[i]].
                for (i, ty) in c_args.iter().enumerate() {
                    let src_off = 8 + (i * 8) as i32;
                    let dst_off = arg_buf_offs[i];
                    match ty {
                        CAbiType::Void => {}
                        CAbiType::Int
                        | CAbiType::Int32
                        | CAbiType::Float
                        | CAbiType::Ptr
                        | CAbiType::Callback { .. } => {
                            self.load(Rax, Rbx, src_off);
                            self.store(Rsp, dst_off, Rax);
                        }
                        CAbiType::Bool => {
                            self.load(Rax, Rbx, src_off);
                            self.test(Rax);
                            self.boolean(NOT_EQUAL);
                            self.store(Rsp, dst_off, Rax);
                        }
                        CAbiType::Str => {
                            self.load(Rdi, Rbx, src_off);
                            self.call(StrToCstr);
                            self.store(Rsp, dst_off, Rax);
                        }
                        CAbiType::Struct(fs) => {
                            self.load(Rdi, Rbx, src_off);
                            self.lea(Rax, Rsp, dst_off);
                            self.marshal_clarity_struct_to_c(fs);
                        }
                    }
                }

                // Classify arguments per System V AMD64 §3.2.3.
                let mut gpr_loads: Vec<(i32, bool)> = Vec::new(); // (scratch_off, is_addr)
                let mut xmm_loads: Vec<i32> = Vec::new();
                let mut stack_loads: Vec<i32> = Vec::new();
                if ret_is_sret {
                    gpr_loads.push((sret_off, true));
                }
                for (i, ty) in c_args.iter().enumerate() {
                    let base = arg_buf_offs[i];
                    match ty {
                        CAbiType::Void => {}
                        CAbiType::Float => {
                            if xmm_loads.len() < 8 {
                                xmm_loads.push(base);
                            } else {
                                stack_loads.push(base);
                            }
                        }
                        CAbiType::Int
                        | CAbiType::Int32
                        | CAbiType::Bool
                        | CAbiType::Str
                        | CAbiType::Ptr
                        | CAbiType::Callback { .. } => {
                            if gpr_loads.len() < 6 {
                                gpr_loads.push((base, false));
                            } else {
                                stack_loads.push(base);
                            }
                        }
                        CAbiType::Struct(fs) => {
                            let layout = c_struct_layout(fs, 8);
                            if layout.size == 0 {
                                continue;
                            }
                            let n_qwords = layout.size.div_ceil(8).max(1);
                            let need_gpr = layout
                                .sysv_classes
                                .iter()
                                .filter(|&&c| c == SysVEightbyte::Integer)
                                .count();
                            let need_xmm = layout
                                .sysv_classes
                                .iter()
                                .filter(|&&c| c == SysVEightbyte::Sse)
                                .count();
                            if !layout.sysv_classes.is_empty()
                                && gpr_loads.len() + need_gpr <= 6
                                && xmm_loads.len() + need_xmm <= 8
                            {
                                for (eb, &cls) in layout.sysv_classes.iter().enumerate() {
                                    let qoff = base + (eb * 8) as i32;
                                    match cls {
                                        SysVEightbyte::Integer => gpr_loads.push((qoff, false)),
                                        SysVEightbyte::Sse => xmm_loads.push(qoff),
                                    }
                                }
                            } else {
                                for q in 0..n_qwords {
                                    stack_loads.push(base + (q * 8) as i32);
                                }
                            }
                        }
                    }
                }

                // Keep scratch base in R10 while setting up stack overflow and register args.
                self.mov(R10, Rsp);
                let overflow_bytes = (stack_loads.len() * 8).next_multiple_of(16) as i32;
                if overflow_bytes > 0 {
                    self.lea(Rsp, Rsp, -overflow_bytes);
                    for (slot, &qoff) in stack_loads.iter().enumerate() {
                        self.load(Rax, R10, qoff);
                        self.store(Rsp, (slot * 8) as i32, Rax);
                    }
                }
                for (xmm_i, &qoff) in xmm_loads.iter().enumerate() {
                    self.load_sd(xmm_i as u8, R10, qoff);
                }
                for (gpr_i, &(qoff, is_addr)) in gpr_loads.iter().enumerate() {
                    if is_addr {
                        self.lea(ARGUMENTS[gpr_i], R10, qoff);
                    } else {
                        self.load(ARGUMENTS[gpr_i], R10, qoff);
                    }
                }
                self.imm(Rax, xmm_loads.len() as i64);
                self.clear_upper();
                if self.has_c_callbacks {
                    self.save_cb_state();
                }
                let import_idx = self.intern_c_import(library, symbol);
                self.imm64_fixed(R11, 0);
                self.got_fixups.push(GotFixup {
                    code_offset: self.code.len() - 8,
                    import_idx,
                });
                self.bytes(&[0x41, 0xff, 0x13]); // call qword ptr [r11]
                if self.has_c_callbacks {
                    self.load_cb_state();
                }
                if overflow_bytes > 0 {
                    self.lea(Rsp, Rsp, overflow_bytes);
                }
                // Unpack C return value while scratch buffer [Rsp + sret_off] is still live.
                match &c_ret {
                    CAbiType::Void => {}
                    CAbiType::Float => {
                        self.movq_gpr_xmm(Rax, 0);
                    }
                    CAbiType::Int | CAbiType::Ptr | CAbiType::Callback { .. } => {}
                    CAbiType::Int32 => self.sign_extend_eax(),
                    CAbiType::Bool => {
                        self.bytes(&[0x84, 0xc0]); // test al, al
                        self.boolean(NOT_EQUAL);
                    }
                    CAbiType::Str => {
                        self.mov(Rdi, Rax);
                        self.call(CstrToStr);
                    }
                    CAbiType::Struct(fs) => {
                        let layout = c_struct_layout(fs, 8);
                        if layout.size <= 16 {
                            let mut gpr_ret = 0usize;
                            let mut xmm_ret = 0u8;
                            for (eb, &cls) in layout.sysv_classes.iter().enumerate() {
                                let qoff = sret_off + (eb * 8) as i32;
                                match cls {
                                    SysVEightbyte::Integer => {
                                        let src = if gpr_ret == 0 { Rax } else { Rdx };
                                        self.store(Rsp, qoff, src);
                                        gpr_ret += 1;
                                    }
                                    SysVEightbyte::Sse => {
                                        self.store_sd(Rsp, qoff, xmm_ret);
                                        xmm_ret += 1;
                                    }
                                }
                            }
                        }
                        self.lea(Rdi, Rsp, sret_off);
                        self.unmarshal_c_struct_to_clarity(fs);
                    }
                }
                for (i, x) in (6..=15).enumerate() {
                    self.load_sd(x, Rsp, i as i32 * 8);
                }
                self.mov(Rsp, Rbx);
                self.stack_reg(Rbx, true);
                if arg_bytes > 0 {
                    self.lea(Rsp, Rsp, arg_bytes);
                }
            }
            IrInst::HostStdCall {
                ref module,
                ref func,
                ref arg_kinds,
                ret_kind,
                ref args,
                ..
            } => {
                let arg_bytes = (args.len() * 8) as i32;
                if arg_bytes > 0 {
                    self.lea(Rsp, Rsp, -arg_bytes);
                    for (i, &v) in args.iter().enumerate() {
                        self.get(Rax, v);
                        self.store(Rsp, (i * 8) as i32, Rax);
                    }
                }
                let desc_off = self.intern_host_desc(module, func, ret_kind, arg_kinds);
                self.address(Rdi, desc_off);
                self.mov(Rsi, Rsp);
                self.call(HostCall);
                if arg_bytes > 0 {
                    self.lea(Rsp, Rsp, arg_bytes);
                }
            }
            IrInst::ConstFloat { .. } => return Ok(()),
            IrInst::Select {
                dst,
                cond,
                then_val,
                else_val,
            } => {
                let r = self.input(cond, Rax);
                self.test(r);
                self.select(dst, then_val, else_val, NOT_EQUAL, false);
                return Ok(());
            }
            IrInst::FloatToStr { val, .. } => self.helper(FloatToStr, &[val]),
            IrInst::ListSum {
                list,
                is_float,
                associative,
                ..
            } => self.helper(ListSum(reduction_mode(is_float, associative)), &[list]),
            IrInst::ListDot {
                lhs,
                rhs,
                len,
                is_float,
                associative,
                ..
            } => self.helper(
                ListDot(reduction_mode(is_float, associative)),
                &[lhs, rhs, len],
            ),
            IrInst::ListGet { list, idx, .. } => {
                self.get(Rax, list);
                self.load(Rax, Rax, 16);
                self.get(Rcx, idx);
                self.indexed(0x8b, Rax, Rax, Rcx, 3);
            }
            IrInst::ListSet { list, idx, val } => {
                if self.has_list_sum_cache {
                    self.get(Rax, list);
                    let inline = self.local();
                    self.bytes(&[0xf6, 0x40, 0xf0, 1]);
                    self.branch(EQUAL, inline);
                    self.imm(Rcx, 0);
                    self.store(Rax, 24, Rcx);
                    self.store(Rax, 32, Rcx);
                    self.bind(inline);
                    self.load(Rax, Rax, 16);
                } else {
                    let base = self.input(list, Rax);
                    self.load(Rax, base, 16);
                }
                let index = self.input(idx, Rcx);
                if let Home::Constant(c) = self.layout.homes[val.0 as usize]
                    && let Ok(imm) = i32::try_from(c)
                    && index != Rsp
                {
                    let i = index as u8;
                    self.bytes(&[0x48 | ((i >> 3) << 1), 0xc7, 0x04, 0xc0 | ((i & 7) << 3)]);
                    self.bytes(&imm.to_le_bytes());
                } else {
                    self.indexed(0x8d, Rax, Rax, index, 3);
                    self.get(Rcx, val);
                    self.store(Rax, 0, Rcx);
                }
            }
            IrInst::ListWeightedSum { ref terms, len, .. } => {
                self.get(Rcx, len);
                for &(list, _) in terms {
                    self.get(Rax, list);
                    self.operand(&[0x3b], Rcx, Rax, Some(0));
                    self.operand(&[0x0f, 0x4f], Rcx, Rax, Some(0));
                    self.load(Rax, Rax, 16);
                    self.stack_reg(Rax, false);
                }
                self.imm(Rax, 0);
                if !terms.is_empty() {
                    self.stack_reg(Rcx, false);
                    self.stack_reg(Rax, false);
                    for (i, &(_, weight)) in terms.iter().rev().enumerate() {
                        self.load(Rsi, Rsp, 16 + 8 * i as i32);
                        self.load(Rcx, Rsp, 8);
                        self.call(Prefix);
                        self.imm(Rcx, weight);
                        self.operand(&[0x0f, 0xaf], Rax, Rcx, None);
                        self.operand(&[1], Rax, Rsp, Some(0));
                    }
                    self.load(Rax, Rsp, 0);
                    self.lea(Rsp, Rsp, 16 + 8 * terms.len() as i32);
                }
            }
            IrInst::MatMulSum {
                a,
                b,
                rows,
                inner,
                cols,
                ..
            } => {
                self.ordered_kernel(&[rows, inner, cols, a, b], true, Self::matrix_rows);
            }
            IrInst::SimdFloatBatch {
                chains,
                steps,
                ref inputs,
                ref init_ops,
                ref body_ops,
                result_reg,
                ..
            } => {
                let mut args = vec![chains, steps];
                args.extend(inputs);
                self.ordered_kernel(&args, false, |a| {
                    a.float_chains(inputs.len(), init_ops, body_ops, result_reg)
                });
            }
            IrInst::CoupledModSum {
                modulus,
                steps,
                ref lanes,
                ..
            } => self.coupled(modulus, steps, lanes),
            IrInst::MapLen { map, .. } => {
                self.get(Rax, map);
                self.load(Rax, Rax, 0);
            }
            IrInst::MapNew { key_is_str, .. } => {
                self.imm(Rcx, 0);
                self.call(Map(key_is_str));
            }
            IrInst::MapSet {
                map,
                key,
                val,
                key_is_str,
            } => {
                if !key_is_str {
                    self.helper(MapSetWord, &[map, key, val]);
                } else {
                    self.imm(Rcx, 1);
                    self.helper(Map(true), &[map, key, val]);
                }
            }
            IrInst::MapGetOrDefault {
                map,
                key,
                default,
                key_is_str,
                ..
            } => {
                if !key_is_str {
                    self.helper(MapGetWord, &[map, key, default]);
                } else {
                    self.imm(Rcx, 2);
                    self.helper(Map(true), &[map, key, default]);
                }
            }
            IrInst::MapHas {
                map,
                key,
                key_is_str,
                ..
            }
            | IrInst::MapRemove {
                map,
                key,
                key_is_str,
            } => {
                self.imm(
                    Rcx,
                    if matches!(inst, IrInst::MapHas { .. }) {
                        3
                    } else {
                        4
                    },
                );
                self.helper(Map(key_is_str), &[map, key])
            }
            IrInst::ModLinearSum {
                init,
                mul,
                add,
                modulus,
                steps,
                ..
            } => {
                self.get(Rsi, init);
                self.get(Rcx, steps);
                let f = Recurrence { mul, add, modulus };
                let chunk = self.local();
                let serial = self.local();
                let done = self.local();
                self.immediate(Rcx, Rdi, 2_000_000);
                self.branch(LESS, serial);
                self.parallel_sum(chunk, false);
                self.jump(done);
                self.bind(serial);
                self.imm(Rdi, 0);
                self.call(chunk);
                self.jump(done);
                self.bind(chunk);
                self.jump_seed(f);
                self.mod_sum(f, modulus <= SIMD_LIMIT);
                self.bytes(&[0xc3]);
                self.bind(done);
            }
            IrInst::Nop => {}
        }
        if let Some(dst) = inst.dst() {
            self.put(dst, Rax);
        }
        Ok(())
    }

    fn select(&mut self, dst: VReg, yes: VReg, no: VReg, cc: u8, unordered: bool) {
        // MOV and loads preserve the comparison flags, including PF for NaNs.
        let (yes, no, cc) = if unordered && cc == EQUAL {
            (no, yes, NOT_EQUAL)
        } else {
            (yes, no, cc)
        };
        let y = self.input(yes, Rcx);
        let n = self.input(no, Rax);
        let out = match self.layout.homes[dst.0 as usize] {
            Home::Register(r) if r == y && !unordered => {
                self.cmov(cc ^ 1, r, n);
                return;
            }
            Home::Register(r) if r != y => r,
            _ => Rax,
        };
        self.mov(out, n);
        self.cmov(cc, out, y);
        if unordered {
            self.cmov(PARITY, out, y);
        }
        self.put(dst, out);
    }
    fn float_select_cmp(
        &mut self,
        dst: VReg,
        op: IrBinOp,
        lhs: VReg,
        rhs: VReg,
        then_val: VReg,
        else_val: VReg,
    ) {
        let (cmp_lhs, cmp_rhs, pred) = match op {
            IrBinOp::Eq => (lhs, rhs, 0u8),
            IrBinOp::Lt => (lhs, rhs, 1u8),
            IrBinOp::Lte => (lhs, rhs, 2u8),
            IrBinOp::Neq => (lhs, rhs, 4u8),
            IrBinOp::Gt => (rhs, lhs, 1u8),
            IrBinOp::Gte => (rhs, lhs, 2u8),
            _ => unreachable!(),
        };
        let a = self.xmm_input(cmp_lhs, 0);
        let b = self.xmm_input(cmp_rhs, 1);
        if !matches!(self.layout.homes[else_val.0 as usize], Home::Xmm(_)) {
            self.movapd(0, a);
            self.cmpsd(0, b, pred);
            self.movq_gpr_xmm(Rax, 0);
            self.test(Rax);
            return self.select(dst, then_val, else_val, NOT_EQUAL, false);
        }
        if self.avx {
            self.vex_scalar(0xc2, 0, a, b);
            self.bytes(&[pred]);
            let y = self.xmm_input(then_val, 1);
            let n = self.xmm_input(else_val, 1);
            let out = match self.layout.homes[dst.0 as usize] {
                Home::Xmm(d) => d,
                _ => 1,
            };
            self.vex_scalar(0x4b, out, n, y);
            self.bytes(&[0]); // VBLENDVPD mask XMM0
            self.put_xmm(dst, out);
            return;
        }
        self.movapd(0, a);
        self.cmpsd(0, b, pred); // xmm0 = all-1s mask if true, all-0s if false (NaN-exact)
        let y = self.xmm_input(then_val, 1);
        let n = self.xmm_input(else_val, 1);
        if let Home::Xmm(d) = self.layout.homes[dst.0 as usize]
            && d != n
        {
            self.movapd(d, y);
            self.xmm_op(0x66, 0x54, d, 0); // andpd d, xmm0
            self.xmm_op(0x66, 0x55, 0, n); // andnpd xmm0, n
            self.xmm_op(0x66, 0x56, d, 0); // orpd d, xmm0
            return;
        }
        self.movapd(1, y);
        self.xmm_op(0x66, 0x54, 1, 0); // andpd xmm1, xmm0
        self.xmm_op(0x66, 0x55, 0, n); // andnpd xmm0, n
        self.xmm_op(0x66, 0x56, 1, 0); // orpd xmm1, xmm0
        self.put_xmm(dst, 1);
    }
    fn float_compare(&mut self, op: IrBinOp, lhs: VReg, rhs: VReg) -> u8 {
        use IrBinOp::*;
        let (a_v, b_v) = if matches!(op, Lt | Lte) {
            (rhs, lhs)
        } else {
            (lhs, rhs)
        };
        let a = self.xmm_input(a_v, 0);
        let b = self.xmm_input(b_v, 1);
        if self.avx {
            self.vex_scalar(0x2e, a, 0, b);
        } else {
            self.xmm_op(0x66, 0x2e, a, b);
        }
        match op {
            Eq => EQUAL,
            Neq => NOT_EQUAL,
            Lt | Gt => ABOVE,
            Lte | Gte => ABOVE_EQUAL,
            _ => unreachable!(),
        }
    }
    fn indexed_disp(&mut self, op: u8, out: Reg, base: Reg, index: Reg, scale: u8, disp: i32) {
        let (d, b, i) = (out as u8, base as u8, index as u8);
        let mode = if i8::try_from(disp).is_ok() {
            0x40
        } else {
            0x80
        };
        self.bytes(&[
            0x48 | ((d >> 3) << 2) | ((i >> 3) << 1) | (b >> 3),
            op,
            mode | ((d & 7) << 3) | 4,
            (scale << 6) | ((i & 7) << 3) | (b & 7),
        ]);
        if mode == 0x40 {
            self.code.push(disp as u8);
        } else {
            self.bytes(&disp.to_le_bytes());
        }
    }
    fn indexed(&mut self, op: u8, out: Reg, base: Reg, index: Reg, scale: u8) {
        if (base as u8) & 7 == 5 {
            return self.indexed_disp(op, out, base, index, scale, 0);
        }
        let (d, b, i) = (out as u8, base as u8, index as u8);
        self.bytes(&[
            0x48 | ((d >> 3) << 2) | ((i >> 3) << 1) | (b >> 3),
            op,
            ((d & 7) << 3) | 4,
            (scale << 6) | ((i & 7) << 3) | (b & 7),
        ]);
    }
    fn helper(&mut self, label: Label, args: &[VReg]) {
        for (r, &v) in [Rdi, Rsi, Rdx].into_iter().zip(args) {
            self.get(r, v);
        }
        self.call(label);
    }

    fn input(&mut self, v: VReg, scratch: Reg) -> Reg {
        if let Home::Register(r) = self.layout.homes[v.0 as usize] {
            r
        } else {
            self.get(scratch, v);
            scratch
        }
    }
    fn immediate(&mut self, r: Reg, extension: Reg, c: i32) {
        if let Ok(small) = i8::try_from(c) {
            self.operand(&[0x83], extension, r, None);
            self.bytes(&[small as u8]);
        } else {
            self.operand(&[0x81], extension, r, None);
            self.bytes(&c.to_le_bytes());
        }
    }
    fn compare(&mut self, lhs: VReg, rhs: VReg) {
        let left = self.input(lhs, Rax);
        if let Home::Constant(c) = self.layout.homes[rhs.0 as usize]
            && let Ok(c) = i32::try_from(c)
        {
            self.immediate(left, Rdi, c); // /7
        } else {
            let right = self.input(rhs, Rcx);
            self.cmp(left, right);
        }
    }

    fn constant_division(&mut self, d: i64, remainder: bool, non_negative: bool) {
        let mut shift = d.ilog2();
        if non_negative {
            if d.count_ones() == 1 {
                if remainder {
                    if let Ok(mask) = i32::try_from(d - 1) {
                        self.bytes(&[0x48, 0x25]); // and rax, imm32
                        self.bytes(&mask.to_le_bytes());
                        return;
                    }
                    self.mov(R11, Rax);
                    self.bytes(&[0x48, 0xc1, 0xe8, shift as u8]); // shr rax, shift
                    self.mov(Rdx, Rax);
                } else {
                    self.bytes(&[0x48, 0xc1, 0xe8, shift as u8]); // shr rax, shift
                    return;
                }
            } else {
                // For 0 <= x <= 2^63 - 1 and non-power-of-two d >= 3:
                // magic = ceil(2^(64+shift)/d) < 2^64 fits in u64, and
                // unsigned (x * magic) >> (64 + shift) equals x / d exactly
                // with zero overflow add-back and zero negative correction.
                self.mov(R11, Rax);
                let divisor = d as u128;
                let mut magic = (1u128 << (64 + shift)).div_ceil(divisor);
                while shift > 0 && magic % 2 == 0 {
                    magic /= 2;
                    shift -= 1;
                }
                self.imm(Rcx, magic as i64);
                self.bytes(&[0x48, 0xf7, 0xe1]); // mul rcx (unsigned)
                if shift != 0 {
                    self.bytes(&[0x48, 0xc1, 0xea, shift as u8]); // shr rdx, shift
                }
            }
        } else {
            self.mov(R11, Rax);
            if d.count_ones() == 1 {
                self.bytes(&[0x48, 0x99]); // cqo
                self.bytes(&[0x48, 0xc1, 0xea, 64 - shift as u8]);
                self.bytes(&[0x48, 0x01, 0xc2]); // add bias for negative dividends
                self.bytes(&[0x48, 0xc1, 0xfa, shift as u8]);
            } else {
                // Round the reciprocal up. Error times |numerator| must stay
                // below the scale, even at MIN. Reduce the shift when possible.
                let divisor = d as u128;
                let mut magic = (1u128 << (64 + shift)).div_ceil(divisor);
                while shift > 0 && magic % 2 == 0 {
                    magic /= 2;
                    shift -= 1;
                }
                self.imm(Rcx, magic as i64);
                self.bytes(&[0x48, 0xf7, 0xe9]); // imul rcx
                if (magic as i64) < 0 {
                    self.bytes(&[0x4c, 0x01, 0xda]);
                }
                if shift != 0 {
                    self.bytes(&[0x48, 0xc1, 0xfa, shift as u8]);
                }
                self.mov(Rcx, R11);
                self.bytes(&[0x48, 0xc1, 0xe9, 63, 0x48, 0x01, 0xca]); // correct toward zero
            }
        }
        if remainder {
            if let Ok(small) = i32::try_from(d) {
                self.bytes(&[0x48, 0x69, 0xd2]);
                self.bytes(&small.to_le_bytes());
            } else {
                self.imm(Rcx, d);
                self.bytes(&[0x48, 0x0f, 0xaf, 0xd1]);
            }
            self.mov(Rax, R11);
            self.bytes(&[0x48, 0x29, 0xd0]);
        } else {
            self.mov(Rax, Rdx);
        }
    }

    fn binary(&mut self, out: Reg, op: IrBinOp, mut lhs: VReg, mut rhs: VReg) {
        use IrBinOp::*;

        if matches!(op, Add | Mul) && matches!(self.layout.homes[lhs.0 as usize], Home::Constant(_))
        {
            std::mem::swap(&mut lhs, &mut rhs);
        }
        let right = self.layout.homes[rhs.0 as usize];
        if op == Mul
            && let Home::Constant(c @ (3 | 5 | 9)) = right
        {
            let x = self.input(lhs, Rax);
            return self.indexed(0x8d, out, x, x, (c - 1).trailing_zeros() as u8);
        }
        if matches!(op, Add | Sub)
            && let Home::Register(x) = self.layout.homes[lhs.0 as usize]
            && out != x
        {
            match right {
                Home::Register(y) if op == Add => return self.indexed(0x8d, out, x, y, 0),
                Home::Constant(c) => {
                    let disp = if op == Sub { c.checked_neg() } else { Some(c) };
                    if let Some(d) = disp.and_then(|v| i32::try_from(v).ok()) {
                        return self.lea(out, x, d);
                    }
                }
                _ => {}
            }
        }
        let lhs_non_neg = self
            .non_negative
            .get(lhs.0 as usize)
            .copied()
            .unwrap_or(false);
        if op == Div && right == Home::Constant(2) {
            if lhs_non_neg {
                self.get(out, lhs);
                return self.operand(&[0xd1], Rbp, out, None);
            }
            let x = self.input(lhs, Rcx);
            let tmp = if out == x { Rax } else { out };
            self.mov(tmp, x);
            self.operand(&[0xc1], Rbp, tmp, None);
            self.bytes(&[63]);
            self.operand(&[1], if tmp == out { x } else { tmp }, out, None);
            return self.operand(&[0xd1], Rdi, out, None);
        }
        self.get(out, lhs);
        if let Home::Constant(c) = self.layout.homes[rhs.0 as usize] {
            if matches!(op, Div | Mod) && c >= 2 {
                return self.constant_division(c, op == Mod, lhs_non_neg);
            }
            if op == Mul && c > 0 && c.count_ones() == 1 {
                self.operand(&[0xc1], Rsp, out, None);
                return self.bytes(&[c.trailing_zeros() as u8]);
            }
            if let Ok(c) = i32::try_from(c) {
                match op {
                    Add => return self.immediate(out, Rax, c),
                    Sub => return self.immediate(out, Rbp, c),
                    Mul => {
                        self.operand(&[0x69], out, out, None);
                        return self.bytes(&c.to_le_bytes());
                    }
                    _ => {}
                }
            }
        }
        match op {
            Add | Sub | And | Or | Mul => {
                let right = self.input(rhs, Rcx);
                if op == Mul {
                    self.operand(&[0x0f, 0xaf], out, right, None);
                } else {
                    self.operand(
                        &[match op {
                            Add => 1,
                            Sub => 0x29,
                            And => 0x21,
                            Or => 9,
                            _ => unreachable!(),
                        }],
                        right,
                        out,
                        None,
                    );
                }
            }
            Div | Mod => {
                self.get(Rcx, rhs);
                self.test(Rcx);
                self.branch(EQUAL, Trap);
                let divide = self.local();
                let done = self.local();
                self.bytes(&[0x48, 0x83, 0xf9, 0xff]); // cmp rcx, -1
                self.branch(NOT_EQUAL, divide);
                if op == Mod {
                    self.imm(Rax, 0);
                } else {
                    self.bytes(&[0x48, 0xf7, 0xd8]); // neg rax
                    self.branch(0, Trap); // overflow
                }
                self.jump(done);
                self.bind(divide);
                self.bytes(&[0x48, 0x99, 0x48, 0xf7, 0xf9]); // cqo, idiv rcx
                if op == Mod {
                    self.mov(Rax, Rdx);
                }
                self.bind(done);
            }
            _ => unreachable!(),
        }
    }
    fn syscall(&mut self, number: i64) {
        self.imm(Rax, number);
        self.bytes(&[0x0f, 0x05]);
    }

    fn allocator(&mut self) {
        // Each block starts with its total size and an intrusive work/free link.
        // Free blocks are ordered by address. After an arena rewind discard the
        // entire stale suffix before bumping across any of its headers.
        self.bind(Alloc);
        self.lea(Rdi, Rdi, 23); // 16-byte header plus alignment
        self.bytes(&[0x48, 0x83, 0xe7, 0xf8]);
        let retry = self.local();
        let grow = self.local();
        let ready = self.local();
        let reuse = self.local();
        let slow = self.local();
        self.mov(Rcx, R12);
        self.operand(&[0x01], Rdi, Rcx, None);
        self.branch(BELOW, Trap);
        self.operand(&[0x3b], Rcx, R13, Some(8));
        self.branch(ABOVE, slow);
        self.bind(ready);
        // A bump after rewind can overwrite the old free list.
        self.operand(&[0xc7], Rax, R13, Some(16));
        self.bytes(&0i32.to_le_bytes());
        self.mov(Rax, R12);
        self.store(Rax, 0, Rdi);
        self.mov(R12, Rcx);
        self.bind(reuse);
        self.lea(Rax, Rax, 16);
        self.bytes(&[0xc3]);

        self.bind(slow);
        self.imm(R11, 0);
        self.bind(retry);
        self.load(Rax, R13, 16);
        let exhausted = self.local();
        self.test(Rax);
        self.branch(EQUAL, exhausted);
        self.cmp(Rax, R12);
        self.branch(ABOVE_EQUAL, exhausted);
        self.load(Rcx, Rax, 8);
        self.store(R13, 16, Rcx);
        self.load(Rcx, Rax, 0);
        self.cmp(Rcx, Rdi);
        self.branch(ABOVE_EQUAL, reuse);
        self.jump(retry);
        self.bind(exhausted);
        self.test(R11);
        self.branch(NOT_EQUAL, grow);
        // A collection cannot produce a free block as large as the allocated heap prefix.
        self.mov(Rcx, R12);
        self.operand(&[0x29], R13, Rcx, None);
        self.cmp(Rdi, Rcx);
        self.branch(ABOVE_EQUAL, grow);
        self.call(Collect);
        self.imm(R11, 1);
        self.jump(retry);
        self.bind(grow);
        self.mov(Rcx, R12);
        self.operand(&[0x01], Rdi, Rcx, None);
        self.stack_reg(Rdi, false);
        self.lea(Rdi, Rcx, 262143);
        self.immediate(Rdi, Rsp, -262144); // round brk up to 256 KiB
        self.stack_reg(Rdi, false);
        // Double committed heap on live growth (O(N) amortized GC), falling back to exact size.
        self.load(Rax, R13, 8);
        self.mov(Rcx, Rax);
        self.operand(&[0x29], R13, Rcx, None);
        self.operand(&[0x01], Rcx, Rax, None);
        self.cmp(Rdi, Rax);
        self.cmov(BELOW, Rdi, Rax);
        self.syscall(12);
        self.cmp(Rax, Rdi);
        let brk_ok = self.local();
        self.branch(EQUAL, brk_ok);
        self.load(Rdi, Rsp, 0);
        self.syscall(12);
        self.cmp(Rax, Rdi);
        self.branch(NOT_EQUAL, Trap);
        self.bind(brk_ok);
        self.store(R13, 8, Rax);
        self.stack_reg(Rdi, true);
        self.stack_reg(Rdi, true);
        self.mov(Rcx, R12);
        self.operand(&[0x01], Rdi, Rcx, None);
        self.jump(ready);
        self.collector();
    }

    fn collector(&mut self) {
        self.bind(Collect);
        let roots = [Rbx, R14, R15, Rbp, Rdi, Rsi, Rdx, R8, R9, R10];
        for r in roots {
            self.stack_reg(r, false)
        }
        // A temporary bit per heap byte validates exact payload addresses.
        // Arbitrary integers and string bytes can never forge a block header.
        self.mov(R15, R12);
        self.operand(&[0x29], R13, R15, None);
        self.bytes(&[0x49, 0xc1, 0xef, 3]); // shr r15,3
        self.imm(Rdi, 0);
        self.mov(Rsi, R15);
        self.imm(Rdx, 3);
        self.imm(R10, 0x22);
        self.imm(R8, -1);
        self.imm(R9, 0);
        self.syscall(9);
        self.test(Rax);
        self.branch(SIGN, Trap);
        self.mov(R14, Rax);
        self.lea(Rbx, R13, HEAP_START);
        let index = self.local();
        let start = self.local();
        self.bind(index);
        self.cmp(Rbx, R12);
        self.branch(ABOVE_EQUAL, start);
        self.lea(Rax, Rbx, 16);
        self.operand(&[0x29], R13, Rax, None);
        self.operand(&[0x0f, 0xab], Rax, R14, Some(0)); // bts
        self.operand(&[0x03], Rbx, Rbx, Some(0));
        self.immediate(Rbx, Rsp, -8);
        self.jump(index);

        self.bind(start);
        self.imm(R8, 0);
        self.mov(Rsi, Rsp);
        self.load(Rdx, R13, 0);
        let scan = self.local();
        let pop = self.local();
        let sweep = self.local();
        self.bind(scan);
        self.cmp(Rsi, Rdx);
        self.branch(ABOVE_EQUAL, pop);
        self.load(Rax, Rsi, 0);
        self.lea(Rsi, Rsi, 8);
        self.cmp(Rax, R12);
        self.branch(ABOVE_EQUAL, scan);
        self.mov(Rcx, Rax);
        self.operand(&[0x29], R13, Rcx, None);
        self.branch(BELOW, scan);
        self.operand(&[0x0f, 0xb3], Rcx, R14, Some(0)); // btr, enqueue once
        self.branch(ABOVE_EQUAL, scan);
        self.store(Rax, -8, R8);
        self.mov(R8, Rax);
        self.jump(scan);
        self.bind(pop);
        self.test(R8);
        self.branch(EQUAL, sweep);
        self.mov(Rsi, R8);
        self.lea(Rdx, R8, -16);
        self.operand(&[0x03], Rdx, Rdx, Some(0));
        self.load(R8, R8, -8);
        // The size tag also makes the computed end address odd.
        self.bytes(&[0xf6, 0xc2, 1]); // test dl,1
        self.branch(EQUAL, scan);
        self.load(Rdx, Rsi, 0);
        self.load(Rsi, Rsi, 16);
        self.bytes(&[0x48, 0x8d, 0x14, 0xd6]); // lea rdx,[rsi+rdx*8]
        self.jump(scan);

        self.bind(sweep);
        self.lea(Rbx, R13, HEAP_START);
        self.lea(Rdi, R13, 16);
        let block = self.local();
        let advance = self.local();
        let end = self.local();
        self.bind(block);
        self.cmp(Rbx, R12);
        self.branch(ABOVE_EQUAL, end);
        self.lea(Rax, Rbx, 16);
        self.operand(&[0x29], R13, Rax, None);
        self.operand(&[0x0f, 0xa3], Rax, R14, Some(0)); // bt
        self.branch(ABOVE_EQUAL, advance);
        let free = self.local();
        self.bytes(&[0xf6, 0x03, 1]); // test byte [rbx],1
        self.branch(EQUAL, free);
        self.operand(&[0x83], Rsp, Rbx, Some(0));
        self.bytes(&[0xf8]); // clear the tag before reuse
        self.mov(R9, Rdi);
        self.load(Rdi, Rbx, 32);
        self.load(Rsi, Rbx, 24);
        self.unmap_list();
        self.mov(Rdi, R9);
        self.bind(free);
        self.store(Rdi, 0, Rbx);
        self.lea(Rdi, Rbx, 8);
        self.bind(advance);
        self.operand(&[0x03], Rbx, Rbx, Some(0));
        self.immediate(Rbx, Rsp, -8);
        self.jump(block);
        self.bind(end);
        self.store(Rdi, 0, R8);
        self.mov(Rdi, R14);
        self.mov(Rsi, R15);
        self.syscall(11);
        for r in roots.into_iter().rev() {
            self.stack_reg(r, true)
        }
        self.bytes(&[0xc3]);
    }

    fn linux_io(&mut self, h: &RuntimeNeeds) {
        if h.clock {
            self.bind(Clock);
            self.lea(Rsp, Rsp, -16);
            self.imm(Rdi, 1);
            self.mov(Rsi, Rsp);
            self.syscall(228);
            self.test(Rax);
            self.branch(SIGN, Trap);
            self.load(Rax, Rsp, 8);
            self.load(Rsi, Rsp, 0);
            self.lea(Rsp, Rsp, 16);
            self.imm(Rcx, 1_000_000);
            self.bytes(&[0x31, 0xd2, 0x48, 0xf7, 0xf1]); // div rcx
            self.imm(Rcx, 1000);
            self.operand(&[0x0f, 0xaf], Rsi, Rcx, None);
            self.operand(&[0x01], Rsi, Rax, None);
            self.bytes(&[0xc3]);
        }
        // Write the entire Clarity string, retrying EINTR and short writes.
        if h.file_write || h.serve_http {
            self.bind(WriteAll);
            self.load(Rdx, Rsi, 0);
            self.mov(R8, Rdx);
            self.lea(Rsi, Rsi, 8);
            let write = self.local();
            let complete = self.local();
            let failed = self.local();
            self.bind(write);
            self.test(Rdx);
            self.branch(EQUAL, complete);
            self.syscall(1);
            self.immediate(Rax, Rdi, -4);
            self.branch(EQUAL, write);
            self.test(Rax);
            self.branch(LESS_EQUAL, failed);
            self.operand(&[0x01], Rax, Rsi, None);
            self.operand(&[0x29], Rax, Rdx, None);
            self.jump(write);
            self.bind(failed);
            self.imm(R8, -1);
            self.bind(complete);
            self.mov(Rax, R8);
            self.bytes(&[0xc3]);
        }
        if !h.file_read && !h.file_write {
            return;
        }
        let open = self.local();
        if h.file_write {
            self.bind(WriteFile);
            self.mov(R8, Rsi);
            self.imm(Rdx, 0x241);

            self.jump(open);
        }
        if h.file_read {
            self.bind(ReadFile);
            self.imm(Rdx, 0);
        }
        self.bind(open);
        let empty = if h.file_read { self.string("") } else { 0 };
        let error = self.local();
        let read = self.local();
        self.load(Rcx, Rdi, 0);
        self.immediate(Rcx, Rdi, 4096);
        self.branch(ABOVE_EQUAL, error);
        self.lea(Rsp, Rsp, -4096);
        self.lea(Rsi, Rdi, 8);
        self.mov(Rdi, Rsp);
        self.bytes(&[0xf3, 0xa4, 0xc6, 0x07, 0]); // rep movsb, NUL
        self.imm(Rdi, -100);
        self.mov(Rsi, Rsp);
        self.imm(R10, 0o644);
        self.syscall(257);
        self.lea(Rsp, Rsp, 4096);
        self.test(Rax);
        self.branch(SIGN, error);
        self.mov(Rdi, Rax);
        if h.file_write {
            if h.file_read {
                self.test(Rdx);
                self.branch(EQUAL, read);
            }
            self.mov(Rsi, R8);
            self.nested_call(WriteAll);
            self.syscall(3);
            self.bytes(&[0xc3]);
        }
        if h.file_read && !h.file_write {
            self.jump(read);
        }
        self.bind(error);
        if h.file_read {
            self.address(Rax, empty);
        }
        self.bytes(&[0xc3]);

        if !h.file_read {
            return;
        }
        // Grow geometrically, including for streams without a stat size.
        self.bind(read);
        self.stack_reg(Rbx, false);
        self.mov(Rbx, Rdi);
        self.imm(R10, 4096);
        self.imm(R9, 0);
        self.address(R8, empty);
        let grow = self.local();
        let more = self.local();
        let close = self.local();
        self.bind(grow);
        self.lea(Rdi, R10, 8);
        self.call(Alloc);
        self.lea(Rdi, Rax, 8);
        self.lea(Rsi, R8, 8);
        self.mov(Rcx, R9);
        self.bytes(&[0xf3, 0xa4]);
        self.mov(R8, Rax);
        self.bind(more);
        self.mov(Rdi, Rbx);
        self.lea(Rsi, R8, 8);
        self.operand(&[0x01], R9, Rsi, None);
        self.mov(Rdx, R10);
        self.operand(&[0x29], R9, Rdx, None);
        self.syscall(0);
        self.immediate(Rax, Rdi, -4);
        self.branch(EQUAL, more);
        self.test(Rax);
        self.branch(LESS_EQUAL, close);
        self.operand(&[0x01], Rax, R9, None);
        self.cmp(R9, R10);
        self.branch(BELOW, more);
        self.operand(&[0x01], R10, R10, None);
        self.branch(SIGN, Trap);
        self.jump(grow);
        self.bind(close);
        self.syscall(3);
        self.store(R8, 0, R9);
        self.mov(Rax, R8);
        self.stack_reg(Rbx, true);
        self.bytes(&[0xc3]);
    }

    fn http(&mut self) {
        self.bind(Serve);
        let fail = self.local();
        let close = self.local();
        let disconnect = self.local();
        let finish = self.local();
        for r in [Rbx, R14, R15] {
            self.stack_reg(r, false)
        }
        self.lea(Rsp, Rsp, -1024);
        self.mov(R14, Rsi);
        self.mov(Rax, Rdi);
        self.bytes(&[0x86, 0xc4, 0x66, 0x89, 0x44, 0x24, 2]); // htons(port)
        self.bytes(&[0x66, 0xc7, 0x04, 0x24, 2, 0]); // AF_INET
        self.bytes(&[0xc7, 0x44, 0x24, 4, 127, 0, 0, 1]);
        self.imm(Rax, 0);
        self.store(Rsp, 8, Rax);
        self.imm(Rdi, 2);
        self.imm(Rsi, 1);
        self.imm(Rdx, 0);
        self.syscall(41);
        self.test(Rax);
        self.branch(SIGN, fail);
        self.mov(Rbx, Rax);
        self.mov(Rdi, Rbx);
        self.store(Rsp, 16, Rsi);
        self.imm(Rdx, 2);
        self.lea(R10, Rsp, 16);
        self.imm(R8, 4);
        self.syscall(54);
        self.mov(Rsi, Rsp);
        self.imm(Rdx, 16);
        self.syscall(49);
        self.test(Rax);
        self.branch(SIGN, close);
        self.imm(Rsi, 8);
        self.syscall(50);
        self.test(Rax);
        self.branch(SIGN, close);
        self.imm(Rsi, 0);
        self.imm(Rdx, 0);
        self.syscall(43);
        self.test(Rax);
        self.branch(SIGN, close);
        self.mov(R15, Rax);
        self.mov(Rdi, R15);
        self.mov(Rsi, Rsp);
        self.imm(Rdx, 1024);
        self.syscall(0);
        self.test(Rax);
        self.branch(LESS_EQUAL, disconnect);

        let prefix = self.string("HTTP/1.1 200 OK\r\nContent-Length: ");
        let suffix = self.string("\r\nConnection: close\r\n\r\n");
        self.load(Rdi, R14, 0);
        self.call(IntToStr);
        self.address(Rdi, prefix);
        self.mov(Rsi, Rax);
        self.call(Concat);
        self.mov(Rdi, Rax);
        self.address(Rsi, suffix);
        self.call(Concat);
        self.mov(Rdi, Rax);
        self.mov(Rsi, R14);
        self.call(Concat);
        self.mov(Rsi, Rax);
        self.mov(Rdi, R15);
        self.call(WriteAll);
        self.bind(disconnect);
        self.mov(R14, Rax);
        self.mov(Rdi, R15);
        self.syscall(3);
        self.mov(Rdi, Rbx);
        self.syscall(3);
        self.jump(finish);
        self.bind(close);
        self.mov(Rdi, Rbx);
        self.syscall(3);
        self.bind(fail);
        self.imm(R14, -1);
        self.bind(finish);
        self.mov(Rax, R14);
        self.lea(Rsp, Rsp, 1024);
        for r in [R15, R14, Rbx] {
            self.stack_reg(r, true)
        }
        self.bytes(&[0xc3]);
    }

    fn trap(&mut self) {
        self.bind(Trap);
        let message = "clarity runtime trap\n";
        let error = self.string(message);
        self.imm(Rax, 1);
        self.imm(Rdi, 2);
        self.address(Rsi, error + 8);
        self.imm(Rdx, message.len() as i64);
        self.bytes(&[0x0f, 0x05]);
        self.exit(1);
    }

    fn runtime(&mut self, h: &RuntimeNeeds) {
        if h.alloc {
            self.allocator();
        }
        self.linux_io(h);
        if h.serve_http {
            self.http();
        }

        if h.print_str {
            self.bind(PrintStr);
            self.load(Rdx, Rdi, 0);
            self.lea(Rsi, Rdi, 8);
            self.imm(Rdi, 1);
            self.imm(Rax, 1);
            self.bytes(&[0x0f, 0x05]);
            let newline = self.string("\n");
            self.address(Rsi, newline + 8);
            self.imm(Rdx, 1);
            self.imm(Rax, 1);
            self.bytes(&[0x0f, 0x05, 0xc3]);
        }
        if h.bool_to_str {
            self.bind(BoolToStr);
            let yes = self.string("true");
            let no = self.string("false");
            self.address(Rax, no);
            self.address(Rcx, yes);
            self.test(Rdi);
            self.cmov(NOT_EQUAL, Rax, Rcx);
            self.bytes(&[0xc3]);
        }
        if h.str_eq {
            self.bind(StrEq);
            self.load(Rcx, Rdi, 0);
            self.load(Rax, Rsi, 0);
            self.cmp(Rcx, Rax);
            let result = self.local();
            self.branch(NOT_EQUAL, result);
            self.lea(Rdi, Rdi, 8);
            self.lea(Rsi, Rsi, 8);
            self.bytes(&[0xf3, 0xa6]); // repe cmpsb, ZF still set for empty strings
            self.bind(result);
            self.boolean(EQUAL);
            self.bytes(&[0xc3]);
        }
        if h.str_contains {
            // StrContains(rdi = haystack, rsi = needle) -> rax (0/1)
            self.bind(StrContains);
            self.load(R8, Rdi, 0);
            self.load(R9, Rsi, 0);
            let found = self.local();
            let not_found = self.local();
            let outer = self.local();
            self.test(R9);
            self.branch(EQUAL, found);
            self.cmp(R9, R8);
            self.branch(ABOVE, not_found);
            self.bytes(&[0x4d, 0x29, 0xc8]); // sub r8, r9
            self.lea(R10, Rdi, 8);
            self.lea(R11, Rsi, 8);
            self.bind(outer);
            self.mov(Rdi, R10);
            self.mov(Rsi, R11);
            self.mov(Rcx, R9);
            self.bytes(&[0xf3, 0xa6]); // repe cmpsb
            self.branch(EQUAL, found);
            self.test(R8);
            self.branch(EQUAL, not_found);
            self.lea(R8, R8, -1);
            self.lea(R10, R10, 1);
            self.jump(outer);
            self.bind(found);
            self.imm(Rax, 1);
            self.bytes(&[0xc3]);
            self.bind(not_found);
            self.imm(Rax, 0);
            self.bytes(&[0xc3]);
        }
        if h.concat {
            self.bind(Concat);
            self.mov(R8, Rdi);
            self.mov(R9, Rsi);
            self.load(R10, R8, 0);
            self.load(Rdx, R9, 0);
            self.bytes(&[0x49, 0x01, 0xd2]); // add r10, rdx
            self.lea(Rdi, R10, 8);
            self.nested_call(Alloc);
            self.store(Rax, 0, R10);
            self.lea(Rdi, Rax, 8);
            for src in [R8, R9] {
                self.load(Rcx, src, 0);
                self.lea(Rsi, src, 8);
                self.bytes(&[0xf3, 0xa4]); // rep movsb
            }
            self.bytes(&[0xc3]);
        }
        if h.print_float || h.print_int || h.int_to_str || h.float_string {
            self.integer_string(h);
        }
        if h.percent {
            self.percent();
        }
        self.lists(h);
        for (i, used) in h.maps.into_iter().enumerate() {
            if used {
                self.map_runtime(i == 1, false);
            }
        }
        for (i, used) in h.list_sum.into_iter().enumerate() {
            if used {
                self.reduction(i, false);
            }
        }
        for (i, used) in h.list_dot.into_iter().enumerate() {
            if used {
                self.reduction(i, true);
            }
        }
        if h.c_ffi_str {
            self.c_ffi_str_helpers();
        }
        if h.host_std {
            self.host_std_helpers();
        }
    }

    fn c_ffi_str_helpers(&mut self) {
        // StrToCstr(rdi = Clarity Text ptr) -> rax = NUL-terminated C string ptr.
        self.bind(StrToCstr);
        self.stack_reg(Rbx, false);
        self.stack_reg(R14, false);
        self.mov(Rbx, Rdi);
        self.load(R14, Rbx, 0);
        self.lea(Rdi, R14, 1);
        self.call(Alloc);
        self.mov(Rdi, Rax);
        self.lea(Rsi, Rbx, 8);
        self.mov(Rcx, R14);
        self.bytes(&[0xf3, 0xa4, 0xc6, 0x07, 0x00]); // rep movsb; mov byte [rdi], 0
        self.stack_reg(R14, true);
        self.stack_reg(Rbx, true);
        self.bytes(&[0xc3]);

        // CstrToStr(rdi = const char*) -> rax = Clarity Text ptr.
        self.bind(CstrToStr);
        self.stack_reg(Rbx, false);
        self.stack_reg(R14, false);
        self.mov(Rbx, Rdi);
        let null_case = self.local();
        let done = self.local();
        self.test(Rbx);
        self.branch(EQUAL, null_case);
        self.mov(Rdi, Rbx);
        self.imm(Rcx, -1);
        self.bytes(&[0x31, 0xc0, 0xf2, 0xae, 0x48, 0xf7, 0xd1]); // xor eax,eax; repne scasb; not rcx
        self.lea(R14, Rcx, -1);
        self.lea(Rdi, R14, 8);
        self.call(Alloc);
        self.store(Rax, 0, R14);
        self.lea(Rdi, Rax, 8);
        self.mov(Rsi, Rbx);
        self.mov(Rcx, R14);
        self.bytes(&[0xf3, 0xa4]); // rep movsb
        self.jump(done);
        self.bind(null_case);
        self.imm(Rdi, 8);
        self.call(Alloc);
        self.imm(Rcx, 0);
        self.store(Rax, 0, Rcx);
        self.bind(done);
        self.stack_reg(R14, true);
        self.stack_reg(Rbx, true);
        self.bytes(&[0xc3]);
    }

    fn host_std_helpers(&mut self) {
        let rt_bin = default_native_rt_bin();
        let rt_bin_off = self.intern_cstr(&rt_bin);
        let rt_arg_off = self.intern_cstr("__native-rt");
        let env_prefix = "CLARITY_RT_BIN=";
        let env_prefix_off = self.intern_cstr(env_prefix);
        let exec_err = "clarity: failed to launch native stdlib runtime\n";
        let exec_err_off = self.intern_cstr(exec_err);

        // HostEnsure(): lazily fork + exec `clarity __native-rt` over two pipes.
        self.bind(HostEnsure);
        self.load(Rax, R13, HOST_WFD);
        self.test(Rax);
        let already = self.local();
        self.branch(NOT_EQUAL, already);
        for r in [Rbx, R14, R15] {
            self.stack_reg(r, false);
        }
        self.lea(Rsp, Rsp, -48);
        // pipe2(&p2c[0], 0) at [rsp+0..8]
        self.mov(Rdi, Rsp);
        self.imm(Rsi, 0);
        self.syscall(293);
        self.test(Rax);
        self.branch(SIGN, Trap);
        // pipe2(&c2p[0], 0) at [rsp+8..16]
        self.lea(Rdi, Rsp, 8);
        self.imm(Rsi, 0);
        self.syscall(293);
        self.test(Rax);
        self.branch(SIGN, Trap);
        // fork()
        self.syscall(57);
        self.test(Rax);
        self.branch(SIGN, Trap);
        let parent = self.local();
        self.branch(NOT_EQUAL, parent);

        // Child process: wire stdin <- p2c[0], stdout <- c2p[1], close extra pipe fds.
        self.load_u32(Rdi, Rsp, 0);
        self.imm(Rsi, 0);
        self.syscall(33); // dup2(p2c[0], 0)
        self.load_u32(Rdi, Rsp, 12);
        self.imm(Rsi, 1);
        self.syscall(33); // dup2(c2p[1], 1)
        for fd_off in [0, 4, 8, 12] {
            let skip = self.local();
            self.load_u32(Rdi, Rsp, fd_off);
            self.immediate(Rdi, Rdi, 3); // cmp rdi, 3
            self.branch(LESS, skip);
            self.syscall(3); // close
            self.bind(skip);
        }
        // Locate envp from kernel entry stack saved at [R13 + 0].
        self.load(Rdx, R13, 0);
        self.load(Rax, Rdx, 0); // argc
        self.indexed_disp(0x8d, R14, Rdx, Rax, 3, 16); // lea r14, [rdx + rax*8 + 16]
        self.address(R15, rt_bin_off);
        self.mov(Rbx, R14);
        let env_loop = self.local();
        let exec_now = self.local();
        self.bind(env_loop);
        self.load(Rdi, Rbx, 0);
        self.test(Rdi);
        self.branch(EQUAL, exec_now);
        self.lea(Rbx, Rbx, 8);
        self.address(Rsi, env_prefix_off);
        self.imm(Rcx, env_prefix.len() as i64);
        self.bytes(&[0xf3, 0xa6]); // repe cmpsb
        self.branch(NOT_EQUAL, env_loop);
        // rdi now points to the value immediately after '='.
        self.load_u8(Rax, Rdi, 0);
        self.test(Rax);
        self.branch(EQUAL, env_loop);
        self.mov(R15, Rdi);
        self.bind(exec_now);
        self.store(Rsp, 16, R15);
        self.address(Rax, rt_arg_off);
        self.store(Rsp, 24, Rax);
        self.imm(Rax, 0);
        self.store(Rsp, 32, Rax);
        self.mov(Rdi, R15);
        self.lea(Rsi, Rsp, 16);
        self.mov(Rdx, R14);
        self.syscall(59); // execve(rt_bin, argv, envp)
        // execve failed: write message to stderr and exit(127) without returning to user code.
        self.imm(Rdi, 2);
        self.address(Rsi, exec_err_off);
        self.imm(Rdx, exec_err.len() as i64);
        self.syscall(1);
        self.exit(127);

        // Parent process: close child ends and save p2c[1] / c2p[0].
        self.bind(parent);
        self.load_u32(Rdi, Rsp, 0);
        self.syscall(3);
        self.load_u32(Rdi, Rsp, 12);
        self.syscall(3);
        self.load_u32(Rax, Rsp, 4);
        self.store(R13, HOST_WFD, Rax);
        self.load_u32(Rax, Rsp, 8);
        self.store(R13, HOST_RFD, Rax);
        self.lea(Rsp, Rsp, 48);
        for r in [R15, R14, Rbx] {
            self.stack_reg(r, true);
        }
        self.bind(already);
        self.bytes(&[0xc3]);

        // HostWriteRaw(rsi = buf, rdx = len): write exact bytes to HOST_WFD.
        self.bind(HostWriteRaw);
        let wloop = self.local();
        let wdone = self.local();
        self.bind(wloop);
        self.test(Rdx);
        self.branch(EQUAL, wdone);
        self.load(Rdi, R13, HOST_WFD);
        self.syscall(1);
        self.immediate(Rax, Rdi, -4); // EINTR
        self.branch(EQUAL, wloop);
        self.test(Rax);
        self.branch(LESS_EQUAL, Trap);
        self.operand(&[0x01], Rax, Rsi, None);
        self.operand(&[0x29], Rax, Rdx, None);
        self.jump(wloop);
        self.bind(wdone);
        self.bytes(&[0xc3]);

        // HostReadRaw(rsi = buf, rdx = len): read exact bytes from HOST_RFD.
        self.bind(HostReadRaw);
        let rloop = self.local();
        let rdone = self.local();
        self.bind(rloop);
        self.test(Rdx);
        self.branch(EQUAL, rdone);
        self.load(Rdi, R13, HOST_RFD);
        self.syscall(0);
        self.immediate(Rax, Rdi, -4); // EINTR
        self.branch(EQUAL, rloop);
        self.test(Rax);
        self.branch(LESS_EQUAL, Trap);
        self.operand(&[0x01], Rax, Rsi, None);
        self.operand(&[0x29], Rax, Rdx, None);
        self.jump(rloop);
        self.bind(rdone);
        self.bytes(&[0xc3]);

        // HostWriteScalar(rdi = val, rdx = byte_count in {1, 4, 8}).
        self.bind(HostWriteScalar);
        self.stack_reg(Rdi, false);
        self.mov(Rsi, Rsp);
        self.call(HostWriteRaw);
        self.stack_reg(Rdi, true);
        self.bytes(&[0xc3]);

        // HostReadScalar(rdx = byte_count in {1, 4, 8}) -> rax (zero-extended).
        self.bind(HostReadScalar);
        self.imm(Rax, 0);
        self.stack_reg(Rax, false);
        self.mov(Rsi, Rsp);
        self.call(HostReadRaw);
        self.stack_reg(Rax, true);
        self.bytes(&[0xc3]);

        // HostWriteStr(rdi = Clarity Text ptr).
        self.bind(HostWriteStr);
        self.stack_reg(Rbx, false);
        self.mov(Rbx, Rdi);
        self.load(Rdi, Rbx, 0);
        self.imm(Rdx, 4);
        self.call(HostWriteScalar);
        self.lea(Rsi, Rbx, 8);
        self.load(Rdx, Rbx, 0);
        self.call(HostWriteRaw);
        self.stack_reg(Rbx, true);
        self.bytes(&[0xc3]);

        // HostReadStr() -> rax = newly allocated Clarity Text ptr.
        self.bind(HostReadStr);
        self.stack_reg(Rbx, false);
        self.stack_reg(R14, false);
        self.imm(Rdx, 4);
        self.call(HostReadScalar);
        self.mov(R14, Rax);
        self.lea(Rdi, R14, 8);
        self.call(Alloc);
        self.mov(Rbx, Rax);
        self.store(Rbx, 0, R14);
        self.lea(Rsi, Rbx, 8);
        self.mov(Rdx, R14);
        self.call(HostReadRaw);
        self.mov(Rax, Rbx);
        self.stack_reg(R14, true);
        self.stack_reg(Rbx, true);
        self.bytes(&[0xc3]);

        // HostEncodeVal(rdi = value, rsi = HostValKind as u8).
        self.bind(HostEncodeVal);
        for r in [Rbx, R14, R15] {
            self.stack_reg(r, false);
        }
        self.mov(Rbx, Rdi);
        self.mov(R14, Rsi);
        let enc_done = self.local();
        let enc_u64 = self.local();
        let enc_str = self.local();
        let enc_list_str = self.local();
        let enc_list_u64 = self.local();
        let enc_list_list_str = self.local();
        let enc_opt = self.local();
        let enc_res = self.local();

        self.test(R14);
        self.branch(EQUAL, enc_done); // 0 = Void
        self.immediate(R14, Rdi, 4);
        self.branch(LESS, enc_u64); // 1,2,3 = Int,Float,Bool
        self.branch(EQUAL, enc_str); // 4 = Str
        self.immediate(R14, Rdi, 5);
        self.branch(EQUAL, enc_list_str); // 5 = ListStr
        self.immediate(R14, Rdi, 6);
        self.branch(EQUAL, enc_list_u64); // 6 = ListInt
        self.immediate(R14, Rdi, 7);
        self.branch(EQUAL, enc_u64); // 7 = Handle
        self.immediate(R14, Rdi, 8);
        self.branch(EQUAL, enc_list_u64); // 8 = ListHandle
        self.immediate(R14, Rdi, 9);
        self.branch(EQUAL, enc_list_list_str); // 9 = ListListStr
        self.immediate(R14, Rdi, 12);
        self.branch(LESS, enc_opt); // 10,11 = OptStr,OptInt
        self.jump(enc_res); // 12..=17 = Result*

        self.bind(enc_u64);
        self.mov(Rdi, Rbx);
        self.imm(Rdx, 8);
        self.call(HostWriteScalar);
        self.jump(enc_done);

        self.bind(enc_str);
        self.mov(Rdi, Rbx);
        self.call(HostWriteStr);
        self.jump(enc_done);

        self.bind(enc_list_str);
        self.load(R15, Rbx, 0);
        self.mov(Rdi, R15);
        self.imm(Rdx, 4);
        self.call(HostWriteScalar);
        self.load(Rbx, Rbx, 16);
        let ls_lp = self.local();
        self.bind(ls_lp);
        self.test(R15);
        self.branch(EQUAL, enc_done);
        self.load(Rdi, Rbx, 0);
        self.call(HostWriteStr);
        self.lea(Rbx, Rbx, 8);
        self.immediate(R15, Rbp, 1);
        self.jump(ls_lp);

        self.bind(enc_list_u64);
        self.load(R15, Rbx, 0);
        self.mov(Rdi, R15);
        self.imm(Rdx, 4);
        self.call(HostWriteScalar);
        self.load(Rsi, Rbx, 16);
        self.mov(Rdx, R15);
        self.bytes(&[0x48, 0xc1, 0xe2, 3]); // shl rdx, 3
        self.call(HostWriteRaw);
        self.jump(enc_done);

        self.bind(enc_list_list_str);
        self.load(R15, Rbx, 0);
        self.mov(Rdi, R15);
        self.imm(Rdx, 4);
        self.call(HostWriteScalar);
        self.load(Rbx, Rbx, 16);
        let lls_lp = self.local();
        self.bind(lls_lp);
        self.test(R15);
        self.branch(EQUAL, enc_done);
        self.load(Rdi, Rbx, 0);
        self.imm(Rsi, HostValKind::ListStr as i64);
        self.call(HostEncodeVal);
        self.lea(Rbx, Rbx, 8);
        self.immediate(R15, Rbp, 1);
        self.jump(lls_lp);

        self.bind(enc_opt);
        self.load(R15, Rbx, 0);
        self.mov(Rdi, R15);
        self.imm(Rdx, 1);
        self.call(HostWriteScalar);
        self.test(R15);
        self.branch(NOT_EQUAL, enc_done);
        self.load(Rdi, Rbx, 8);
        self.imm(Rsi, HostValKind::Int as i64);
        self.imm(Rcx, HostValKind::Str as i64);
        self.immediate(R14, Rdi, HostValKind::OptStr as i32);
        self.cmov(EQUAL, Rsi, Rcx);
        self.call(HostEncodeVal);
        self.jump(enc_done);

        self.bind(enc_res);
        self.load(R15, Rbx, 0);
        self.mov(Rdi, R15);
        self.imm(Rdx, 1);
        self.call(HostWriteScalar);
        self.load(Rdi, Rbx, 8);
        let enc_res_err = self.local();
        self.test(R15);
        self.branch(NOT_EQUAL, enc_res_err);
        // Map Result* (12..=17) -> inner kind (1,2,3,4,5,10).
        self.lea(Rsi, R14, -11);
        self.immediate(Rsi, Rdi, 6);
        self.imm(Rcx, HostValKind::OptStr as i64);
        self.cmov(EQUAL, Rsi, Rcx);
        self.call(HostEncodeVal);
        self.jump(enc_done);
        self.bind(enc_res_err);
        self.imm(Rsi, HostValKind::Str as i64);
        self.call(HostEncodeVal);

        self.bind(enc_done);
        for r in [R15, R14, Rbx] {
            self.stack_reg(r, true);
        }
        self.bytes(&[0xc3]);

        // HostDecodeVal(rdi = HostValKind as u8) -> rax = Clarity value.
        self.bind(HostDecodeVal);
        for r in [Rbx, R14, R15] {
            self.stack_reg(r, false);
        }
        self.mov(R14, Rdi);
        let dec_done = self.local();
        let dec_void = self.local();
        let dec_u64 = self.local();
        let dec_str = self.local();
        let dec_list_str = self.local();
        let dec_list_u64 = self.local();
        let dec_list_list_str = self.local();
        let dec_opt = self.local();
        let dec_res = self.local();

        self.test(R14);
        self.branch(EQUAL, dec_void);
        self.immediate(R14, Rdi, 4);
        self.branch(LESS, dec_u64);
        self.branch(EQUAL, dec_str);
        self.immediate(R14, Rdi, 5);
        self.branch(EQUAL, dec_list_str);
        self.immediate(R14, Rdi, 6);
        self.branch(EQUAL, dec_list_u64);
        self.immediate(R14, Rdi, 7);
        self.branch(EQUAL, dec_u64);
        self.immediate(R14, Rdi, 8);
        self.branch(EQUAL, dec_list_u64);
        self.immediate(R14, Rdi, 9);
        self.branch(EQUAL, dec_list_list_str);
        self.immediate(R14, Rdi, 12);
        self.branch(LESS, dec_opt);
        self.jump(dec_res);

        self.bind(dec_void);
        self.imm(Rax, 0);
        self.jump(dec_done);

        self.bind(dec_u64);
        self.imm(Rdx, 8);
        self.call(HostReadScalar);
        self.jump(dec_done);

        self.bind(dec_str);
        self.call(HostReadStr);
        self.jump(dec_done);

        self.bind(dec_list_str);
        self.imm(Rdx, 4);
        self.call(HostReadScalar);
        self.mov(R15, Rax);
        self.mov(Rdi, R15);
        self.call(ListNew);
        self.mov(Rbx, Rax);
        self.imm(R14, 0);
        let dls_lp = self.local();
        let dls_end = self.local();
        self.bind(dls_lp);
        self.cmp(R14, R15);
        self.branch(ABOVE_EQUAL, dls_end);
        self.call(HostReadStr);
        self.load(Rcx, Rbx, 16);
        self.indexed(0x89, Rax, Rcx, R14, 3); // mov [rcx + r14*8], rax
        self.lea(R14, R14, 1);
        self.jump(dls_lp);
        self.bind(dls_end);
        self.mov(Rax, Rbx);
        self.jump(dec_done);

        self.bind(dec_list_u64);
        self.imm(Rdx, 4);
        self.call(HostReadScalar);
        self.mov(R15, Rax);
        self.mov(Rdi, R15);
        self.call(ListNew);
        self.mov(Rbx, Rax);
        self.load(Rsi, Rbx, 16);
        self.mov(Rdx, R15);
        self.bytes(&[0x48, 0xc1, 0xe2, 3]); // shl rdx, 3
        self.call(HostReadRaw);
        self.mov(Rax, Rbx);
        self.jump(dec_done);

        self.bind(dec_list_list_str);
        self.imm(Rdx, 4);
        self.call(HostReadScalar);
        self.mov(R15, Rax);
        self.mov(Rdi, R15);
        self.call(ListNew);
        self.mov(Rbx, Rax);
        self.imm(R14, 0);
        let dlls_lp = self.local();
        let dlls_end = self.local();
        self.bind(dlls_lp);
        self.cmp(R14, R15);
        self.branch(ABOVE_EQUAL, dlls_end);
        self.imm(Rdi, HostValKind::ListStr as i64);
        self.call(HostDecodeVal);
        self.load(Rcx, Rbx, 16);
        self.indexed(0x89, Rax, Rcx, R14, 3);
        self.lea(R14, R14, 1);
        self.jump(dlls_lp);
        self.bind(dlls_end);
        self.mov(Rax, Rbx);
        self.jump(dec_done);

        self.bind(dec_opt);
        self.imm(Rdx, 1);
        self.call(HostReadScalar);
        self.mov(R15, Rax);
        self.imm(Rdi, 16);
        self.call(Alloc);
        self.mov(Rbx, Rax);
        self.store(Rbx, 0, R15);
        self.imm(Rcx, 0);
        self.store(Rbx, 8, Rcx);
        let dopt_end = self.local();
        self.test(R15);
        self.branch(NOT_EQUAL, dopt_end);
        self.imm(Rdi, HostValKind::Int as i64);
        self.imm(Rcx, HostValKind::Str as i64);
        self.immediate(R14, Rdi, HostValKind::OptStr as i32);
        self.cmov(EQUAL, Rdi, Rcx);
        self.call(HostDecodeVal);
        self.store(Rbx, 8, Rax);
        self.bind(dopt_end);
        self.mov(Rax, Rbx);
        self.jump(dec_done);

        self.bind(dec_res);
        self.imm(Rdx, 1);
        self.call(HostReadScalar);
        self.mov(R15, Rax);
        self.imm(Rdi, 16);
        self.call(Alloc);
        self.mov(Rbx, Rax);
        self.store(Rbx, 0, R15);
        let dres_err = self.local();
        self.test(R15);
        self.branch(NOT_EQUAL, dres_err);
        self.lea(Rdi, R14, -11);
        self.immediate(Rdi, Rdi, 6);
        self.imm(Rcx, HostValKind::OptStr as i64);
        self.cmov(EQUAL, Rdi, Rcx);
        self.call(HostDecodeVal);
        self.store(Rbx, 8, Rax);
        self.mov(Rax, Rbx);
        self.jump(dec_done);
        self.bind(dres_err);
        self.call(HostReadStr);
        self.store(Rbx, 8, Rax);
        self.mov(Rax, Rbx);

        self.bind(dec_done);
        for r in [R15, R14, Rbx] {
            self.stack_reg(r, true);
        }
        self.bytes(&[0xc3]);

        // HostCall(rdi = desc ptr, rsi = args ptr) -> rax = decoded return value.
        self.bind(HostCall);
        for r in [Rbx, R14, R15] {
            self.stack_reg(r, false);
        }
        self.mov(Rbx, Rdi);
        self.mov(R14, Rsi);
        self.call(HostEnsure);
        // Send static header [mod_len, mod, fn_len, fn, ret_kind, arg_count] in one write.
        self.load_u32(Rdx, Rbx, 0);
        self.lea(Rsi, Rbx, 4);
        self.call(HostWriteRaw);
        // r15 = pointer to arg_kinds[0]; [r15 - 2] = ret_kind; [r15 - 1] = arg_count.
        self.load_u32(Rdx, Rbx, 0);
        self.indexed_disp(0x8d, R15, Rbx, Rdx, 0, 4);
        self.load_u8(Rax, R15, -2); // ret_kind
        self.stack_reg(Rax, false);
        self.load_u8(Rax, R15, -1); // arg_count
        self.stack_reg(Rax, false);
        let arg_lp = self.local();
        let arg_done = self.local();
        self.bind(arg_lp);
        self.load(Rax, Rsp, 0);
        self.test(Rax);
        self.branch(EQUAL, arg_done);
        self.immediate(Rax, Rbp, 1);
        self.store(Rsp, 0, Rax);
        self.load_u8(Rdi, R15, 0);
        self.imm(Rdx, 1);
        self.call(HostWriteScalar);
        self.load(Rdi, R14, 0);
        self.load_u8(Rsi, R15, 0);
        self.call(HostEncodeVal);
        self.lea(R14, R14, 8);
        self.lea(R15, R15, 1);
        self.jump(arg_lp);
        self.bind(arg_done);
        self.lea(Rsp, Rsp, 8); // pop remaining counter
        self.stack_reg(R14, true); // pop ret_kind
        // Read response status byte (0 = OK, 1 = TRAP).
        self.imm(Rdx, 1);
        self.call(HostReadScalar);
        self.test(Rax);
        self.branch(NOT_EQUAL, HostTrap);
        self.mov(Rdi, R14);
        self.call(HostDecodeVal);
        for r in [R15, R14, Rbx] {
            self.stack_reg(r, true);
        }
        self.bytes(&[0xc3]);

        // HostTrap: read error string from coprocessor, write to stderr, exit(1).
        self.bind(HostTrap);
        self.call(HostReadStr);
        self.mov(Rbx, Rax);
        self.imm(Rdi, 2);
        self.lea(Rsi, Rbx, 8);
        self.load(Rdx, Rbx, 0);
        self.syscall(1);
        let nl_off = self.intern_cstr("\n");
        self.imm(Rdi, 2);
        self.address(Rsi, nl_off);
        self.imm(Rdx, 1);
        self.syscall(1);
        self.exit(1);
    }

    fn nested_call(&mut self, label: Label) {
        self.bytes(&[0x55]); // align rsp at runtime call sites
        self.call(label);
        self.bytes(&[0x5d]);
    }

    fn print_buffer(&mut self) {
        self.mov(R8, Rdi);
        self.imm(R9, 0);
        self.lea(Rsp, Rsp, -32);
        self.lea(Rsi, Rsp, 31);
        self.bytes(&[0xc6, 6, b'\n']);
    }

    fn float_string(&mut self, digit: Label, print: bool, write_line: Label) {
        self.bind(if print { PrintFloat } else { FloatToStr });
        if print {
            self.print_buffer();
        }
        let zero = self.local();
        let nan = self.local();
        let inf = self.local();
        let neg_inf = self.local();
        let finite = self.local();
        self.mov(Rax, Rdi);
        self.bytes(&[0x48, 0x0f, 0xba, 0xf0, 63]); // btr rax,63
        self.test(Rax);
        self.branch(EQUAL, zero);
        self.imm(Rcx, f64::INFINITY.to_bits() as i64);
        self.cmp(Rax, Rcx);
        self.branch(BELOW, finite);
        self.branch(ABOVE, nan);
        self.test(Rdi);
        self.branch(SIGN, neg_inf);
        for (label, text) in [(inf, "Inf"), (neg_inf, "-Inf"), (nan, "NaN"), (zero, "0")] {
            self.bind(label);
            if print {
                self.lea(Rsi, Rsi, -(text.len() as i32));
                for (i, c) in text.bytes().enumerate() {
                    self.bytes(&[0xc6, 0x46, i as u8, c]);
                }
                self.jump(write_line);
            } else {
                let off = self.string(text);
                self.address(Rax, off);
                self.bytes(&[0xc3]);
            }
        }
        self.bind(finite);
        if !print {
            self.mov(R8, Rdi);
            self.imm(Rdi, 32);
            self.nested_call(Alloc);
            self.mov(R9, Rax);
            self.mov(Rsi, Rsp);
            self.lea(Rsp, Rsp, -32);
        }
        self.mov(Rax, R8);
        self.bytes(&[0x48, 0x0f, 0xba, 0xf0, 63, 0x66, 0x48, 0x0f, 0x6e, 0xc0]);
        self.imm(Rcx, 10);
        let scaled = self.local();
        self.imm(Rdx, 9e12f64.to_bits() as i64);
        self.cmp(Rax, Rdx);
        self.branch(BELOW, scaled);
        let truncate = [0xf2, 0x48, 0x0f, 0x2c, 0xc0];
        self.bytes(&truncate);
        // Match FCVTZS saturation for magnitudes outside signed i64.
        self.test(Rax);
        self.imm(Rdx, i64::MAX);
        self.cmov(SIGN, Rax, Rdx);
        self.jump(digit);
        self.bind(scaled);
        for (number, op) in [(1e6f64, 0x59), (0.5, 0x58)] {
            self.imm(Rdx, number.to_bits() as i64);
            self.bytes(&[0x66, 0x48, 0x0f, 0x6e, 0xca, 0xf2, 0x0f, op, 0xc1]);
        }
        self.bytes(&truncate);
        // Consume six digits from the right, skipping trailing fractional zeros.
        self.mov(Rdi, Rsi);
        self.imm(R10, 6);
        let fraction = self.local();
        self.bind(fraction);
        let skip = self.local();
        let write = self.local();
        self.bytes(&[0x31, 0xd2, 0x48, 0xf7, 0xf1]);
        self.test(Rdx);
        self.branch(NOT_EQUAL, write);
        self.cmp(Rdi, Rsi);
        self.branch(EQUAL, skip);
        self.bind(write);
        self.lea(Rsi, Rsi, -1);
        self.bytes(&[0x80, 0xc2, b'0', 0x88, 0x16]);
        self.bind(skip);
        self.immediate(R10, Rbp, 1);
        self.branch(NOT_EQUAL, fraction);
        self.cmp(Rdi, Rsi);
        self.branch(EQUAL, digit);
        self.lea(Rsi, Rsi, -1);
        self.bytes(&[0xc6, 0x06, b'.']);
        self.jump(digit);
    }

    fn integer_string(&mut self, h: &RuntimeNeeds) {
        let digit = self.local();
        let write_line = self.local();
        if h.print_float {
            self.float_string(digit, true, write_line);
        }
        if h.float_string {
            self.float_string(digit, false, write_line);
        }
        let magnitude = self.local();
        if h.print_int {
            self.bind(PrintInt);
            self.print_buffer();
            if h.int_to_str {
                self.jump(magnitude);
            }
        }
        if h.int_to_str {
            self.bind(IntToStr);
            self.mov(R8, Rdi);
            self.imm(Rdi, 32);
            self.nested_call(Alloc);
            self.mov(R9, Rax);
            self.mov(Rsi, Rsp);
            self.lea(Rsp, Rsp, -32);
        }
        self.bind(magnitude);
        self.mov(Rax, R8);
        self.imm(Rcx, 10);
        self.test(Rax);
        self.branch(NOT_SIGN, digit);
        self.bytes(&[0x48, 0xf7, 0xd8]); // unsigned magnitude, including 2^63
        self.bind(digit);
        self.bytes(&[0x31, 0xd2, 0x48, 0xf7, 0xf1]); // xor edx, edx, div rcx
        self.bytes(&[0x80, 0xc2, b'0']);
        self.lea(Rsi, Rsi, -1);
        self.bytes(&[0x88, 0x16]); // mov [rsi], dl
        self.test(Rax);
        self.branch(NOT_EQUAL, digit);
        let copy = self.local();
        self.test(R8);
        self.branch(NOT_SIGN, copy);
        self.lea(Rsi, Rsi, -1);
        self.bytes(&[0xc6, 0x06, b'-']);
        self.bind(copy);
        if h.print_float {
            self.bind(write_line);
        }
        self.lea(Rcx, Rsp, 32);
        self.bytes(&[0x48, 0x29, 0xf1]); // sub rcx, rsi
        let string = self.local();
        if h.print_int || h.print_float {
            if h.int_to_str || h.float_string {
                self.test(R9);
                self.branch(NOT_EQUAL, string);
            }
            self.mov(Rdx, Rcx);
            self.imm(Rdi, 1);
            self.syscall(1);
            self.lea(Rsp, Rsp, 32);
            self.bytes(&[0xc3]);
        }
        if !h.int_to_str && !h.float_string {
            return;
        }
        self.bind(string);
        self.store(R9, 0, Rcx);
        self.lea(Rdi, R9, 8);
        self.bytes(&[0xf3, 0xa4]);
        self.lea(Rsp, Rsp, 32);
        self.mov(Rax, R9);
        self.bytes(&[0xc3]);
    }

    fn percent(&mut self) {
        self.bind(Percent);
        // Accumulate 100*val + 50 +/- val*rate as a signed 128-bit numerator.
        self.mov(R10, Rdx);
        self.imm(Rcx, 100);
        self.mov(Rax, Rdi);
        self.bytes(&[0x48, 0xf7, 0xe9]); // imul rcx
        self.bytes(&[0x48, 0x83, 0xc0, 50, 0x48, 0x83, 0xd2, 0]); // add, adc
        self.mov(R8, Rax);
        self.mov(R9, Rdx);
        self.mov(Rax, Rdi);
        self.bytes(&[0x48, 0xf7, 0xee]); // imul rsi
        let add = self.local();
        self.test(R10);
        self.branch(EQUAL, add);
        self.bytes(&[0x48, 0xf7, 0xd8, 0x48, 0x83, 0xd2, 0, 0x48, 0xf7, 0xda]); // negate rdx:rax
        self.bind(add);
        self.bytes(&[0x4c, 0x01, 0xc0, 0x4c, 0x11, 0xca]); // add rax, r8, adc rdx, r9
        // Reduce the high word modulo 100 into 0..99. This shifts the quotient
        // by a multiple of 2^64, so unsigned div floors even negative inputs
        // and returns the low 64 bits without a hardware divide overflow.
        self.mov(R8, Rax);
        self.mov(Rax, Rdx);
        self.bytes(&[0x48, 0x99, 0x48, 0xf7, 0xf9]); // cqo, idiv rcx
        self.lea(R9, Rdx, 100);
        self.test(Rdx);
        self.cmov(SIGN, Rdx, R9);
        self.mov(Rax, R8);
        self.bytes(&[0x48, 0xf7, 0xf1, 0xc3]); // div rcx, ret
    }

    // RSI and RDX walk the two data arrays. RCX counts remaining elements.
    fn reduction(&mut self, mode: usize, dot: bool) {
        let float = mode != 0;
        self.bind(if dot { ListDot(mode) } else { ListSum(mode) });
        self.load(Rcx, Rdi, 0);
        if dot {
            self.cmp(Rcx, Rdx);
            self.cmov(GREATER, Rcx, Rdx);
            self.load(Rax, Rsi, 0);
            self.cmp(Rcx, Rax);
            self.cmov(GREATER, Rcx, Rax);
            self.load(Rdx, Rsi, 16);
        }
        self.load(Rsi, Rdi, 16);
        if !float && !dot {
            // A mapped list has room for a prefix cache in its old inline
            // storage. ListSet clears both words before mutating an element.
            self.bytes(&[0xf6, 0x47, 0xf0, 1]);
            self.branch(EQUAL, Prefix);
            self.load(Rax, Rdi, 24);
            self.operand(&[0x29], Rax, Rcx, None);
            self.indexed(0x8d, Rsi, Rsi, Rax, 3);
            self.stack_reg(Rdi, false);
            self.call(Prefix);
            self.stack_reg(Rdi, true);
            self.operand(&[3], Rax, Rdi, Some(32));
            self.load(Rcx, Rdi, 0);
            self.store(Rdi, 24, Rcx);
            self.store(Rdi, 32, Rax);
            self.bytes(&[0xc3]);
            self.bind(Prefix);
        }
        if mode != 1 {
            let serial = self.local();
            let chunk = self.local();
            self.immediate(Rcx, Rdi, 262144);
            self.branch(LESS, serial);
            self.parallel_sum(chunk, float);
            self.bytes(&[0xc3]);
            self.bind(chunk);
            self.indexed(0x8d, Rsi, Rsi, Rdi, 3);
            if dot {
                self.indexed(0x8d, Rdx, Rdx, Rdi, 3);
            }
            self.bind(serial);
        }
        self.imm(Rax, 0);
        self.bytes(&[0x66, 0x0f, 0xef, 0xc0]);
        let done = self.local();
        self.test(Rcx);
        self.branch(LESS_EQUAL, done);
        if mode != 1 {
            let scalar = self.local();
            let narrow = self.local();
            self.require_feature(if dot && !float { AVX512DQ } else { AVX512F }, narrow);
            self.immediate(Rcx, Rdi, 32);
            self.branch(BELOW, narrow);
            self.vector_reduction(float, dot, true);
            self.jump(scalar);
            self.bind(narrow);
            if float || !dot {
                self.require_feature(AVX2, scalar);
                self.immediate(Rcx, Rdi, 16);
                self.branch(BELOW, scalar);
                self.vector_reduction(float, dot, false);
            }
            self.bind(scalar);
        }
        let tail = self.local();
        let body = self.local();
        self.immediate(Rcx, Rdi, 4);
        self.branch(BELOW, tail);
        self.bind(body);
        if dot && float {
            for i in 0..4 {
                self.load_sd(i + 1, Rsi, 8 * i as i32);
                self.bytes(&[0xf2, 0x0f, 0x59, 0x4a + 8 * i, 8 * i]);
            }
        }
        for i in 0..4 {
            match (float, dot) {
                (true, true) => self.bytes(&[0xf2, 0x0f, 0x58, 0xc1 + i]),
                (true, false) => self.bytes(&[0xf2, 0x0f, 0x58, 0x46, 8 * i]),
                (false, true) => self.bytes(&[
                    0x4c,
                    0x8b,
                    0x46,
                    8 * i,
                    0x4c,
                    0x0f,
                    0xaf,
                    0x42,
                    8 * i,
                    0x4c,
                    0x01,
                    0xc0,
                ]),
                (false, false) => self.bytes(&[0x48, 0x03, 0x46, 8 * i]),
            }
        }
        self.immediate(Rsi, Rax, 32);
        if dot {
            self.immediate(Rdx, Rax, 32);
        }
        self.immediate(Rcx, Rbp, 4);
        self.immediate(Rcx, Rdi, 4);
        self.branch(ABOVE_EQUAL, body);
        self.bind(tail);
        self.test(Rcx);
        self.branch(EQUAL, done);
        let last = self.local();
        self.bind(last);
        match (float, dot) {
            (true, true) => self.bytes(&[
                0xf2, 0x0f, 0x10, 0x0e, 0xf2, 0x0f, 0x59, 0x0a, 0xf2, 0x0f, 0x58, 0xc1,
            ]),
            (true, false) => self.bytes(&[0xf2, 0x0f, 0x58, 0x06]),
            (false, true) => {
                self.bytes(&[0x4c, 0x8b, 0x06, 0x4c, 0x0f, 0xaf, 0x02, 0x4c, 0x01, 0xc0])
            }
            (false, false) => self.bytes(&[0x48, 0x03, 0x06]),
        }
        self.immediate(Rsi, Rax, 8);
        if dot {
            self.immediate(Rdx, Rax, 8);
        }
        self.immediate(Rcx, Rbp, 1);
        self.branch(NOT_EQUAL, last);
        self.bind(done);
        if float {
            self.movq_gpr_xmm(Rax, 0);
        }
        self.bytes(&[0xc3]);
    }

    fn vector_reduction(&mut self, float: bool, dot: bool, wide: bool) {
        let lanes = if wide { 8 } else { 4 };
        let add = if float { 0x58 } else { 0xd4 };
        for i in 0..4 {
            self.bytes(&[0xc5, 0xfd - 8 * i, 0xef, 0xc0 + 9 * i]);
        }
        let body = self.local();
        self.align_loop();
        self.bind(body);
        for i in 0..4 {
            if dot {
                if wide {
                    self.bytes(&[0x62, 0xf1, 0xfd, 0x48, 0x10, 0x66, i]);
                    let (map, op) = if float { (0xf1, 0x59) } else { (0xf2, 0x40) };
                    self.bytes(&[0x62, map, 0xdd, 0x48, op, 0x62, i]);
                    self.bytes(&[0x62, 0xf1, 0xfd - 8 * i, 0x48, add, 0xc4 + 8 * i]);
                } else {
                    self.bytes(&[
                        0xc5,
                        0xfd,
                        0x10,
                        0x66,
                        32 * i,
                        0xc5,
                        0xdd,
                        0x59,
                        0x62,
                        32 * i,
                    ]);
                    self.bytes(&[0xc5, 0xfd - 8 * i, add, 0xc4 + 8 * i]);
                }
            } else if wide {
                self.bytes(&[0x62, 0xf1, 0xfd - 8 * i, 0x48, add, 0x46 + 8 * i, i]);
            } else {
                self.bytes(&[0xc5, 0xfd - 8 * i, add, 0x46 + 8 * i, 32 * i]);
            }
        }
        self.immediate(Rsi, Rax, 32 * lanes);
        if dot {
            self.immediate(Rdx, Rax, 32 * lanes);
        }
        self.immediate(Rcx, Rbp, 4 * lanes);
        self.immediate(Rcx, Rdi, 4 * lanes);
        self.branch(ABOVE_EQUAL, body);
        for i in 1..4 {
            if wide {
                self.bytes(&[0x62, 0xf1, 0xfd, 0x48, add, 0xc0 + i]);
            } else {
                self.bytes(&[0xc5, 0xfd, add, 0xc0 + i]);
            }
        }
        self.lea(Rsp, Rsp, -64);
        if wide {
            self.bytes(&[0x62, 0xf1, 0xfd, 0x48, 0x11, 0x04, 0x24]);
        } else {
            self.bytes(&[0xc5, 0xfd, 0x11, 0x04, 0x24]);
        }
        self.bytes(&[0xc5, 0xf8, 0x77]);
        if !float {
            self.movq_gpr_xmm(Rax, 0);
        }
        for i in 1..lanes {
            if float {
                self.bytes(&[0xf2, 0x0f, 0x58, 0x44, 0x24, 8 * i as u8]);
            } else {
                self.bytes(&[0x48, 0x03, 0x44, 0x24, 8 * i as u8]);
            }
        }
        self.lea(Rsp, Rsp, 64);
    }

    fn unmap_list(&mut self) {
        self.bytes(&[0x48, 0xc1, 0xe6, 3]);
        self.lea(Rsi, Rsi, 4095);
        self.immediate(Rsi, Rsp, -4096);
        self.syscall(11);
        self.test(Rax);
        self.branch(SIGN, Trap);
    }

    fn lists(&mut self, h: &RuntimeNeeds) {
        if h.list_new {
            self.bind(ListNew);
            self.mov(R8, Rdi);
            self.bytes(&[0x48, 0xc1, 0xe7, 3]); // shl rdi, 3
            self.lea(Rdi, Rdi, 24);
            self.imm(Rax, 40);
            self.cmp(Rdi, Rax);
            self.cmov(BELOW, Rdi, Rax);
            self.nested_call(Alloc);
            self.store(Rax, 0, R8);
            self.store(Rax, 8, R8);
            self.lea(Rcx, Rax, 24);
            self.store(Rax, 16, Rcx);
            self.bytes(&[0xc3]);
        }
        if h.list_take {
            self.bind(ListTake);
            // Inline list data is an interior pointer. Keep its owner rooted.
            self.stack_reg(Rdi, false);
            self.load(R9, Rdi, 16);
            self.load(Rdi, Rdi, 0);
            self.cmp(Rdi, Rsi);
            self.cmov(GREATER, Rdi, Rsi);
            self.imm(Rcx, 0);
            self.test(Rdi);
            self.cmov(SIGN, Rdi, Rcx);
            self.call(ListNew);
            self.stack_reg(Rdi, true);
            self.load(Rcx, Rax, 0);
            self.load(Rdi, Rax, 16);
            self.mov(Rsi, R9);
            self.bytes(&[0xf3, 0x48, 0xa5, 0xc3]); // rep movsq, ret
        }
        if !h.list_append {
            return;
        }
        self.bind(ListAppend);
        self.mov(R8, Rdi);
        self.mov(R9, Rsi);
        self.load(R10, R8, 0);
        self.load(Rcx, R8, 8);
        self.mov(R11, Rcx);
        self.bytes(&[0x48, 0x01, 0xc9]); // double capacity
        self.imm(Rax, 16);
        self.cmp(Rcx, Rax);
        self.cmov(BELOW, Rcx, Rax);
        self.store(R8, 8, Rcx);
        self.mov(Rdi, Rcx);
        self.bytes(&[0x48, 0xc1, 0xe7, 3]);
        let heap = self.local();
        let fresh_mmap = self.local();
        let copy = self.local();
        let append = self.local();
        self.immediate(Rdi, Rdi, 16384);
        self.branch(BELOW, heap);
        // Existing mmap-backed lists grow via mremap(MREMAP_MAYMOVE) with zero copy or page refault.
        self.bytes(&[0x41, 0xf6, 0x40, 0xf0, 1]); // test byte [r8-16], 1
        self.branch(EQUAL, fresh_mmap);
        for r in [R8, R9, R10] {
            self.stack_reg(r, false);
        }
        self.mov(Rdx, Rdi);
        self.lea(Rdx, Rdx, 4095);
        self.immediate(Rdx, Rsp, -4096);
        self.mov(Rsi, R11);
        self.bytes(&[0x48, 0xc1, 0xe6, 3]);
        self.lea(Rsi, Rsi, 4095);
        self.immediate(Rsi, Rsp, -4096);
        self.load(Rdi, R8, 16);
        self.imm(R10, 1); // MREMAP_MAYMOVE
        self.syscall(25);
        self.test(Rax);
        self.branch(SIGN, Trap);
        for r in [R10, R9, R8] {
            self.stack_reg(r, true);
        }
        self.store(R8, 16, Rax);
        self.store(R13, REWIND_FLOOR, R12);
        self.jump(append);
        self.bind(fresh_mmap);
        for r in [R8, R9, R10] {
            self.stack_reg(r, false);
        }
        self.mov(Rsi, Rdi);
        self.lea(Rsi, Rsi, 4095);
        self.immediate(Rsi, Rsp, -4096);
        self.imm(Rdi, 0);
        self.imm(Rdx, 3);
        self.imm(R10, 0x22);
        self.imm(R8, -1);
        self.imm(R9, 0);
        self.syscall(9);
        self.test(Rax);
        self.branch(SIGN, Trap);
        for r in [R10, R9, R8] {
            self.stack_reg(r, true);
        }
        // Bit zero of the aligned block size tags an mmap-backed list.
        self.operand(&[0x83], Rcx, R8, Some(-16)); // or qword [r8-16],1
        self.bytes(&[1]);
        self.store(R13, REWIND_FLOOR, R12);
        self.jump(copy);
        self.bind(heap);
        self.nested_call(Alloc);
        self.bind(copy);
        self.load(Rsi, R8, 16);
        self.store(R8, 16, Rax);
        self.mov(Rdi, Rax);
        self.mov(Rcx, R10);
        self.bytes(&[0xf3, 0x48, 0xa5]);
        self.bind(append);
        // Reset only after copying, since inline elements may occupy both words.
        self.bytes(&[0x31, 0xc0]);
        self.store(R8, 24, Rax);
        self.store(R8, 32, Rax);
        self.load(Rax, R8, 16);
        self.bytes(&[0x4e, 0x89, 0x0c, 0xd0]); // mov [rax+r10*8], r9
        self.lea(R10, R10, 1);
        self.store(R8, 0, R10);
        self.bytes(&[0xc3]);
    }
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;
    use crate::ast::Target;

    // A concurrent fork can inherit an ELF writer until exec, causing ETXTBSY
    // even after the creating thread has closed its own file descriptor.
    pub static SPAWN: std::sync::Mutex<()> = std::sync::Mutex::new(());

    pub const EXPECTED: &str = "pct=100 total=2000 quarter=Q4 steps=4 top=5 receipt=[AUDIT:quote] subtotal=2500 discount=20% total=2000\n";

    pub fn example() -> IrProgram {
        let path = std::path::Path::new("examples/formal-verification");
        let (_, checked) = crate::compile_path(path, &[Target::Rust]).unwrap();
        crate::ir::lower_program(&checked).unwrap()
    }

    pub fn source(src: &str) -> IrProgram {
        let (_, checked) = crate::compile_source("backend.clarity", src, &[Target::Rust]).unwrap();
        crate::ir::lower_program(&checked).unwrap()
    }

    fn saves_arena(f: &IrFunction) -> bool {
        super::reclaimable(f, &Layout::allocate(f, false).uses)
    }

    pub fn print_42(reuse: bool) -> IrProgram {
        let mut ir = source(
            r#"function main() {
            let x = 42
            print("{x}")
        }"#,
        );
        if reuse {
            let insts = &mut ir.functions[0].blocks[0].insts;
            let print = insts
                .iter()
                .position(|i| matches!(i, IrInst::Print { .. }))
                .unwrap();
            insts.insert(print + 1, insts[print].clone());
        }
        ir
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn native_integer_print_respects_shared_strings() {
        for (reuse, expected) in [(false, "42\n"), (true, "42\n42\n")] {
            let ir = print_42(reuse);
            assert_eq!(saves_arena(&ir.functions[0]), reuse);
            let compiled = compile_x86_64(&ir).unwrap();
            let out = execute(&crate::backend::elf::emit_elf64(&compiled, None));
            assert_eq!(out.status.code(), Some(0));
            assert_eq!(out.stdout, expected.as_bytes());
        }
    }

    pub fn integer_lines() -> (IrProgram, &'static [u8]) {
        let ir = source(
            r#"function main() {
            let zero = 0
            let pos = 42
            let neg = -1
            let max = 9223372036854775807
            let min = -9223372036854775807 - 1
            print("{zero}")
            print("{pos}")
            print("{neg}")
            print("{max}")
            print("{min}")
        }"#,
        );
        (
            ir,
            b"0\n42\n-1\n9223372036854775807\n-9223372036854775808\n",
        )
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn native_integer_lines() {
        let (ir, expected) = integer_lines();
        assert!(!saves_arena(&ir.functions[0]));
        let compiled = compile_x86_64(&ir).unwrap();
        let out = execute(&crate::backend::elf::emit_elf64(&compiled, None));
        assert_eq!(out.status.code(), Some(0));
        assert_eq!(out.stdout, expected);
    }

    pub fn runtime_cases() -> IrProgram {
        source(
            r#"
public capability Label {
    function title() returns Text
    function tag(msg: Text) returns Text
}

function sum(a: Integer, b: Integer, c: Integer, d: Integer, e: Integer, f: Integer, g: Integer) returns Integer {
    return a + b + c + d + e + f + g
}

function main() {
    let minInt = -9223372036854775807 - 1
    let half = -1 minus 50 percent rounded to nearest
    let below = -1 minus 49 percent rounded to nearest
    let huge = minInt minus 50 percent rounded to nearest
    let up = -5 plus 20 percent rounded to nearest
    let remainder = -17 % 5
    let quotient = -17 / 5
    print("{minInt} {half} {below} {huge} {up} {remainder} {quotient}")
    mutable xs: List of Integer = []
    for each i from 0 to 10000 {
        append i to xs
    }
    let head = from xs take 2
    let last = xs[9999] or default -1
    let missing = head[2] or default -2
    let negative = xs[-1] or default -3
    let second = head[1] or default -4
    print("{size of xs} {last} {size of head} {second} {missing} {negative}")
    let prefix = "café"
    provide {
        Label: {
            function title() returns Text { return prefix }
            function tag(msg: Text) returns Text { return "{prefix}:{msg}" }
        }
    } {
        let label = Label.tag("ok")
        let same = label == "café:ok"
        let different = label != "café:no"
        let equal = label == "café:no"
        let name = Label.title()
        let total = sum(1, 2, 3, 4, 5, 6, 7)
        print("{label} {name} {same} {different} {equal} {total}")
    }
}
"#,
        )
    }

    pub const RUNTIME_OUTPUT: &str = concat!(
        "-9223372036854775808 0 -1 -4611686018427387904 -6 -2 -3\n",
        "10000 9999 2 1 -2 -3\n",
        "café:ok café true true false 28\n"
    );

    pub const DECIMAL_LOOP: &str = r#"
pure function decimalLoop(n: Integer) returns Decimal {
    mutable x = 1.0
    mutable i = 0
    while i < n {
        set x to x * 2.0 + 0.125
        set i to i + 1
    }
    return x
}
function main() {
    print("{decimalLoop(4)}")
}
"#;

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn feature_dispatch_without_heap() {
        let ir = source(&DECIMAL_LOOP.replace(
            r#"print("{decimalLoop(4)}")"#,
            r#"if decimalLoop(4) == 17.875 { print("ok") }"#,
        ));
        let bin = compile_x86_64(&ir).unwrap();
        assert!(bin.code.windows(2).any(|w| w == [0x0f, 0xa2]));
        assert_eq!(bin.code.windows(2).filter(|w| *w == [0x0f, 5]).count(), 3);
        for compiled in [bin, compile_with_cpu(&ir, |a| a.imm(R9, 0)).unwrap()] {
            let out = execute(&crate::backend::elf::emit_elf64(&compiled, None));
            assert!(out.status.success());
            assert_eq!(out.stdout, b"ok\n");
        }
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn native_decimal_loop() {
        let ir = source(DECIMAL_LOOP);
        let f = ir
            .functions
            .iter()
            .find(|f| f.name == "decimalLoop")
            .unwrap();
        assert_eq!(Layout::allocate(f, false).spills, 0);
        let compiled = compile_x86_64(&ir).unwrap();
        let out = execute(&crate::backend::elf::emit_elf64(&compiled, None));
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, b"17.875\n");
    }

    #[test]
    fn signed_half_in_place() {
        let mut a = Asm::default();
        a.layout.homes = vec![Home::Register(Rbx), Home::Constant(2)];
        a.binary(Rbx, IrBinOp::Div, VReg(0), VReg(1));
        assert_eq!(
            a.code,
            [
                0x48, 0x89, 0xd8, // mov rax,rbx
                0x48, 0xc1, 0xe8, 63, // shr rax,63
                0x48, 0x01, 0xc3, // add rbx,rax
                0x48, 0xd1, 0xfb, // sar rbx,1
            ]
        );
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    fn has_parity_select(code: &[u8]) -> bool {
        code.windows(14).any(|w| {
            let at = if w[8] == 0x89 { 10 } else { 7 };
            w[1] == 0xf7
                && w[3..7] == [1, 0, 0, 0]
                && w[at + 1] == 0x0f
                && matches!(w[at + 2], 0x44 | 0x45)
        })
    }

    pub fn growth_cases() -> (IrProgram, String) {
        let mut src = String::from(
            r#"function main() {
            mutable xs: List of Integer = []
            for each i from 0 to 500 {
                append i to xs
            }
            print("{size of xs} {sum of xs}")
        "#,
        );
        let mut expected = String::from("500 124750\n");
        for n in [0, 1, 7, 8, 15, 16, 31, 32, 33, 64, 127, 256, 1000] {
            let text: String = (0..n).map(|i| (b'a' + (i % 26) as u8) as char).collect();
            src.push_str(&format!(
                r#"let t{n} = "{text}"
                print("!{{t{n}}}?")
            "#
            ));
            expected.push_str(&format!("!{text}?\n"));
        }
        src.push('}');
        (source(&src), expected)
    }

    #[test]
    fn aligned_avx_sums() {
        let mut asm = Asm::default();
        asm.reduction(0, false);
        let header = asm
            .code
            .windows(4)
            .position(|w| w == [0xc5, 0xfd, 0xd4, 0x46])
            .unwrap();
        assert_eq!(header % 32, 0);
    }

    pub fn mapped_lists(rounds: usize) -> IrProgram {
        source(
            &r#"function labels(seed: Integer) returns List of Text {
            mutable xs: List of Text = []
            append "kept={seed}" to xs
            for each i from 1 to 2048 {
                append "filler" to xs
            }
            return xs
        }
        function main() {
            let kept = labels(42)
            mutable count = 0
            for each i from 0 to ROUNDS {
                let tmp = labels(i)
                set count to count + size of tmp
            }
            let first = kept[0] or default "missing"
            print("{first} {count}")
        }"#
            .replace("ROUNDS", &rounds.to_string()),
        )
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn mapped_lists_are_traced_and_collected() {
        let mut compiled = compile_x86_64(&mapped_lists(200)).unwrap();
        let out = limited(&mut compiled, 2);
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, b"kept=42 409600\n");
    }

    pub fn prefix_growth() -> (IrProgram, String) {
        let ir = source(
            r#"function main() {
            mutable xs: List of Integer = []
            for each i from 0 to 2048 {
                append 1 to xs
            }
            print("{sum of xs} {sum of xs}")
            append 5 to xs
            print("{sum of xs}")
            for each i from 0 to 33 {
                append 2 to xs
            }
            print("{sum of xs} {sum of xs}")
        }"#,
        );
        (ir, "2048 2048\n2053\n2119 2119\n".into())
    }

    pub fn large_growth() -> (IrProgram, String) {
        let mut ir = source(
            r#"function main() {
            mutable xs: List of Integer = []
            mutable s = 1234567
            mutable i = 0
            while i < 100000 {
                set s to (s * 1103515245 + 12345) % 1000003
                append s to xs
                set i to i + 1
            }
            mutable total = 0
            mutable r = 0
            while r < 3 {
                let v = r % 7
                append v to xs
                set total to total + (sum of xs)
                set r to r + 1
            }
            print("{size of xs} {total}")
            let mid = xs[65536] or default 0
            let last = xs[99999] or default 0
            print("{mid} {last}")
        }"#,
        );
        crate::ir::opt::optimize_program(&mut ir, crate::formal::smt::SolverMode::Builtin);
        (ir, "100003 150040271365\n684689 135042\n".into())
    }

    pub fn rotated_loops(stride: i32) -> IrProgram {
        let src = r#"
pure function light(n: Integer) returns Decimal {
    mutable x = 0.5
    mutable i = 0
    while i < n {
        if x < 1.0 {
            set x to x + 0.75
        } else {
            set x to x - 0.5
        }
        set i to i + STEP
    }
    return x
}
pure function mix(n: Integer) returns Decimal {
    mutable x = 0.5
    mutable acc = 0.0
    mutable i = n
    while i < 49999999 {
        if x < 1.0 {
            set x to (x + 0.75) * 0.75
        } else {
            set x to (x - 0.5) * 0.875
        }
        set acc to acc + x
        set i to i + STEP
    }
    return acc
}
pure function branchy(n: Integer, seed: Integer) returns Integer {
    mutable x = seed
    mutable acc = 0
    mutable i = n
    while i < 50000000 {
        if (x % 2) == 0 {
            set x to (x / 2) + 17
        } else {
            set x to (x * 3) + 5
        }
        if x > 1000000 {
            set x to x - 999983
        }
        set acc to acc + x
        set i to i + STEP
    }
    return acc
}
function main() {
    print("{light(LIGHT)} {mix(MIX)} {branchy(BRANCH, 27)} {branchy(LAST, 333333)}")
}
"#;
        // Stride two preserves the simple rotated loop for instruction and spill checks.
        let mut ir = source(
            &src.replace("STEP", &stride.to_string())
                .replace("LIGHT", &(2 * stride).to_string())
                .replace("MIX", &(49999999 - 2 * stride).to_string())
                .replace("BRANCH", &(50000000 - 200 * stride).to_string())
                .replace("LAST", &(50000000 - stride).to_string()),
        );
        crate::ir::opt::optimize_program(&mut ir, crate::formal::smt::SolverMode::Builtin);
        ir
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn native_growth_and_mix() {
        for ((ir, want), check_growth) in [
            (growth_cases(), false),
            (large_growth(), true),
            (prefix_growth(), false),
            ((rotated_loops(2), "0.75 2.203125 61701 21\n".into()), false),
        ] {
            let compiled = compile_x86_64(&ir).unwrap();
            if check_growth {
                let f = schedule_selects(&ir.functions[0]);
                assert_eq!(Layout::allocate(&f, false).spills, 0, "{:?}", f.slots);
                let main = &compiled.code[compiled.func_offsets["main"]..];
                assert!(
                    main.windows(8)
                        .any(|w| w[..2] == [0x0f, 0x83] && w[6..] == [0x48, 0x8b])
                );
                // Replace the list mremap syscall with exit(1) to prove it executes.
                let mut probe = compiled.clone();
                let mut syscall = Asm::default();
                syscall.syscall(25);
                let at = probe
                    .code
                    .windows(syscall.code.len())
                    .rposition(|w| w == syscall.code)
                    .unwrap();
                probe.code[at..at + 12]
                    .copy_from_slice(&[0xbf, 1, 0, 0, 0, 0xb8, 60, 0, 0, 0, 0x0f, 5]);
                assert_eq!(
                    execute(&crate::backend::elf::emit_elf64(&probe, None))
                        .status
                        .code(),
                    Some(1)
                );
            }
            for f in ir
                .functions
                .iter()
                .filter(|f| matches!(f.name.as_str(), "mix" | "branchy" | "light"))
            {
                let mut asm = Asm::default();
                asm.function(&schedule_selects(f)).unwrap();
                assert_eq!(asm.layout.spills, 0, "{}", f.name);
                let mut found = false;
                for &(at, label) in &asm.relative {
                    let Block(_, avx, _) = label else { continue };
                    let start = asm.labels[&label];
                    if start >= at || asm.code[at - 1] == 0xe9 {
                        continue;
                    }
                    found = true;
                    let code = &asm.code[start..at];
                    assert_ne!(asm.code[at + 4], 0xe9);
                    if f.name == "light" {
                        assert_eq!(code[code.len() - 4], 0x39);
                    } else {
                        let bound: i32 = if f.name == "mix" {
                            49_999_999
                        } else {
                            50_000_000
                        };
                        assert_eq!(&code[code.len() - 6..code.len() - 2], &bound.to_le_bytes());
                    }
                    assert!(code.ends_with(&[0x0f, 0x8c]));
                    assert_eq!(start % 32, 0);
                    if !avx && f.name == "mix" {
                        assert!(code.windows(5).any(|w| w[..2] == [0x0f, 0x2e]
                            && w[3] == 0x0f
                            && w[4] & 0xf0 == 0x80));
                    }
                    if avx {
                        let vex = |op| code.windows(4).any(|w| w[0] == 0xc4 && w[3] == op);
                        assert_eq!(vex(0x4b), f.name == "light");
                        if f.name == "mix" {
                            assert!(code.windows(7).any(|w| w[0] == 0xc4
                                && w[3] == 0x2e
                                && w[5] == 0x0f
                                && w[6] & 0xf0 == 0x80));
                            assert!(
                                vex(0x2e) && vex(0x58) && vex(0x5c) && vex(0x59),
                                "{code:02x?}"
                            );
                        }
                        assert!(!code.windows(2).any(|w| w == [0x0f, 0x28]));
                    }
                }
                assert!(found);
            }
            let sse = compile_with_cpu(&ir, |asm| asm.imm(R9, 0)).unwrap();
            for image in [compiled, sse] {
                let out = execute(&crate::backend::elf::emit_elf64(&image, None));
                assert!(out.status.success(), "{out:?}");
                assert_eq!(out.stdout, want.as_bytes());
            }
        }
    }

    pub fn optimized_parity(stride: i32) -> IrProgram {
        let src = r#"
pure function runParity(n: Integer) returns Integer {
    mutable x = 7
    mutable acc = 0
    mutable i = 0
    while i < n {
        if x % 2 == 0 {
            set x to x / 2
        } else {
            set x to 3 * x + 1
        }
        set acc to acc + x
        set i to i + STEP
    }
    return acc
}
function main() {
    print("{runParity(LIMIT)}")
}
"#;
        // Stride two preserves the simple rotated loop for instruction and spill checks.
        let mut ir = source(
            &src.replace("STEP", &stride.to_string())
                .replace("LIMIT", &(12 * stride).to_string()),
        );
        crate::ir::opt::optimize_program(&mut ir, crate::formal::smt::SolverMode::Builtin);
        ir
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn native_cycle_acceleration() {
        for (ir, want) in [
            (optimized_parity(1), "266\n"),
            (rotated_loops(1), "0.75 2.203125 61701 21\n"),
        ] {
            let bin = compile_x86_64(&ir).unwrap();
            let out = execute(&crate::backend::elf::emit_elf64(&bin, None));
            assert!(out.status.success());
            assert_eq!(out.stdout, want.as_bytes());
        }
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn native_optimized_parity() {
        let ir = optimized_parity(2);
        let f = ir.functions.iter().find(|f| f.name == "runParity").unwrap();
        let layout = Layout::allocate(&schedule_selects(f), false);
        assert_eq!(layout.spills, 0, "{}", crate::ir::format_ir(&ir));
        let compiled = compile_x86_64(&ir).unwrap();
        assert!(
            has_parity_select(&compiled.code),
            "{}",
            crate::ir::format_ir(&ir)
        );
        let out = execute(&crate::backend::elf::emit_elf64(&compiled, None));
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, b"266\n");
    }

    pub fn parity_loop() -> IrProgram {
        use crate::ir::{IrBlock, SlotId};
        use IrBinOp::*;
        use IrInst::*;
        let mut ir = source("function main() {}");
        let f = &mut ir.functions[ir.entry.unwrap().0 as usize];
        f.slots = vec![
            ("x".into(), IrType::Int),
            ("acc".into(), IrType::Int),
            ("i".into(), IrType::Int),
        ];
        f.vreg_types = vec![IrType::Int; 19];
        f.vreg_types[12] = IrType::Bool;
        f.vreg_types[16] = IrType::Bool;
        f.vreg_types[18] = IrType::Str;
        let block = |id, insts, term| IrBlock {
            id: BlockId(id),
            label: format!("b{id}"),
            insts,
            term,
        };
        let bin = |d, op, l, r| BinOp {
            dst: VReg(d),
            op,
            lhs: VReg(l),
            rhs: VReg(r),
        };
        let load = |d, s| LoadSlot {
            dst: VReg(d),
            slot: SlotId(s),
        };
        let store = |s, v| StoreSlot {
            slot: SlotId(s),
            val: VReg(v),
        };
        f.blocks = vec![
            block(
                0,
                vec![
                    ConstInt {
                        dst: VReg(0),
                        value: -4,
                    },
                    ConstInt {
                        dst: VReg(1),
                        value: 0,
                    },
                    ConstInt {
                        dst: VReg(2),
                        value: 1,
                    },
                    ConstInt {
                        dst: VReg(3),
                        value: 2,
                    },
                    ConstInt {
                        dst: VReg(4),
                        value: 8,
                    },
                    store(0, 0),
                    store(1, 1),
                    store(2, 1),
                ],
                IrTerminator::Jump(BlockId(1)),
            ),
            block(
                1,
                vec![
                    load(5, 0),
                    load(6, 1),
                    load(7, 2),
                    bin(11, Mod, 5, 3),
                    bin(12, Eq, 11, 1),
                    bin(8, Add, 6, 5),
                    bin(9, Sub, 6, 5),
                    bin(10, Add, 5, 2),
                    Select {
                        dst: VReg(13),
                        cond: VReg(12),
                        then_val: VReg(8),
                        else_val: VReg(9),
                    },
                    store(1, 13),
                    store(0, 10),
                    bin(14, Add, 7, 2),
                    store(2, 14),
                    load(15, 2),
                    bin(16, Lt, 15, 4),
                ],
                IrTerminator::Branch {
                    cond: VReg(16),
                    then_bb: BlockId(1),
                    else_bb: BlockId(2),
                },
            ),
            block(
                2,
                vec![
                    load(17, 1),
                    IntToStr {
                        dst: VReg(18),
                        val: VReg(17),
                    },
                    Print { val: VReg(18) },
                ],
                IrTerminator::Return(None),
            ),
        ];
        ir
    }

    pub fn bitcast_round_trips(f: &IrFunction) -> impl Iterator<Item = [usize; 3]> + '_ {
        f.blocks[0].insts.windows(2).filter_map(|pair| {
            let [
                IrInst::BitcastIntToFloat { src, dst },
                IrInst::BitcastFloatToInt {
                    src: back,
                    dst: out,
                },
            ] = pair
            else {
                return None;
            };
            (dst == back).then_some([src.0 as usize, dst.0 as usize, out.0 as usize])
        })
    }

    #[test]
    fn compact_immediates_preserve_fixup_width() {
        let mut a = Asm::default();
        a.imm(Rax, 0);
        a.imm(R9, u32::MAX.into());
        a.imm(Rsi, -1);
        assert_eq!(
            a.code,
            [
                0xb8, 0, 0, 0, 0, 0x41, 0xb9, 255, 255, 255, 255, 0x48, 0xc7, 0xc6, 255, 255, 255,
                255
            ]
        );
        a.code.clear();
        a.address(R9, 42);
        assert_eq!(a.rodata_fixups[0].code_offset, 2);
        assert_eq!(a.code, [0x49, 0xb9, 0, 0, 0, 0, 0, 0, 0, 0]);
    }

    pub fn modular_cases() -> (IrProgram, String) {
        let mut inputs = Vec::new();
        for m in [
            2i64,
            3,
            97,
            1_000_003,
            33_554_432,
            1_000_000_007,
            i32::MAX as i64,
        ] {
            let mut cases = Vec::new();
            for steps in [
                -1,
                0,
                1,
                2,
                3,
                4,
                7,
                15,
                16,
                17,
                31,
                32,
                33,
                4096 * 16 + 7,
                100_000,
            ] {
                for seed in [0, m - 1] {
                    cases.push((seed, 48271 % m, 12345 % m, steps));
                }
            }
            // f^16(s) = s for the identity, and s + 16 for a unit translation.
            cases.extend([
                (m - 1, 1, 0, 65),
                (0, 1, 0, 65),
                (m - 1, m - 1, m - 1, 65),
                (0, m - 1, m - 1, 65),
            ]);
            if m > 32 {
                cases.extend([(m - 32, 1, 1, 33), (m - 33, 1, 1, 33)]);
            }
            inputs.extend(cases.into_iter().map(|case| (m, case)));
        }
        modular_inputs(inputs)
    }

    fn modular_inputs(
        inputs: impl IntoIterator<Item = (i64, (i64, i64, i64, i64))>,
    ) -> (IrProgram, String) {
        use IrInst::*;
        let mut ir = source("function main() {}");
        let f = &mut ir.functions[ir.entry.unwrap().0 as usize];
        let mut expected = String::new();
        for (m, (seed, mul, add, n)) in inputs {
            let base = f.vreg_types.len() as u32;
            let [init, steps, dst, val] = [0, 1, 2, 3].map(|i| VReg(base + i));
            f.vreg_types
                .extend([IrType::Int, IrType::Int, IrType::Int, IrType::Str]);
            f.blocks[0].insts.extend([
                ConstInt {
                    dst: init,
                    value: seed,
                },
                ConstInt {
                    dst: steps,
                    value: n,
                },
                ModLinearSum {
                    dst,
                    init,
                    mul,
                    add,
                    modulus: m,
                    steps,
                },
                IntToStr { dst: val, val: dst },
                Print { val },
            ]);
            let mut state = seed;
            let mut total = 0i64;
            for _ in 0..n {
                state = (state * mul + add) % m;
                total = total.wrapping_add(state);
            }
            expected.push_str(&format!("{total}\n"));
        }
        (ir, expected)
    }
    pub fn float_lines(values: &[f64], fused: bool) -> IrProgram {
        let mut ir = source("function main() {}");
        let f = &mut ir.functions[ir.entry.unwrap().0 as usize];
        for value in values {
            let val = VReg(f.vreg_types.len() as u32);
            let dst = VReg(val.0 + 1);
            f.vreg_types.extend([IrType::Float, IrType::Str]);
            let code = &mut f.blocks[0].insts;
            code.extend([
                IrInst::ConstFloat {
                    dst: val,
                    bits: value.to_bits(),
                },
                IrInst::FloatToStr { dst, val },
            ]);
            if !fused {
                code.push(IrInst::Nop);
            }
            code.push(IrInst::Print { val: dst });
        }
        ir
    }
    pub const FLOAT_VALUES: &[f64] = &[
        0.,
        -0.,
        1.,
        -1.,
        44113775.723905,
        -0.000001,
        1234567890123.5,
        9e15,
        f64::NAN,
        f64::INFINITY,
        f64::NEG_INFINITY,
    ];
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn single_float_line() {
        let ir = float_lines(&[44113775.723905], true);
        let h = RuntimeNeeds::used_by(&ir, NativeTarget::LinuxX86_64).unwrap();
        assert!(h.print_float && !h.alloc && !h.float_string);
        let elf = crate::backend::elf::emit_elf64(&compile_x86_64(&ir).unwrap(), None);
        eprintln!("single float ELF {} bytes", elf.len());
        let out = execute(&elf);
        assert!(out.status.success());
        assert_eq!(out.stdout, b"44113775.723905\n");
    }
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn stack_float_parity() {
        let run = |fused| {
            let bin = compile_x86_64(&float_lines(FLOAT_VALUES, fused)).unwrap();
            let out = execute(&crate::backend::elf::emit_elf64(&bin, None));
            assert!(out.status.success());
            out.stdout
        };
        assert_eq!(run(true), run(false));
    }
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn pool_reuse() {
        let (ir, expected) =
            modular_inputs((0..4).map(|i| (1_000_003, (i + 2, 48271, 12345, 2_000_001 + i))));
        let bin = compile_x86_64(&ir).unwrap();
        let out = execute(&crate::backend::elf::emit_elf64(&bin, None));
        assert!(out.status.success());
        assert_eq!(out.stdout, expected.as_bytes());
    }
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn modular_dispatch() {
        check_modular_dispatch(modular_cases());
        check_modular_dispatch(modular_inputs(
            [
                2,
                3,
                1_000_003,
                33_554_393,
                SIMD_LIMIT - 1,
                SIMD_LIMIT,
                1_000_000_007,
            ]
            .into_iter()
            .flat_map(|m| {
                [0, 1, 15, 16, 63, 64, 65, 127, 128, 129, 4096 * 64 + 73]
                    .into_iter()
                    .map(move |n| (m, (m - 1, 48271 % m, 12345 % m, n)))
            }),
        ));
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    fn check_modular_dispatch((ir, expected): (IrProgram, String)) {
        let h = RuntimeNeeds::used_by(&ir, NativeTarget::LinuxX86_64).unwrap();
        assert!(h.mod_simd && !h.alloc);
        let mut bins = vec![
            compile_x86_64(&ir).unwrap(),
            compile_with_cpu(&ir, |a| a.imm(R9, 0)).unwrap(),
        ];
        if std::is_x86_feature_detected!("avx2") && std::is_x86_feature_detected!("fma") {
            bins.push(
                compile_with_cpu(&ir, |a| a.imm(R9, (AVX | AVX2 | AVX2_FMA).into())).unwrap(),
            );
        }
        if std::is_x86_feature_detected!("avx512f") {
            bins.push(
                compile_with_cpu(&ir, |a| a.imm(R9, (AVX | AVX2 | AVX2_FMA | AVX512F).into()))
                    .unwrap(),
            );
            // Replace the first ZMM seed load in each wide path with exit(42).
            // This proves the automatically selected path actually runs.
            let mut probe = bins[0].clone();
            let mut marker = Asm::default();
            marker.exit(42);
            let seed = [0x62, 0xf1, 0xfd, 0x48, 0x10, 0x44, 0x24, 0];
            let offsets: Vec<_> = probe
                .code
                .windows(seed.len())
                .enumerate()
                .filter_map(|(i, w)| (w == seed).then_some(i))
                .collect();
            for at in offsets {
                probe.code[at..at + marker.code.len()].copy_from_slice(&marker.code);
            }
            assert_eq!(
                execute(&crate::backend::elf::emit_elf64(&probe, None))
                    .status
                    .code(),
                Some(42)
            );
        }
        for bin in bins {
            let out = execute(&crate::backend::elf::emit_elf64(&bin, None));
            assert!(out.status.success(), "{:?}", out.status);
            assert_eq!(String::from_utf8(out.stdout).unwrap(), expected);
        }
    }
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    #[ignore = "manual timing on AVX-512F hosts"]
    fn benchmark_modular_dispatch() {
        assert!(
            std::is_x86_feature_detected!("avx512f")
                && std::is_x86_feature_detected!("avx2")
                && std::is_x86_feature_detected!("fma")
        );
        let (ir, expected) = modular_inputs([(33_554_393, (1, 48271, 12345, 10_000_000))]);
        let narrow = AVX | AVX2 | AVX2_FMA;
        let bins = [narrow, narrow | AVX512F].map(|mask| {
            let bin = compile_with_cpu(&ir, |a| a.imm(R9, mask.into())).unwrap();
            crate::backend::elf::emit_elf64(&bin, None)
        });
        let mut times = [Vec::new(), Vec::new()];
        for round in 0..22 {
            for j in 0..2 {
                let i = (round + j) % 2;
                let start = std::time::Instant::now();
                let out = execute(&bins[i]);
                let elapsed = start.elapsed();
                assert!(out.status.success());
                assert_eq!(out.stdout, expected.as_bytes());
                if round > 0 {
                    times[i].push(elapsed);
                }
            }
        }
        for (name, mut t) in ["AVX2", "AVX512"].into_iter().zip(times) {
            t.sort();
            eprintln!(
                "{name} median {:?} range {:?}..{:?} sum {expected}",
                t[10], t[0], t[20]
            );
        }
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn compact_float_cycle_dispatch() {
        let src = r#"
function main() {
    mutable x = 0.5
    mutable acc = 0.0
    mutable i = 0
    while i < 50000000 {
        if x < 1.0 {
            set x to (x + 0.75) * 0.75
        } else {
            set x to (x - 0.5) * 0.875
        }
        set acc to acc + x
        set i to i + 1
    }
    print("{acc}")
}
"#;
        let mut ir = source(src);
        crate::ir::opt::optimize_program(&mut ir, crate::formal::smt::SolverMode::Builtin);
        let bin = compile_x86_64(&ir).unwrap();
        let elf = crate::backend::elf::emit_elf64(&bin, None);
        assert!(elf.len() <= 3500, "{} bytes", elf.len());
        eprintln!("w10 {} bytes", elf.len());
        for bytes in [
            elf,
            crate::backend::elf::emit_elf64(
                &compile_with_cpu(&ir, |a| a.imm(R9, 0)).unwrap(),
                None,
            ),
        ] {
            let out = execute(&bytes);
            assert!(out.status.success());
            assert_eq!(out.stdout, b"44113775.723905\n");
        }
    }
    pub fn map_cases() -> IrProgram {
        use IrInst::*;
        let mut ir = source("function main() {}");
        let strings = ir.strings.len() as u32;
        ir.strings.extend((0..40).map(|i| format!("key-{i}")));
        ir.strings.push("key-7".to_owned());
        let f = &mut ir.functions[ir.entry.unwrap().0 as usize];
        let mut k = Kernel { f, next: 1 };
        for key_is_str in [false, true] {
            let map = k.value(IrType::Ptr, |dst| MapNew { dst, key_is_str });
            let mut keys = vec![];
            for i in 0..40 {
                let key = if key_is_str {
                    k.value(IrType::Str, |dst| ConstStr {
                        dst,
                        str_id: strings + i,
                    })
                } else {
                    k.int(i as i64)
                };
                keys.push(key);
                let val = k.int(i as i64 + 1);
                k.emit(MapSet {
                    map,
                    key,
                    val,
                    key_is_str,
                });
            }
            let default = k.int(-1);
            let key = if key_is_str {
                k.value(IrType::Str, |dst| ConstStr {
                    dst,
                    str_id: strings + 40,
                })
            } else {
                keys[7]
            };
            k.emit(MapRemove {
                map,
                key,
                key_is_str,
            });
            let mut outputs = vec![
                k.value(IrType::Int, |dst| MapLen { dst, map }),
                k.value(IrType::Bool, |dst| MapHas {
                    dst,
                    map,
                    key,
                    key_is_str,
                }),
                k.value(IrType::Int, |dst| MapGetOrDefault {
                    dst,
                    map,
                    key,
                    default,
                    key_is_str,
                }),
            ];
            let val = k.int(88);
            k.emit(MapSet {
                map,
                key,
                val,
                key_is_str,
            });
            k.emit(MapSet {
                map,
                key,
                val,
                key_is_str,
            });
            outputs.push(k.value(IrType::Int, |dst| MapLen { dst, map }));
            outputs.push(k.value(IrType::Bool, |dst| MapHas {
                dst,
                map,
                key,
                key_is_str,
            }));
            for key in [keys[0], keys[7], keys[39]] {
                outputs.push(k.value(IrType::Int, |dst| MapGetOrDefault {
                    dst,
                    map,
                    key,
                    default,
                    key_is_str,
                }));
            }
            for val in outputs {
                let val = k.value(IrType::Str, |dst| IntToStr { dst, val });
                k.emit(Print { val });
            }
        }
        ir
    }
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn native_maps() {
        let ir = map_cases();
        let bin = compile_x86_64(&ir).unwrap();
        let out = execute(&crate::backend::elf::emit_elf64(&bin, None));
        assert_eq!(
            String::from_utf8(out.stdout).unwrap(),
            "39\n0\n-1\n40\n1\n1\n88\n40\n".repeat(2)
        );
        assert!(out.status.success());
        crate::backend::pe::emit_pe64(&ir, None).unwrap();
    }
    pub const TAK: &str = r#"function tak(x: Integer, y: Integer, z: Integer) returns Integer {
            if x <= y { return z }
            return tak(tak(x - 1, y, z), tak(y - 1, z, x), tak(z - 1, x, y))
        }
        function tree(x: Integer, y: Integer) returns Integer {
            if x <= 0 { return y + 1 }
            return tree(x - 1, y) + tree(x - 1, y + 1)
        }
        function triple(x: Integer, y: Integer, z: Integer) returns Integer {
            if x <= 0 { return y + z + 1 }
            return triple(x - 1, y, z) + triple(x - 1, y, z)
        }
        function main() {
            let v = tak(24,16,8)
            print("{v}")
            print("{tree(2,0)}")
            print("{triple(1,0,0)}")
        }"#;
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn native_tak() {
        check_native(TAK, "9\n8\n2\n");
    }
    #[test]
    fn xmm_pressure() {
        use IrInst::*;
        for call in [false, true] {
            let mut ir = source("function main() {}");
            let f = &mut ir.functions[0];
            let mut k = Kernel { f, next: 1 };
            let regs: Vec<_> = (0..16)
                .map(|i| {
                    let src = k.float((i as f64).to_bits());
                    k.value(IrType::Float, |dst| Copy { dst, src })
                })
                .collect();
            if call {
                k.value(IrType::Str, |dst| FloatToStr { dst, val: regs[0] });
            }
            let mut sum = regs[0];
            for &v in &regs[1..] {
                sum = k.bin(sum, IrBinOp::Add, v);
            }
            let layout = Layout::allocate(f, false);
            let mut used = std::collections::BTreeSet::new();
            for v in regs {
                match layout.homes[v.0 as usize] {
                    Home::Xmm(x) => {
                        assert!(used.insert(x));
                        assert!((if call { 6 } else { 2 }..=15).contains(&x));
                    }
                    Home::Stack(off) => assert!(off < 0),
                    other => panic!("invalid float allocation {other:?}"),
                }
            }
            assert_eq!(used.len(), if call { 10 } else { 14 });
        }
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn pool_lists_and_chains() {
        use IrInst::*;
        let mut ir = source("function main() {}");
        let f = &mut ir.functions[0];
        let mut k = Kernel { f, next: 1 };
        let n = k.int(262_147);
        let one = k.int(1);
        let list = k.value(IrType::Ptr, |dst| ListNew { dst, elems: vec![] });
        k.repeat(n, |k, _| k.emit(ListAppend { list, val: one }));
        let sum = k.value(IrType::Int, |dst| ListSum {
            dst,
            list,
            is_float: false,
            associative: false,
        });
        k.emit(ListSet {
            list,
            idx: one,
            val: n,
        });
        let updated = k.value(IrType::Int, |dst| ListSum {
            dst,
            list,
            is_float: false,
            associative: false,
        });
        let dot = k.value(IrType::Int, |dst| ListDot {
            dst,
            lhs: list,
            rhs: list,
            len: n,
            is_float: false,
            associative: false,
        });
        let weighted = k.value(IrType::Int, |dst| ListWeightedSum {
            dst,
            len: n,
            terms: vec![(list, 3), (list, -2)],
        });
        let chains = k.int(2051);
        let steps = k.int(1001);
        let x = k.value(IrType::Float, |dst| SimdFloatBatch {
            dst,
            chains,
            steps,
            inputs: vec![],
            num_regs: 2,
            init_ops: vec![SimdFloatOp::Const {
                dst: 1,
                bits: 0.1f64.to_bits(),
            }],
            body_ops: vec![SimdFloatOp::Add {
                dst: 0,
                lhs: 0,
                rhs: 1,
            }],
            result_reg: 0,
        });
        let bits = k.value(IrType::Int, |dst| BitcastFloatToInt { dst, src: x });
        for val in [sum, updated, dot, weighted, bits] {
            let val = k.value(IrType::Str, |dst| IntToStr { dst, val });
            k.emit(Print { val });
        }
        let mut expected = 0f64;
        for i in 0..2051 {
            let mut x = i as f64;
            for _ in 0..1001 {
                x += 0.1;
            }
            expected += x;
        }
        let bin = compile_x86_64(&ir).unwrap();
        let out = execute(&crate::backend::elf::emit_elf64(&bin, None));
        assert!(out.status.success(), "{out:?}");
        let n = 262_147i64;
        assert_eq!(
            String::from_utf8(out.stdout).unwrap(),
            format!(
                "{n}\n{}\n{}\n{}\n{}\n",
                2 * n - 1,
                n * n + n - 1,
                2 * n - 1,
                expected.to_bits()
            )
        );
    }

    #[test]
    fn bare_size() {
        let mut ir = source(r#"function main() { print("{4294967296}") }"#);
        crate::ir::opt::optimize_program(&mut ir, crate::formal::smt::SolverMode::Builtin);
        let bin = compile_x86_64(&ir).unwrap();
        assert_eq!(crate::backend::elf::emit_elf64(&bin, None).len(), 264);
    }
    pub fn bulk_cases() -> (IrProgram, String) {
        use crate::ir::CoupledModLane;
        use IrInst::*;
        let mut ir = source("function main() {}");
        let f = &mut ir.functions[ir.entry.unwrap().0 as usize];
        let mut k = Kernel { f, next: 1 };
        let mut expected = String::new();
        macro_rules! check {
            ($v:expr,$want:expr) => {{
                let val = $v;
                let val = if k.ty(val) == IrType::Float {
                    k.value(IrType::Int, |dst| BitcastFloatToInt { dst, src: val })
                } else {
                    val
                };
                let val = k.value(IrType::Str, |dst| IntToStr { dst, val });
                k.emit(Print { val });
                expected.push_str(&format!("{}\n", $want as i64));
            }};
        }
        let zero = k.int(0);
        let one = k.int(1);
        let two = k.int(2);
        let three = k.int(3);
        let neg = k.int(-1);
        let list = k.value(IrType::Ptr, |dst| ListNew {
            dst,
            elems: vec![one, two, three],
        });
        k.emit(ListSet {
            list,
            idx: one,
            val: three,
        });
        check!(k.get(list, one, IrType::Int), 3);
        for (len, want) in [(neg, 0), (zero, 0), (two, 10), (k.int(99), 19)] {
            check!(
                k.value(IrType::Int, |dst| ListDot {
                    dst,
                    lhs: list,
                    rhs: list,
                    len,
                    is_float: false,
                    associative: false
                }),
                want
            );
        }
        check!(
            k.value(IrType::Int, |dst| ListWeightedSum {
                dst,
                terms: vec![(list, 5), (list, -2)],
                len: three
            }),
            21
        );
        check!(
            k.value(IrType::Int, |dst| ListWeightedSum {
                dst,
                terms: vec![],
                len: three
            }),
            0
        );
        let empty = k.value(IrType::Ptr, |dst| ListNew { dst, elems: vec![] });
        check!(
            k.value(IrType::Int, |dst| ListDot {
                dst,
                lhs: list,
                rhs: empty,
                len: three,
                is_float: false,
                associative: false
            }),
            0
        );
        check!(
            k.value(IrType::Int, |dst| ListWeightedSum {
                dst,
                terms: vec![(list, 3), (empty, 2)],
                len: three
            }),
            0
        );
        let elems = [1., 2., 3., 4.].map(|x: f64| k.float(x.to_bits()));
        let a = k.value(IrType::Ptr, |dst| ListNew {
            dst,
            elems: elems.to_vec(),
        });
        for (rows, want) in [(two, 54f64), (three, 0.), (neg, 0.), (k.int(i64::MAX), 0.)] {
            check!(
                k.value(IrType::Float, |dst| MatMulSum {
                    dst,
                    a,
                    b: a,
                    rows,
                    inner: two,
                    cols: two
                }),
                want.to_bits()
            );
        }
        check!(
            k.value(IrType::Float, |dst| ListDot {
                dst,
                lhs: a,
                rhs: a,
                len: three,
                is_float: true,
                associative: false
            }),
            14f64.to_bits()
        );
        for (steps, want) in [(neg, 3f64), (zero, 3.), (two, 9.)] {
            let nan = k.float(f64::NAN.to_bits());
            check!(
                k.value(IrType::Float, |dst| SimdFloatBatch {
                    dst,
                    chains: three,
                    steps,
                    inputs: vec![nan],
                    num_regs: 3,
                    init_ops: vec![
                        SimdFloatOp::Const {
                            dst: 2,
                            bits: 1f64.to_bits()
                        },
                        SimdFloatOp::SelectCmp {
                            dst: 0,
                            cmp: 5,
                            lhs: 1,
                            rhs: 1,
                            then_v: 0,
                            else_v: 1
                        }
                    ],
                    body_ops: vec![SimdFloatOp::Add {
                        dst: 0,
                        lhs: 0,
                        rhs: 2
                    }],
                    result_reg: 0
                }),
                want.to_bits()
            );
        }
        for chains in [neg, zero] {
            check!(
                k.value(IrType::Float, |dst| SimdFloatBatch {
                    dst,
                    chains,
                    steps: three,
                    inputs: vec![],
                    num_regs: 1,
                    init_ops: vec![],
                    body_ops: vec![],
                    result_reg: 0
                }),
                0
            );
        }
        let n = k.int(67);
        check!(
            k.value(IrType::Float, |dst| SimdFloatBatch {
                dst,
                chains: n,
                steps: two,
                inputs: vec![elems[1]],
                num_regs: 4,
                init_ops: vec![
                    SimdFloatOp::Copy { dst: 3, src: 0 },
                    SimdFloatOp::Neg { dst: 3, src: 3 }
                ],
                body_ops: vec![
                    SimdFloatOp::Sub {
                        dst: 3,
                        lhs: 3,
                        rhs: 1
                    },
                    SimdFloatOp::Div {
                        dst: 3,
                        lhs: 3,
                        rhs: 1
                    }
                ],
                result_reg: 3
            }),
            (-653.25f64).to_bits()
        );
        for cmp in 0..6 {
            let nan = k.float(f64::NAN.to_bits());
            check!(
                k.value(IrType::Float, |dst| SimdFloatBatch {
                    dst,
                    chains: n,
                    steps: two,
                    inputs: vec![nan],
                    num_regs: 14,
                    init_ops: vec![
                        SimdFloatOp::Const {
                            dst: 13,
                            bits: 2f64.to_bits()
                        },
                        SimdFloatOp::SelectCmp {
                            dst: 11,
                            cmp,
                            lhs: 1,
                            rhs: 1,
                            then_v: 0,
                            else_v: 13
                        }
                    ],
                    body_ops: vec![SimdFloatOp::Mul {
                        dst: 11,
                        lhs: 11,
                        rhs: 13
                    }],
                    result_reg: 11
                }),
                if cmp == 5 {
                    8844f64.to_bits()
                } else {
                    536f64.to_bits()
                }
            );
        }
        for float in [true, false] {
            let ty = if float { IrType::Float } else { IrType::Int };
            let v = if float { elems[1] } else { two };
            let list = k.value(IrType::Ptr, |dst| ListNew {
                dst,
                elems: vec![v; 67],
            });
            check!(
                k.value(ty, |dst| ListSum {
                    dst,
                    list,
                    is_float: float,
                    associative: true
                }),
                if float { 134f64.to_bits() } else { 134 }
            );
            check!(
                k.value(ty, |dst| ListDot {
                    dst,
                    lhs: list,
                    rhs: list,
                    len: n,
                    is_float: float,
                    associative: true
                }),
                if float { 268f64.to_bits() } else { 268 }
            );
        }
        let rows = k.int(129);
        let inner = k.int(128);
        let cols = k.int(129);
        let factors = [0.1f64, -1.7, 1.3, 1e15, 0.25, -1e15];
        let constants = factors.map(|x| k.float(x.to_bits()));
        let matrix = k.value(IrType::Ptr, |dst| ListNew {
            dst,
            elems: (0..129 * 128).map(|i| constants[i % 6]).collect(),
        });
        let mut want = 0f64;
        for i in 0..129 {
            let mut row = 0f64;
            for j in 0..129 {
                let mut dot = 0f64;
                for t in 0..128 {
                    dot += factors[(i * 128 + t) % 6] * factors[(t * 129 + j) % 6];
                }
                row += dot;
            }
            want += row;
        }
        check!(
            k.value(IrType::Float, |dst| MatMulSum {
                dst,
                a: matrix,
                b: matrix,
                rows,
                inner,
                cols
            }),
            want.to_bits()
        );
        for (m, init, rounds) in [
            (97, -3, 257),
            (97, 1, -1),
            (97, 1, 255),
            (97, 1, 256),
            (33_554_393, 33554392, 999),
            (33_554_432, 33554431, 1003),
            (33_554_433, 7, 301),
            (97, 1, 16401),
        ] {
            let mut state = [init; 8];
            let mut total = 0i64;
            let steps = k.int(rounds);
            let init = k.int(init);
            let lanes: Vec<_> = (0..8)
                .map(|i| CoupledModLane {
                    init,
                    mul: m - 1,
                    add: m - 1,
                    other: Some(((i + 7) % 8, m - 1, i % 2 == 1)),
                    acc_weight: if i == 0 { i64::MAX } else { i as i64 - 4 },
                })
                .collect();
            for _ in 0..rounds {
                let old = state;
                for (i, l) in lanes.iter().enumerate() {
                    let (j, w, new) = l.other.unwrap();
                    let other = if new {
                        state[j as usize]
                    } else {
                        old[j as usize]
                    };
                    state[i] = (old[i] * l.mul + other * w + l.add) % m;
                    total = total.wrapping_add(state[i].wrapping_mul(l.acc_weight));
                }
            }
            check!(
                k.value(IrType::Int, |dst| CoupledModSum {
                    dst,
                    modulus: m,
                    lanes,
                    steps
                }),
                total
            );
        }
        let steps = k.int(500_003);
        let (mut x, mut y, mut sum) = (1i64, 2i64, 0i64);
        for _ in 0..500_003 {
            x = (x * 3 + y * 2 + 1) % 97;
            y = (y * 5 + x + 7) % 97;
            sum += x - 2 * y;
        }
        check!(
            k.value(IrType::Int, |dst| CoupledModSum {
                dst,
                steps,
                modulus: 97,
                lanes: vec![
                    CoupledModLane {
                        init: one,
                        mul: 3,
                        other: Some((1, 2, false)),
                        add: 1,
                        acc_weight: 1
                    },
                    CoupledModLane {
                        init: two,
                        mul: 5,
                        other: Some((0, 1, true)),
                        add: 7,
                        acc_weight: -2
                    }
                ]
            }),
            sum
        );
        (ir, expected)
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn native_bulk_cases() {
        let (ir, expected) = bulk_cases();
        let mut bins = vec![
            compile_x86_64(&ir).unwrap(),
            compile_with_cpu(&ir, |a| a.imm(R9, 0)).unwrap(),
        ];
        if std::is_x86_feature_detected!("avx2") {
            bins.push(compile_with_cpu(&ir, |a| a.imm(R9, (AVX | AVX2).into())).unwrap());
        }
        for bin in bins {
            let out = execute(&crate::backend::elf::emit_elf64(&bin, None));
            assert_eq!(String::from_utf8(out.stdout).unwrap(), expected);
            assert!(out.status.success());
        }
    }
    pub fn numeric_cases() -> (IrProgram, String) {
        use IrBinOp::*;
        use IrInst::*;
        let mut ir = source("function main() {}");
        let f = &mut ir.functions[ir.entry.unwrap().0 as usize];
        let mut insts = Vec::new();
        let mut expected = String::new();
        let mut emit = |ty, make: &dyn Fn(VReg) -> IrInst| {
            let dst = VReg(f.vreg_types.len() as u32);
            let i = make(dst);
            if i.dst().is_some() {
                f.vreg_types.push(ty);
            }
            insts.push(i);
            dst
        };
        macro_rules! output {
            ($val:expr,$convert:ident,$text:expr) => {{
                let val = $val;
                let s = emit(IrType::Str, &|dst| $convert { dst, val });
                emit(IrType::Void, &|_| Print { val: s });
                expected.push_str(&format!("{}\n", $text));
            }};
        }
        let float = |x: f64| {
            move |dst| ConstFloat {
                dst,
                bits: x.to_bits(),
            }
        };
        let int = |value| move |dst| ConstInt { dst, value };
        for bits in [
            (-0.0f64).to_bits(),
            1,
            0x7ff8_1234_5678_9abc,
            f64::INFINITY.to_bits(),
            f64::NEG_INFINITY.to_bits(),
        ] {
            let raw = emit(IrType::Int, &int(bits as i64));
            let raw = emit(IrType::Int, &|dst| Copy { dst, src: raw });
            let val = emit(IrType::Float, &|dst| BitcastIntToFloat { dst, src: raw });
            let back = emit(IrType::Int, &|dst| BitcastFloatToInt { dst, src: val });
            output!(back, IntToStr, bits as i64);
        }
        let yes = emit(IrType::Int, &int(1));
        let no = emit(IrType::Int, &int(0));
        let lhs = emit(IrType::Float, &float(-3.5));
        let rhs = emit(IrType::Float, &float(2.0));
        for (op, text) in [(Add, "-1.5"), (Sub, "-5.5"), (Mul, "-7"), (Div, "-1.75")] {
            let result = emit(IrType::Float, &|dst| BinOp { dst, op, lhs, rhs });
            output!(result, FloatToStr, text);
        }
        let lhs = emit(IrType::Float, &|dst| Copy { dst, src: lhs });
        let neg = emit(IrType::Float, &|dst| UnaryOp {
            dst,
            op: IrUnaryOp::Neg,
            src: lhs,
        });
        output!(neg, FloatToStr, "3.5");
        for (x, text) in [
            (f64::NAN, "NaN"),
            (f64::INFINITY, "Inf"),
            (f64::NEG_INFINITY, "-Inf"),
            (-0.0, "0"),
            (-0.000001, "-0.000001"),
            (1.0020037, "1.002004"),
            (2.9999999, "3"),
            (-9000000000000.75, "-9000000000000"),
            (1e30, "9223372036854775807"),
        ] {
            let val = emit(IrType::Float, &float(x));
            output!(val, FloatToStr, text);
        }
        for x in [-3.5, 2.0, 3.0, f64::NAN] {
            let lhs = emit(IrType::Float, &float(x));
            for (op, truth) in [
                (Eq, x == 2.),
                (Neq, x != 2.),
                (Lt, x < 2.),
                (Lte, x <= 2.),
                (Gt, x > 2.),
                (Gte, x >= 2.),
            ] {
                for fused in [false, true] {
                    let cond = emit(IrType::Bool, &|dst| BinOp { dst, op, lhs, rhs });
                    let cond = if fused {
                        cond
                    } else {
                        emit(IrType::Bool, &|dst| Copy { dst, src: cond })
                    };
                    let val = emit(IrType::Int, &|dst| Select {
                        dst,
                        cond,
                        then_val: yes,
                        else_val: no,
                    });
                    output!(val, IntToStr, i64::from(truth));
                }
            }
        }
        // Observe raw bits to distinguish payloads and signed zeros.
        let payload = f64::from_bits(0x7ff8_0000_0000_0123);
        let nan = emit(IrType::Float, &float(payload));
        let zero = emit(IrType::Float, &float(-0.0));
        for op in [Eq, Neq, Lt, Lte, Gt, Gte] {
            let cond = emit(IrType::Bool, &|dst| BinOp {
                dst,
                op,
                lhs: nan,
                rhs,
            });
            let val = emit(IrType::Float, &|dst| Select {
                dst,
                cond,
                then_val: nan,
                else_val: zero,
            });
            let expected_bits = if op == Neq { payload } else { -0.0 };
            output!(val, IntToStr, expected_bits.to_bits() as i64);
        }
        for factor in [2, 3, 4, 5, 7, 8, 9] {
            let x = emit(IrType::Int, &int(-17));
            let lhs = emit(IrType::Int, &|dst| Copy { dst, src: x });
            let rhs = emit(IrType::Int, &int(factor));
            let result = emit(IrType::Int, &|dst| BinOp {
                dst,
                op: Mul,
                lhs,
                rhs,
            });
            output!(result, IntToStr, -17 * factor);
        }
        let max = emit(IrType::Int, &int(i64::MAX));
        let list = emit(IrType::Ptr, &|dst| ListNew {
            dst,
            elems: vec![max; 9],
        });
        let sum = emit(IrType::Int, &|dst| ListSum {
            dst,
            list,
            is_float: false,
            associative: false,
        });
        output!(sum, IntToStr, i64::MAX.wrapping_mul(9));
        for n in [
            0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 31, 32, 33, 65, 100, 1000, 1001,
        ] {
            for is_float in [false, true] {
                let ty = if is_float { IrType::Float } else { IrType::Int };
                let values: Vec<_> = (0..n).map(|i| i as i64 % 17 - 9).collect();
                let elems: Vec<_> = values
                    .iter()
                    .map(|&x| {
                        if is_float {
                            emit(ty, &float(x as f64 / 4.0))
                        } else {
                            emit(ty, &int(x))
                        }
                    })
                    .collect();
                let list = emit(IrType::Ptr, &|dst| ListNew {
                    dst,
                    elems: elems.clone(),
                });
                let sum = emit(ty, &|dst| ListSum {
                    dst,
                    list,
                    is_float,
                    associative: false,
                });
                let total = values.iter().sum::<i64>();
                if is_float {
                    output!(sum, FloatToStr, total as f64 / 4.0);
                    output!(sum, IntToStr, (total as f64 / 4.0).to_bits() as i64);
                } else {
                    output!(sum, IntToStr, total);
                }
                if n == 3 && !is_float {
                    for (i, want) in [(-1, 1), (0, -9), (2, -7), (3, 1)] {
                        let idx = emit(ty, &int(i));
                        let val = emit(ty, &|dst| ListGetOrDefault {
                            dst,
                            list,
                            idx,
                            default: yes,
                        });
                        output!(val, IntToStr, want);
                    }
                }
            }
        }
        // Pad past both SIMD thresholds. Each unit rounds away in source order.
        let elems: Vec<_> = (0..24)
            .map(|i| {
                emit(
                    IrType::Float,
                    &float(match i {
                        0 => 1e16,
                        1 | 2 => 1.0,
                        3 => -1e16,
                        _ => 0.0,
                    }),
                )
            })
            .collect();
        let list = emit(IrType::Ptr, &|dst| ListNew {
            dst,
            elems: elems.clone(),
        });
        let sum = emit(IrType::Float, &|dst| ListSum {
            dst,
            list,
            is_float: true,
            associative: false,
        });
        output!(sum, IntToStr, 0f64.to_bits());
        let nan = emit(IrType::Float, &float(f64::NAN));
        let cond = emit(IrType::Bool, &|dst| BinOp {
            dst,
            op: Eq,
            lhs: nan,
            rhs: nan,
        });
        f.blocks[0].insts = insts;
        f.blocks[0].term = IrTerminator::Branch {
            cond,
            then_bb: BlockId(2),
            else_bb: BlockId(1),
        };
        f.blocks.push(crate::ir::IrBlock {
            id: BlockId(1),
            label: "unordered".into(),
            insts: vec![],
            term: IrTerminator::Return(None),
        });
        f.blocks.push(crate::ir::IrBlock {
            id: BlockId(2),
            label: "unexpected".into(),
            insts: vec![],
            term: IrTerminator::Trap("NaN compared equal".into()),
        });
        (ir, expected)
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn native_numeric_cases() {
        let (ir, expected) = numeric_cases();
        let f = schedule_selects(ir.func(ir.entry.unwrap()));
        let homes = Layout::allocate(&f, false).homes;
        assert!(bitcast_round_trips(&f).any(|indices| {
            matches!(
                indices.map(|i| homes[i]),
                [Home::Register(_), Home::Xmm(_), Home::Register(_)]
            )
        }));
        let compiled = compile_x86_64(&ir).unwrap();
        assert!(
            compiled
                .code
                .windows(4)
                .any(|w| w == [0xc5, 0xfd, 0xd4, 0x46])
        );
        assert!(
            compiled
                .code
                .windows(4)
                .any(|w| w == [0xf2, 0x0f, 0x58, 0x06])
        );
        let mut modes = vec![None, Some(0)];
        if std::is_x86_feature_detected!("avx") {
            modes.push(Some(AVX));
        }
        if std::is_x86_feature_detected!("avx2") {
            modes.push(Some(AVX | AVX2));
        }
        for mode in modes {
            let bin = match mode {
                Some(mask) => compile_with_cpu(&ir, |a| a.imm(R9, mask.into())).unwrap(),
                None => compiled.clone(),
            };
            let out = execute(&crate::backend::elf::emit_elf64(&bin, None));
            assert!(out.status.success(), "{mode:?} {out:?}");
            assert_eq!(String::from_utf8(out.stdout).unwrap(), expected, "{mode:?}");
        }
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn native_parity_select() {
        let ir = parity_loop();
        let compiled = compile_x86_64(&ir).unwrap();
        assert_eq!(
            Layout::allocate(
                &schedule_selects(&ir.functions[ir.entry.unwrap().0 as usize]),
                false
            )
            .spills,
            0
        );
        assert!(has_parity_select(&compiled.code));

        let out = execute(&crate::backend::elf::emit_elf64(&compiled, None));
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, b"-4\n");
    }

    pub fn checked_index(index: i64) -> IrProgram {
        let mut ir = source("function main() {}");
        let f = &mut ir.functions[ir.entry.unwrap().0 as usize];
        f.vreg_types = vec![IrType::Int, IrType::Ptr, IrType::Int];
        f.blocks[0].insts = vec![
            IrInst::ConstInt {
                dst: VReg(0),
                value: index,
            },
            IrInst::ListNew {
                dst: VReg(1),
                elems: vec![VReg(0)],
            },
            IrInst::Copy {
                dst: VReg(2),
                src: VReg(0),
            },
            IrInst::AssertInBounds {
                list: VReg(1),
                idx: VReg(2),
                reason: "index".into(),
            },
            IrInst::Nop,
        ];
        ir
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn native_bounds() {
        for (index, status) in [(-1, 1), (0, 0), (1, 1)] {
            let compiled = compile_x86_64(&checked_index(index)).unwrap();
            let output = execute(&crate::backend::elf::emit_elf64(&compiled, None));
            assert_eq!(output.status.code(), Some(status), "{output:?}");
        }
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn native_runtime_cases() {
        let compiled = compile_x86_64(&runtime_cases()).unwrap();
        let output = execute(&crate::backend::elf::emit_elf64(&compiled, None));
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        assert_eq!(String::from_utf8(output.stdout).unwrap(), RUNTIME_OUTPUT);
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    pub fn execute(bytes: &[u8]) -> std::process::Output {
        spawn_elf(bytes).wait_with_output().unwrap()
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    fn spawn_elf(bytes: &[u8]) -> std::process::Child {
        use std::fs;
        use std::io::Write;
        use std::os::unix::fs::PermissionsExt;
        use std::sync::atomic::{AtomicU64, Ordering};
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let path = std::env::temp_dir().join(format!(
            "clarity-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        let guard = SPAWN.lock().unwrap();
        let mut file = fs::File::create_new(&path).unwrap();
        file.write_all(bytes).unwrap();
        file.set_permissions(fs::Permissions::from_mode(0o755))
            .unwrap();
        drop(file);
        let child = std::process::Command::new(&path)
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn();
        drop(guard);
        fs::remove_file(path).unwrap();
        child.unwrap()
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn native_example() {
        let compiled = compile_x86_64(&example()).unwrap();
        let image = crate::backend::elf::emit_elf64(&compiled, None);
        eprintln!("ELF {} bytes, {:?}", image.len(), compiled.stats);
        let output = execute(&image);
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        assert_eq!(output.stdout, EXPECTED.as_bytes());
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn native_division_by_zero() {
        let mut ir = source("function main() {\n let n = 10 / 0\n print(\"{n}\")\n}");
        for block in &mut ir.functions[ir.entry.unwrap().0 as usize].blocks {
            block
                .insts
                .retain(|i| !matches!(i, IrInst::AssertNonZero { .. }));
        }
        let compiled = compile_x86_64(&ir).unwrap();
        let output = execute(&crate::backend::elf::emit_elf64(&compiled, None));
        assert_eq!(output.status.code(), Some(1));
        assert_eq!(output.stderr, b"clarity runtime trap\n");
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    fn check_native(src: &str, expected: &str) {
        let ir = source(src);
        let raw = compile_x86_64(&ir).unwrap();
        let out = execute(&crate::backend::elf::emit_elf64(&raw, None));
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, expected.as_bytes());
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn native_file_round_trip() {
        let dir = std::env::temp_dir().join(format!("clarity-io-{}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        let file = dir.join("data");
        let text = "café".repeat(2000);
        let src = format!(
            r#"
function main() {{
 let path = "{}"
 let missing = readFile(path)
 print(missing)
 writeFile(path,"{text}")
 let data = readFile(path)
 print(data)
 writeFile(path,"short")
}}
"#,
            file.display()
        );
        check_native(&src, &format!("\n{text}\n"));
        assert_eq!(std::fs::read(&file).unwrap(), b"short");
        std::fs::remove_file(file).unwrap();
        std::fs::remove_dir(dir).unwrap();
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn native_monotonic_clock() {
        check_native(
            r#"
function main() {
 let a = clockMs()
 let b = clockMs()
 let positive = a > 0
 let ordered = b >= a
 print("{positive} {ordered}")
}
"#,
            "true true\n",
        );
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn native_http_once() {
        use std::io::{Read, Write};
        use std::net::{TcpListener, TcpStream};
        use std::time::{Duration, Instant};
        let reservation = TcpListener::bind(("127.0.0.1", 0)).unwrap();
        let addr = reservation.local_addr().unwrap();
        let ir = source(&format!(
            r#"
function main() {{
 let sent = serveHttpOnce({}, "hello from clarity elf")
 print("{{sent}}")
}}
"#,
            addr.port()
        ));
        let image = crate::backend::elf::emit_elf64(&compile_x86_64(&ir).unwrap(), None);
        check_native(
            &format!(
                r#"
function main() {{
 let sent = serveHttpOnce({}, "busy")
 print("{{sent}}")
}}
"#,
                addr.port()
            ),
            "-1\n",
        );
        drop(reservation);
        let mut child = spawn_elf(&image);
        let timeout = Duration::from_secs(3);
        let deadline = Instant::now() + timeout;
        let mut client = loop {
            match TcpStream::connect(addr) {
                Ok(stream) => break stream,
                Err(e) if Instant::now() >= deadline || child.try_wait().unwrap().is_some() => {
                    let _ = child.kill();
                    let _ = child.wait();
                    panic!("server unavailable: {e}");
                }
                Err(_) => std::thread::sleep(Duration::from_millis(2)),
            }
        };
        client.set_read_timeout(Some(timeout)).unwrap();
        client
            .write_all(b"GET / HTTP/1.1\r\nHost: localhost\r\n\r\n")
            .unwrap();
        let mut response = String::new();
        if let Err(e) = client.read_to_string(&mut response) {
            let _ = child.kill();
            let _ = child.wait();
            panic!("reading HTTP response: {e}");
        }
        let output = child.wait_with_output().unwrap();
        assert!(output.status.success(), "{output:?}");
        assert_eq!(
            response,
            "HTTP/1.1 200 OK\r\nContent-Length: 22\r\nConnection: close\r\n\r\nhello from clarity elf"
        );
        assert_eq!(output.stdout, format!("{}\n", response.len()).as_bytes());
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn affine_wrapping_and_short_counts() {
        for op in ["<", "<="] {
            let mut src = format!(
                r#"
pure function work(n: Integer) returns Integer {{
 mutable acc = 1
 mutable i = 0
 while i {op} n {{
 set acc to acc * 3 + i - 1
 set i to i + 1
 }}
 return acc
}}
function main() {{
"#
            );
            let mut expected = String::new();
            for n in (-2..=8).chain([41, 63, 1000]) {
                let count = n + i64::from(op == "<=");
                let answer = (0..count).fold(1i64, |acc, i| {
                    acc.wrapping_mul(3).wrapping_add(i).wrapping_sub(1)
                });
                src.push_str(&format!(" print(\"{{work({n})}}\")\n"));
                expected.push_str(&format!("{answer}\n"));
            }
            if op == "<" {
                src.push_str(" print(\"{work(50000000)}\")\n");
                expected.push_str("319769564727014209\n");
            }
            src.push('}');
            let mut ir = source(&src);
            crate::ir::opt::optimize_program(&mut ir, crate::formal::smt::SolverMode::Builtin);
            let f = &ir.functions[0];
            assert!(
                affine_loop(f, 1, &Layout::allocate(f, false)).is_some(),
                "{}",
                crate::ir::format_ir(&ir)
            );
            let image = crate::backend::elf::emit_elf64(&compile_x86_64(&ir).unwrap(), None);
            let output = execute(&image);
            assert!(output.status.success(), "{output:?}");
            assert_eq!(output.stdout, expected.as_bytes());
        }
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    fn benchmark(name: &str, src: &str, expected: &str) {
        check_native(src, expected);
        let mut ir = source(src);
        crate::ir::opt::optimize_program(&mut ir, crate::formal::smt::SolverMode::Builtin);
        let compiled = compile_x86_64(&ir).unwrap();
        let image = crate::backend::elf::emit_elf64(&compiled, None);
        for _ in 0..5 {
            let start = std::time::Instant::now();
            let out = execute(&image);
            let elapsed = start.elapsed();
            assert!(out.status.success(), "{out:?}");
            assert_eq!(out.stdout, expected.as_bytes());
            eprintln!("{name} {elapsed:?}");
        }
    }
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn native_workloads() {
        benchmark(
            "arena",
            r#"
record Pair {
 x: Integer
 y: Integer
}
pure function runArena(n: Integer) returns Integer {
 mutable i = 0
 mutable acc = 0
 while i < n {
 let p = Pair { x: i + 1, y: i * 3 + 7 }
 set acc to acc + p.x + p.y
 set i to i + 1
 }
 return acc
}
function main() {
 print("{runArena(2000000)}")
}
"#,
            "8000012000000\n",
        );
        benchmark(
            "work",
            r#"
pure function step(x: Integer, y: Integer) returns Integer {
 return x * 3 + y - 1
}
pure function work(n: Integer) returns Integer {
 mutable acc = 0
 mutable i = 0
 while i < n {
 set acc to step(acc,i)
 set i to i + 1
 }
 return acc
}
function main() {
 print("{work(50000000)}")
}
"#,
            "6042324836294179136\n",
        );

        benchmark(
            "spin",
            r#"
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

function main() {
 print("{spin(200000000)}")
}
"#,
            "8207407846232922668\n",
        );

        benchmark(
            "fib",
            r#"
function fib(n: Integer) returns Integer {
 if n <= 1 { return n }
 return fib(n - 1) + fib(n - 2)
}
function main() {
 let result = fib(36)
 print("{result}")
}"#,
            "14930352\n",
        );
        benchmark(
            "sumMod",
            r#"
function sumMod(n: Integer) returns Integer {
 mutable acc = 0
 mutable i = 1
 while i <= n {
 set acc to (acc + i * 3) % 1000000007
 set i to i + 1
 }
 return acc
}
function main() {
 let result = sumMod(20000000)
 print("{result}")
}"#,
            "25800000\n",
        );
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn signed_constant_division() {
        let mut src = String::new();
        let mut main = String::from("function main() {\n");
        let mut expected = String::new();
        for (i, d) in [
            1i64,
            2,
            3,
            4,
            5,
            7,
            10,
            31,
            64,
            100,
            1000000007,
            1 << 32,
            (1 << 40) + 1,
            1 << 62,
            i64::MAX - 1,
            i64::MAX,
        ]
        .into_iter()
        .enumerate()
        {
            src.push_str(&format!("function divide{i}(x: Integer) {{\n let q = x / {d}\n let r = x % {d}\n print(\"{{q}} {{r}}\")\n}}\n"));
            for x in [
                i64::MIN,
                i64::MIN + 1,
                -d,
                -d + 1,
                -101,
                -1,
                0,
                1,
                101,
                d - 1,
                d,
                i64::MAX,
            ] {
                let arg = if x == i64::MIN {
                    "-9223372036854775807 - 1".to_string()
                } else {
                    x.to_string()
                };
                main.push_str(&format!(" divide{i}({arg})\n"));
                expected.push_str(&format!("{} {}\n", x / d, x % d));
            }
        }
        check_native(&format!("{src}{main}}}"), &expected);
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn register_calls_and_tail_recursion() {
        check_native(
            r#"
public capability Mix {
 function combine(a: Integer, b: Integer, c: Integer, d: Integer, e: Integer, f: Integer, g: Integer) returns Integer
}
function zero() returns Integer { return 7 }
function one(a: Integer) returns Integer { return a + 1 }
function two(a: Integer, b: Integer) returns Integer { return a - b }
function six(a: Integer, b: Integer, c: Integer, d: Integer, e: Integer, f: Integer) returns Integer {
 return a + 2*b + 3*c + 4*d + 5*e + 6*f
}
function eight(a: Integer, b: Integer, c: Integer, d: Integer, e: Integer, f: Integer, g: Integer, h: Integer) returns Integer {
 return six(a,b,c,d,e,f) + 7*g + 8*h
}
function rotate(n: Integer, x: Integer, y: Integer) returns Integer {
 if n <= 0 { return x }
 return rotate(n - 1, y, x)
}
function main() {
 let seed = one(zero())
 provide {
 Mix: {
 function combine(a: Integer, b: Integer, c: Integer, d: Integer, e: Integer, f: Integer, g: Integer) returns Integer {
 return eight(a,b,c,d,e,f,g,seed)
 }
 }
 } {
 let answer = Mix.combine(1,2,3,4,5,6,7)
 let diff = two(answer,seed)
 let swapped = rotate(1000001,answer,diff)
 print("{answer} {diff} {swapped}")
 }
}
"#,
            "204 196 196\n",
        );
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn multishot() {
        check_native(
            r#"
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

    print("{aborted} {oneShot} {multiShot}")
}
"#,
            "-404 47 66\n",
        );
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn loop_arena() {
        let ir = source(
            r#"function main() {
            mutable total = 0
            for each i from 0 to 500000 {
                let items = [i, i]
                set total to total + size of items
            }
            print("{total}")
        }"#,
        );
        let f = ir.func(ir.entry.unwrap());
        assert!(arena_blocks(f, &use_counts(f)).iter().any(|b| b.save));
        let mut bin = compile_x86_64(&ir).unwrap();
        let out = limited(&mut bin, 1);
        assert!(out.status.success());
        assert_eq!(out.stdout, b"1000000\n");
    }
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn bounded_arena() {
        let ir = source(
            r#"
function allocate(n: Integer) returns Integer {
 mutable items: List of Integer = []
 append n to items
 return size of items
}
function main() {
 mutable total = 0
 for each i from 0 to 500000 {
 set total to total + allocate(i)
 }
 print("{total}")
}
"#,
        );
        let mut compiled = compile_x86_64(&ir).unwrap();
        let output = limited(&mut compiled, 1);
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"500000\n");
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    fn limited(compiled: &mut CompiledX86_64, mib: i64) -> std::process::Output {
        // Fail before entering the program if setrlimit(RLIMIT_DATA) fails.
        let mut limit = Asm::default();
        limit.imm(Rax, mib << 20);
        limit.stack_reg(Rax, false);
        limit.stack_reg(Rax, false);
        limit.mov(Rsi, Rsp);
        limit.imm(Rdi, 2);
        limit.imm(Rax, 160);
        limit.bytes(&[0x0f, 0x05]);
        limit.test(Rax);
        limit.bytes(&[0x74, 2, 0x0f, 0x0b]);
        limit.lea(Rsp, Rsp, 16);
        compiled.entry_offset = compiled.code.len();
        limit.bytes(&[0xe9]);
        let offset = -((compiled.code.len() + limit.code.len() + 4) as i32);
        limit.bytes(&offset.to_le_bytes());
        compiled.code.extend(limit.code);
        execute(&crate::backend::elf::emit_elf64(compiled, None))
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn escaping_heap_gc_reclaims_long_lived_loop() {
        let ir = source(
            r#"
record Pair {
 x: Integer
 label: Text
}
function makePair(i: Integer) returns Pair {
 return Pair { x: i, label: "value={i}" }
}
function main() {
 mutable pair = makePair(0)
 let keep = makePair(42)
 mutable i = 0
 while i < 300000 {
 set i to i + 1
 set pair to makePair(i)
 }
 print("{pair.x} {pair.label} {keep.label}")
}
"#,
        );
        assert!(!saves_arena(&ir.functions[0]));
        let mut compiled = compile_x86_64(&ir).unwrap();
        let output = limited(&mut compiled, 4);
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"300000 value=300000 value=42\n");
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn gc_preserves_lists_across_arena_rewinds() {
        let ir = source(
            r#"
function labels(i: Integer) returns List of Text {
 mutable xs: List of Text = []
 append "first={i}" to xs
 append "last={i}" to xs
 return xs
}
function churn(n: Integer) returns Integer {
 mutable i = 0
 mutable count = 0
 while i < n {
 let xs = labels(i)
 let head = from xs take 1
 set count to count + size of head
 set i to i + 1
 }
 return count
}
function main() {
 let kept = labels(42)
 let one = churn(30000)
 let other = labels(7)
 let two = churn(30000)
 let a = kept[1] or default "missing"
 let b = other[0] or default "missing"
 print("{a} {b} {one} {two}")
}
"#,
        );
        assert!(saves_arena(&ir.functions[1]));
        let mut compiled = compile_x86_64(&ir).unwrap();
        let output = limited(&mut compiled, 4);
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"last=42 first=7 30000 30000\n");
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn recursion_cache_requires_purity_and_full_keys() {
        check_native(
            r#"
function tree(n: Integer) returns Integer {
 if n <= 0 { return n }
 return tree(n - 64) + tree(n - 1)
}
function noisy(n: Integer) returns Integer {
 print("{n}")
 if n <= 0 { return n }
 return noisy(n - 1) + noisy(n - 1)
}
function main() {
 let value = tree(65)
 let result = noisy(1)
 print("{value} {result}")
}
"#,
            "1\n0\n0\n-2079 0\n",
        );
    }

    #[test]
    fn arena_rejects_escaping_values() {
        let ir = source(
            r#"
function make(n: Integer) returns List of Integer {
 return [n]
}
function read(items: List of Integer) returns Integer {
 return size of items
}
function forward(n: Integer) returns Integer {
 return read([n])
}
function main() {
 print("{forward(42)}")
}
"#,
        );
        for name in ["make", "forward"] {
            let f = ir.functions.iter().find(|f| f.name == name).unwrap();
            assert!(!saves_arena(f));
        }
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn non_negative_constant_division_is_exact_and_sound() {
        // Verify non_negative_vregs proves LCG dividends non-negative while keeping
        // potentially negative parameter dividends conservatively signed.
        let ir = source(
            r#"
function lcg() returns Integer {
    mutable s = 1234567
    mutable acc = 0
    mutable i = 0
    while i < 10000 {
        set s to (s * 1103515245 + 12345) % 1000003
        set acc to acc + s
        set i to i + 1
    }
    return acc
}
function signedParam(x: Integer) returns Integer {
    return (x % 1000003) + (x / 1000003)
}
function main() {
    print("{lcg()} {signedParam(-1000005)} {signedParam(1000005)}")
}
"#,
        );
        let lcg_fn = ir.functions.iter().find(|f| f.name == "lcg").unwrap();
        let lcg_nn = non_negative_vregs(lcg_fn);
        let lcg_mod_lhs: Vec<VReg> = lcg_fn
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .filter_map(|i| match *i {
                IrInst::BinOp {
                    op: IrBinOp::Mod,
                    lhs,
                    ..
                } => Some(lhs),
                _ => None,
            })
            .collect();
        assert!(!lcg_mod_lhs.is_empty());
        assert!(
            lcg_mod_lhs.iter().all(|v| lcg_nn[v.0 as usize]),
            "expected all LCG mod dividends proved non-negative"
        );
        let sp_fn = ir
            .functions
            .iter()
            .find(|f| f.name == "signedParam")
            .unwrap();
        let sp_nn = non_negative_vregs(sp_fn);
        assert!(
            !sp_nn[sp_fn.param_vregs[0].0 as usize],
            "parameter must remain conservatively signed"
        );

        let mut s: i64 = 1234567;
        let mut acc: i64 = 0;
        for _ in 0..10000 {
            s = (s.wrapping_mul(1103515245).wrapping_add(12345)) % 1000003;
            acc = acc.wrapping_add(s);
        }
        let expected = format!(
            "{acc} {} {}\n",
            (-1000005i64 % 1000003) + (-1000005i64 / 1000003),
            (1000005i64 % 1000003) + (1000005i64 / 1000003),
        );
        check_native(
            r#"
function lcg() returns Integer {
    mutable s = 1234567
    mutable acc = 0
    mutable i = 0
    while i < 10000 {
        set s to (s * 1103515245 + 12345) % 1000003
        set acc to acc + s
        set i to i + 1
    }
    return acc
}
function signedParam(x: Integer) returns Integer {
    return (x % 1000003) + (x / 1000003)
}
function main() {
    print("{lcg()} {signedParam(-1000005)} {signedParam(1000005)}")
}
"#,
            &expected,
        );

        // Exhaustive boundary check on unsigned constant_division across [0, i64::MAX].
        let mut src = String::new();
        let mut main = String::from("function main() {\n");
        let mut exp = String::new();
        for (idx, d) in [
            2i64,
            3,
            4,
            5,
            7,
            64,
            97,
            1000003,
            1000000007,
            (1i64 << 62) + 3,
            i64::MAX,
        ]
        .into_iter()
        .enumerate()
        {
            src.push_str(&format!(
                "function u{idx}(x: Integer) returns Integer {{\n let v = clamp x between 0 and 9223372036854775807\n return (v / {d}) + (v % {d})\n}}\n"
            ));
            for x in [
                0i64,
                1,
                2,
                d - 1,
                d,
                d.saturating_add(1),
                i64::MAX - 1,
                i64::MAX,
            ] {
                main.push_str(&format!(" print(\"{{u{idx}({x})}}\")\n"));
                exp.push_str(&format!("{}\n", (x / d).wrapping_add(x % d)));
            }
        }
        main.push_str("}\n");
        src.push_str(&main);
        check_native(&src, &exp);
    }
}

// Expand the PE scalar kernels into ordinary control flow before frame layout.
// Native vector targets consume the original instructions directly.
pub(super) fn scalar_kernels(program: &IrProgram) -> std::borrow::Cow<'_, IrProgram> {
    use IrInst::*;
    let needs = |i: &IrInst| {
        matches!(
            i,
            ListDot { .. }
                | ListWeightedSum { .. }
                | MatMulSum { .. }
                | SimdFloatBatch { .. }
                | CoupledModSum { .. }
        )
    };
    if !program
        .functions
        .iter()
        .flat_map(|f| &f.blocks)
        .flat_map(|b| &b.insts)
        .any(needs)
    {
        return std::borrow::Cow::Borrowed(program);
    }
    let mut result = program.clone();
    for f in &mut result.functions {
        let mut next = f.blocks.iter().map(|b| b.id.0).max().unwrap_or(0) + 1;
        for mut b in std::mem::take(&mut f.blocks) {
            let term = b.term.clone();
            let insts = std::mem::take(&mut b.insts);
            f.blocks.push(b);
            let mut k = Kernel { f, next };
            for inst in insts {
                if needs(&inst) {
                    k.expand(inst)
                } else {
                    k.emit(inst)
                }
            }
            k.block().term = term;
            next = k.next;
        }
    }
    std::borrow::Cow::Owned(result)
}

use crate::ir::{IrBlock, SimdFloatOp, SlotId};

struct Kernel<'a> {
    f: &'a mut IrFunction,
    next: u32,
}
impl Kernel<'_> {
    fn block(&mut self) -> &mut IrBlock {
        self.f.blocks.last_mut().unwrap()
    }
    fn emit(&mut self, i: IrInst) {
        self.block().insts.push(i)
    }
    fn value(&mut self, ty: IrType, make: impl FnOnce(VReg) -> IrInst) -> VReg {
        let dst = VReg(self.f.vreg_types.len() as u32);
        self.f.vreg_types.push(ty);
        self.emit(make(dst));
        dst
    }
    fn int(&mut self, value: i64) -> VReg {
        self.value(IrType::Int, |dst| IrInst::ConstInt { dst, value })
    }
    fn float(&mut self, bits: u64) -> VReg {
        self.value(IrType::Float, |dst| IrInst::ConstFloat { dst, bits })
    }
    fn ty(&self, v: VReg) -> IrType {
        self.f.vreg_types[v.0 as usize]
    }
    fn bin(&mut self, lhs: VReg, op: IrBinOp, rhs: VReg) -> VReg {
        use IrBinOp::*;
        let ty = if matches!(op, Eq | Neq | Lt | Lte | Gt | Gte) {
            IrType::Bool
        } else {
            self.ty(lhs)
        };
        self.value(ty, |dst| IrInst::BinOp { dst, lhs, op, rhs })
    }
    fn slot(&mut self, val: VReg) -> SlotId {
        let slot = SlotId(self.f.slots.len() as u32);
        self.f.slots.push(("kernel".into(), self.ty(val)));
        self.set(slot, val);
        slot
    }
    fn set(&mut self, slot: SlotId, val: VReg) {
        self.emit(IrInst::StoreSlot { slot, val })
    }
    fn read(&mut self, slot: SlotId) -> VReg {
        self.value(self.f.slots[slot.0 as usize].1, |dst| IrInst::LoadSlot {
            dst,
            slot,
        })
    }
    fn add(&mut self, slot: SlotId, val: VReg) {
        let old = self.read(slot);
        let sum = self.bin(old, IrBinOp::Add, val);
        self.set(slot, sum);
    }
    fn select(&mut self, cond: VReg, then_val: VReg, else_val: VReg) -> VReg {
        self.value(self.ty(then_val), |dst| IrInst::Select {
            dst,
            cond,
            then_val,
            else_val,
        })
    }
    fn label(&mut self) -> BlockId {
        let id = BlockId(self.next);
        self.next += 1;
        id
    }
    fn bind(&mut self, id: BlockId) {
        self.f.blocks.push(IrBlock {
            id,
            label: format!("kernel.{}", id.0),
            insts: vec![],
            term: IrTerminator::Return(None),
        })
    }
    fn repeat(&mut self, n: VReg, body: impl FnOnce(&mut Self, VReg)) {
        let zero = self.int(0);
        let counter = self.slot(zero);
        let head = self.label();
        let then_bb = self.label();
        let else_bb = self.label();
        self.block().term = IrTerminator::Jump(head);
        self.bind(head);
        let i = self.read(counter);
        let cond = self.bin(i, IrBinOp::Lt, n);
        self.block().term = IrTerminator::Branch {
            cond,
            then_bb,
            else_bb,
        };
        self.bind(then_bb);
        body(self, i);
        let one = self.int(1);
        self.add(counter, one);
        self.block().term = IrTerminator::Jump(head);
        self.bind(else_bb);
    }
    fn get(&mut self, list: VReg, idx: VReg, ty: IrType) -> VReg {
        self.value(ty, |dst| IrInst::ListGet { dst, list, idx })
    }
    fn length(&mut self, list: VReg) -> VReg {
        self.value(IrType::Int, |dst| IrInst::ListLen { dst, list })
    }
    fn clamp(&mut self, n: VReg, list: VReg) -> VReg {
        let len = self.length(list);
        let less = self.bin(len, IrBinOp::Lt, n);
        self.select(less, len, n)
    }
    fn expand(&mut self, inst: IrInst) {
        use IrBinOp::*;
        use IrInst::*;
        let dst = inst.dst().unwrap();
        let ty = self.ty(dst);
        let zero = if ty == IrType::Float {
            self.float(0)
        } else {
            self.int(0)
        };
        let total = self.slot(zero);
        match inst {
            ListDot { lhs, rhs, len, .. } => {
                let n = self.clamp(len, lhs);
                let n = self.clamp(n, rhs);
                self.repeat(n, |k, i| {
                    let a = k.get(lhs, i, ty);
                    let b = k.get(rhs, i, ty);
                    let product = k.bin(a, Mul, b);
                    k.add(total, product)
                });
            }
            ListWeightedSum { terms, len, .. } => {
                let n = terms.iter().fold(len, |n, &(list, _)| self.clamp(n, list));
                for (list, w) in terms {
                    let sum = self.slot(zero);
                    self.repeat(n, |k, i| {
                        let v = k.get(list, i, ty);
                        k.add(sum, v)
                    });
                    let weight = self.int(w);
                    let sum = self.read(sum);
                    let product = self.bin(sum, Mul, weight);
                    self.add(total, product);
                }
            }
            MatMulSum {
                a,
                b,
                rows,
                inner,
                cols,
                ..
            } => {
                let z = self.int(0);
                let one = self.int(1);
                let positive = self.bin(inner, Gt, z);
                let divisor = self.select(positive, inner, one);
                let mut n = self.select(positive, rows, z);
                let positive = self.bin(cols, Gt, z);
                n = self.select(positive, n, z);
                for (list, dim) in [(a, rows), (b, cols)] {
                    let len = self.length(list);
                    let limit = self.bin(len, Div, divisor);
                    let valid = self.bin(dim, Lte, limit);
                    n = self.select(valid, n, z);
                }
                self.repeat(n, |k, i| {
                    let row = k.slot(zero);
                    let start = k.bin(i, Mul, inner);
                    k.repeat(cols, |k, j| {
                        let dot = k.slot(zero);
                        k.repeat(inner, |k, t| {
                            let ai = k.bin(start, Add, t);
                            let offset = k.bin(t, Mul, cols);
                            let bi = k.bin(offset, Add, j);
                            let x = k.get(a, ai, ty);
                            let y = k.get(b, bi, ty);
                            let product = k.bin(x, Mul, y);
                            k.add(dot, product)
                        });
                        let v = k.read(dot);
                        k.add(row, v)
                    });
                    let v = k.read(row);
                    k.add(total, v)
                });
            }
            CoupledModSum {
                steps,
                modulus,
                lanes,
                ..
            } => {
                let m = self.int(modulus);
                let state: Vec<_> = lanes.iter().map(|l| self.slot(l.init)).collect();
                self.repeat(steps, |k, _| {
                    let old: Vec<_> = state.iter().map(|&s| k.read(s)).collect();
                    for (i, l) in lanes.iter().enumerate() {
                        let mul = k.int(l.mul);
                        let mut t = k.bin(old[i], Mul, mul);
                        if let Some((j, w, new)) = l.other {
                            let j = j as usize;
                            let other = if new { k.read(state[j]) } else { old[j] };
                            let w = k.int(w);
                            let product = k.bin(other, Mul, w);
                            t = k.bin(t, Add, product);
                        }
                        let add = k.int(l.add);
                        let t = k.bin(t, Add, add);
                        let v = k.bin(t, Mod, m);
                        k.set(state[i], v);
                        let w = k.int(l.acc_weight);
                        let product = k.bin(v, Mul, w);
                        k.add(total, product)
                    }
                });
            }
            SimdFloatBatch {
                chains,
                steps,
                inputs,
                num_regs,
                init_ops,
                body_ops,
                result_reg,
                ..
            } => {
                let index = self.slot(zero);
                let one = self.float(1f64.to_bits());
                self.repeat(chains, |k, _| {
                    let regs: Vec<_> = (0..num_regs).map(|_| k.slot(zero)).collect();

                    let c = k.read(index);
                    k.set(regs[0], c);
                    for (&s, &v) in regs[1..].iter().zip(&inputs) {
                        k.set(s, v)
                    }
                    k.float_ops(&regs, &init_ops);
                    k.repeat(steps, |k, _| k.float_ops(&regs, &body_ops));
                    let v = k.read(regs[result_reg as usize]);
                    k.add(total, v);
                    k.add(index, one)
                });
            }
            _ => unreachable!(),
        }
        self.emit(LoadSlot { dst, slot: total })
    }
    fn float_ops(&mut self, regs: &[SlotId], ops: &[SimdFloatOp]) {
        use SimdFloatOp::*;
        let r = |i: u8| regs[i as usize];
        for op in ops {
            let (dst, v) = match *op {
                Const { dst, bits } => (dst, self.float(bits)),
                Copy { dst, src } => (dst, self.read(r(src))),
                Neg { dst, src } => {
                    let src = self.read(r(src));
                    (
                        dst,
                        self.value(IrType::Float, |dst| IrInst::UnaryOp {
                            dst,
                            src,
                            op: IrUnaryOp::Neg,
                        }),
                    )
                }
                Add { dst, lhs, rhs }
                | Sub { dst, lhs, rhs }
                | Mul { dst, lhs, rhs }
                | Div { dst, lhs, rhs } => {
                    let op = match op {
                        Add { .. } => IrBinOp::Add,
                        Sub { .. } => IrBinOp::Sub,
                        Mul { .. } => IrBinOp::Mul,
                        _ => IrBinOp::Div,
                    };
                    let a = self.read(r(lhs));
                    let b = self.read(r(rhs));
                    (dst, self.bin(a, op, b))
                }
                SelectCmp {
                    dst,
                    cmp,
                    lhs,
                    rhs,
                    then_v,
                    else_v,
                } => {
                    use IrBinOp::{Eq, Gt, Gte, Lt, Lte, Neq};
                    let a = self.read(r(lhs));
                    let b = self.read(r(rhs));
                    let cond = self.bin(a, [Lt, Lte, Gt, Gte, Eq, Neq][cmp as usize], b);
                    let yes = self.read(r(then_v));
                    let no = self.read(r(else_v));
                    (dst, self.select(cond, yes, no))
                }
            };
            self.set(r(dst), v)
        }
    }
}

// The PE allocator accepts RCX. Internal calls otherwise use the same
// register convention and table layout as the Linux map helper.
pub(super) fn pe_map_code(strings: bool) -> (Vec<u8>, Vec<usize>) {
    let mut a = Asm::default();
    a.map_runtime(strings, true);
    let mut allocations = Vec::new();
    for (at, label) in a.relative {
        if label == Alloc {
            allocations.push(at);
            continue;
        }
        let delta = a.labels[&label] as i32 - (at + 4) as i32;
        a.code[at..at + 4].copy_from_slice(&delta.to_le_bytes());
    }
    (a.code, allocations)
}
impl Asm {
    // Header: length, capacity, control pointer, key/value array pointer.
    // RDI = map, RSI = key, RDX = value/default, RCX = operation.
    fn map_runtime(&mut self, strings: bool, pe: bool) {
        self.bind(Map(strings));
        let saved = [Rbx, R14, R15, Rbp, Rcx];
        for r in saved {
            self.stack_reg(r, false);
        }
        let finish = self.local();
        let lookup = self.local();
        let grow = self.local();
        let allocate = self.local();
        let insert = self.local();
        let found = self.local();
        let arg = if pe { Rcx } else { Rdi };
        self.mov(Rbx, Rdi);
        self.mov(R14, Rsi);
        self.mov(R15, Rdx);
        self.test(Rcx);
        self.branch(NOT_EQUAL, lookup);
        self.imm(arg, 32);
        self.call(Alloc);
        self.mov(Rbx, Rax);
        self.imm(Rbp, 16);
        self.call(allocate);
        self.mov(Rax, Rbx);
        self.jump(finish);

        self.bind(allocate);
        self.imm(Rax, 0);
        self.store(Rbx, 0, Rax);
        self.store(Rbx, 8, Rbp);
        self.mov(arg, Rbp);
        self.operand(&[0x6b], arg, arg, None);
        self.bytes(&[17]);
        self.nested_call(Alloc);
        self.store(Rbx, 16, Rax);
        self.mov(Rdi, Rax);
        self.mov(Rcx, Rbp);
        self.bytes(&[0x48, 0xc1, 0xe9, 3]); // cap / 8 qwords (cap is always >= 16, power of 2)
        self.imm(Rax, 0x8080808080808080u64 as i64);
        self.bytes(&[0xf3, 0x48, 0xab]); // rep stosq
        self.store(Rbx, 24, Rdi);
        self.bytes(&[0xc3]);

        self.bind(lookup);
        self.load(R11, Rbx, 16);
        self.load(R10, Rbx, 8);
        if strings {
            self.imm(R9, 0xcbf29ce484222325u64 as i64);
            self.imm(Rdi, 0x100000001b3);
            self.load(Rcx, R14, 0);
            self.lea(Rsi, R14, 8);
            let hash = self.local();
            let ready = self.local();
            self.test(Rcx);
            self.branch(EQUAL, ready);
            self.bind(hash);
            self.bytes(&[0x0f, 0xb6, 0x06, 0x49, 0x31, 0xc1, 0x4c, 0x0f, 0xaf, 0xcf]);
            self.lea(Rsi, Rsi, 1);
            self.immediate(Rcx, Rbp, 1);
            self.branch(NOT_EQUAL, hash);
            self.bind(ready);
        } else {
            // Fast 1-multiply Fibonacci hash with upper-bit avalanche.
            self.imm(R9, 0x9e3779b97f4a7c15u64 as i64);
            self.operand(&[0x0f, 0xaf], R9, R14, None);
            self.mov(Rax, R9);
            self.bytes(&[0x48, 0xc1, 0xe8, 32, 0x49, 0x31, 0xc1]);
        }
        let group = self.local();
        let next = self.local();
        let miss = self.local();
        let candidates = if pe { next } else { self.local() };
        self.imm(Rbp, -1);
        if pe {
            self.mov(R8, R9);
            self.bytes(&[0x49, 0xc1, 0xe8, 7]);
            self.immediate(R9, Rsp, 127);
            self.immediate(R10, Rbp, 1);
            self.operand(&[0x21], R10, R8, None);
            self.stack_reg(R8, false);
            self.bind(group);
            self.bytes(&[0x43, 0x0f, 0xb6, 0x04, 0x03]); // movzx eax,byte [r11+r8]
            let occupied = self.local();
            self.immediate(Rax, Rdi, 128);
            self.branch(BELOW, occupied);
            self.test(Rbp);
            self.cmov(SIGN, Rbp, R8);
            self.immediate(Rax, Rdi, 128);
            self.branch(EQUAL, miss);
            self.jump(next);
            self.bind(occupied);
            self.cmp(Rax, R9);
            self.branch(NOT_EQUAL, next);
            self.mov(Rax, R8);
        } else {
            self.mov(R8, R9);
            self.bytes(&[0x49, 0xc1, 0xe8, 3]);
            self.immediate(R9, Rsp, 127);
            self.immediate(R10, Rbp, 16);
            self.operand(&[0x21], R10, R8, None);

            // Broadcast H2 with SSE2. XMM2 holds sixteen EMPTY bytes.
            self.movq_xmm_gpr(0, R9);
            self.bytes(&[
                0x66, 0x0f, 0x60, 0xc0, 0x66, 0x0f, 0x61, 0xc0, 0x66, 0x0f, 0x70, 0xc0, 0,
            ]);
            self.imm(Rax, 0x80808080);
            self.movq_xmm_gpr(2, Rax);
            self.bytes(&[0x66, 0x0f, 0x70, 0xd2, 0]);

            self.mov(Rax, R8);
            self.stack_reg(Rax, false);
            self.bind(group);
            self.bytes(&[0xf3, 0x43, 0x0f, 0x6f, 0x0c, 0x03]); // movdqu xmm1,[r11+r8]
            self.movapd(3, 1);
            self.bytes(&[0x66, 0x0f, 0x74, 0xd8, 0x66, 0x0f, 0xd7, 0xd3]);
            self.bind(candidates);
            self.test(Rdx);
            self.branch(EQUAL, next);
            self.bytes(&[0x48, 0x0f, 0xbc, 0xc2]); // bsf rax,rdx
            self.lea(Rcx, Rdx, -1);
            self.operand(&[0x21], Rcx, Rdx, None);
            self.operand(&[1], R8, Rax, None);
        }
        self.load(Rdi, Rbx, 24);
        self.indexed(0x8d, Rdi, Rdi, Rax, 3);
        self.indexed(0x8b, Rdi, Rdi, Rax, 3);
        if strings {
            self.load(Rcx, Rdi, 0);
            self.operand(&[0x3b], Rcx, R14, Some(0));
            self.branch(NOT_EQUAL, candidates);
            self.lea(Rsi, R14, 8);
            self.lea(Rdi, Rdi, 8);
            self.bytes(&[0xf3, 0xa6]);
        } else {
            self.cmp(Rdi, R14);
        }
        self.branch(EQUAL, found);
        self.jump(candidates);

        self.bind(next);
        if !pe {
            let occupied = self.local();
            self.test(Rbp);
            self.branch(NOT_SIGN, occupied);
            self.bytes(&[0x66, 0x0f, 0xd7, 0xc1, 0x48, 0x0f, 0xbc, 0xc0]);
            self.branch(EQUAL, occupied);
            self.indexed(0x8d, Rbp, R8, Rax, 0);
            self.bind(occupied);
            self.bytes(&[0x66, 0x0f, 0x74, 0xca, 0x66, 0x0f, 0xd7, 0xc1]);
            self.test(Rax);
            self.branch(NOT_EQUAL, miss);
        }
        self.immediate(R8, Rax, if pe { 1 } else { 16 });
        self.operand(&[0x21], R10, R8, None);
        self.operand(&[0x3b], R8, Rsp, Some(0));
        self.branch(NOT_EQUAL, group);

        self.bind(miss);
        self.stack_reg(Rax, true);
        self.load(Rcx, Rsp, 0);
        self.immediate(Rcx, Rdi, 1);
        let absent = self.local();
        self.branch(NOT_EQUAL, absent);
        self.load(Rax, Rbx, 0);
        self.load(Rcx, Rbx, 8);
        // SwissTable 7/8 (87.5%) max load factor: 14 of 16 slots per SSE2 group.
        self.bytes(&[0x48, 0x6b, 0xc9, 7, 0x48, 0xc1, 0xe9, 3]);
        self.cmp(Rax, Rcx);
        self.branch(ABOVE_EQUAL, grow);
        self.immediate(Rax, Rax, 1);
        self.store(Rbx, 0, Rax);
        self.mov(Rax, Rbp);
        self.bytes(&[0x45, 0x88, 0x0c, 0x03]); // [r11+rax] = r9b
        self.jump(insert);
        self.bind(absent);
        self.imm(Rax, 0);
        self.immediate(Rcx, Rdi, 2);
        self.cmov(EQUAL, Rax, R15);
        self.jump(finish);

        self.bind(found);
        self.stack_reg(Rcx, true);
        self.load(Rcx, Rsp, 0);
        self.immediate(Rcx, Rdi, 4);
        let present = self.local();
        self.branch(NOT_EQUAL, present);
        self.bytes(&[0x41, 0xc6, 0x04, 0x03, 0xfe]);
        self.load(Rcx, Rbx, 0);
        self.lea(Rcx, Rcx, -1);
        self.store(Rbx, 0, Rcx);
        self.load(Rdi, Rbx, 24);
        self.bytes(&[0x48, 0xc1, 0xe0, 4]);
        self.operand(&[1], Rax, Rdi, None);
        self.imm(Rax, 0);
        self.store(Rdi, 0, Rax);
        self.store(Rdi, 8, Rax);
        self.jump(finish);
        self.bind(present);
        self.immediate(Rcx, Rdi, 1);
        self.branch(EQUAL, insert);
        self.load(Rdi, Rbx, 24);
        self.bytes(&[0x48, 0xc1, 0xe0, 4]);
        self.operand(&[1], Rax, Rdi, None);
        self.load(Rax, Rdi, 8);
        self.imm(Rdx, 1);
        self.immediate(Rcx, Rdi, 3);
        self.cmov(EQUAL, Rax, Rdx);
        self.jump(finish);
        self.bind(insert);
        self.load(Rdi, Rbx, 24);
        self.bytes(&[0x48, 0xc1, 0xe0, 4]);
        self.operand(&[1], Rax, Rdi, None);
        self.store(Rdi, 0, R14);
        self.store(Rdi, 8, R15);
        self.jump(finish);

        self.bind(grow);
        if !strings && !pe {
            // Direct non-recursive rehash: all old entries are unique and the new table is empty.
            self.load(Rax, Rbx, 0);
            self.load(Rbp, Rbx, 8);
            self.stack_reg(Rax, false);
            self.stack_reg(R11, false);
            self.stack_reg(Rbp, false);
            self.operand(&[1], Rbp, Rbp, None);
            self.call(allocate);
            self.stack_reg(Rbp, true); // old_cap
            self.stack_reg(R11, true); // old_ctrl
            self.stack_reg(Rax, true); // old_len
            self.store(Rbx, 0, Rax);
            self.mov(Rsi, R11);
            self.operand(&[1], Rbp, Rsi, None); // old_kv = old_ctrl + old_cap
            self.load(Rdx, Rbx, 16); // new_ctrl
            self.load(Rdi, Rbx, 24); // new_kv
            self.load(R10, Rbx, 8); // new_cap
            self.immediate(R10, Rbp, 16); // group mask = new_cap - 16
            let scan = self.local();
            let skip = self.local();
            let probe = self.local();
            let place = self.local();
            self.bind(scan);
            self.lea(Rbp, Rbp, -1);
            self.bytes(&[0x41, 0xf6, 0x04, 0x2b, 0x80]); // test byte [r11+rbp], 0x80
            self.branch(NOT_EQUAL, skip);
            self.mov(Rax, Rbp);
            self.bytes(&[0x48, 0xc1, 0xe0, 4]); // shl rax, 4
            self.indexed(0x8b, Rcx, Rsi, Rax, 0); // key = [old_kv + old_idx*16]
            self.bytes(&[0xf3, 0x0f, 0x7e, 0x44, 0x06, 0x08]); // movq xmm0, [old_kv + old_idx*16 + 8]
            self.imm(R9, 0x9e3779b97f4a7c15u64 as i64);
            self.operand(&[0x0f, 0xaf], R9, Rcx, None);
            self.mov(Rax, R9);
            self.bytes(&[0x48, 0xc1, 0xe8, 32, 0x49, 0x31, 0xc1]);
            self.mov(R8, R9);
            self.bytes(&[0x49, 0xc1, 0xe8, 3]);
            self.immediate(R9, Rsp, 127);
            self.operand(&[0x21], R10, R8, None);
            self.bind(probe);
            self.bytes(&[0xf3, 0x42, 0x0f, 0x6f, 0x0c, 0x02]); // movdqu xmm1, [new_ctrl + r8]
            self.bytes(&[0x66, 0x0f, 0xd7, 0xc1]); // pmovmskb eax, xmm1 (sign bit = EMPTY)
            self.test(Rax);
            self.branch(NOT_EQUAL, place);
            self.immediate(R8, Rax, 16);
            self.operand(&[0x21], R10, R8, None);
            self.jump(probe);
            self.bind(place);
            self.bytes(&[0x48, 0x0f, 0xbc, 0xc0]); // bsf rax, rax
            self.operand(&[1], R8, Rax, None); // slot = r8 + bit
            self.bytes(&[0x44, 0x88, 0x0c, 0x02]); // mov [new_ctrl + slot], r9b
            self.bytes(&[0x48, 0xc1, 0xe0, 4]); // shl rax, 4
            self.indexed(0x89, Rcx, Rdi, Rax, 0); // [new_kv + slot*16] = key
            self.bytes(&[0x66, 0x0f, 0xd6, 0x44, 0x07, 0x08]); // movq [new_kv + slot*16 + 8], xmm0
            self.bind(skip);
            self.test(Rbp);
            self.branch(NOT_EQUAL, scan);
            self.jump(lookup);
        } else {
            self.load(Rbp, Rbx, 8);
            self.stack_reg(R11, false);
            self.stack_reg(Rbp, false);
            self.operand(&[1], Rbp, Rbp, None);
            self.call(allocate);
            let scan = self.local();
            let skip = self.local();
            self.bind(scan);
            self.load(Rbp, Rsp, 0);
            self.lea(Rbp, Rbp, -1);
            self.store(Rsp, 0, Rbp);
            self.load(R11, Rsp, 8);
            self.mov(Rax, Rbp);
            self.bytes(&[0x41, 0xf6, 0x04, 0x03, 0x80]);
            self.branch(NOT_EQUAL, skip);
            self.load(Rdi, Rbx, 8);
            self.bytes(&[0x48, 0xd1, 0xef]);
            self.operand(&[1], R11, Rdi, None);
            self.bytes(&[0x48, 0xc1, 0xe0, 4]);
            self.operand(&[1], Rax, Rdi, None);
            self.load(Rsi, Rdi, 0);
            self.load(Rdx, Rdi, 8);
            self.mov(Rdi, Rbx);
            self.imm(Rcx, 1);
            self.call(Map(strings));
            self.bind(skip);
            self.test(Rbp);
            self.branch(NOT_EQUAL, scan);
            self.lea(Rsp, Rsp, 16);
            self.jump(lookup);
        }
        self.bind(finish);
        for r in saved.into_iter().rev() {
            self.stack_reg(r, true);
        }
        self.bytes(&[0xc3]);

        // Dedicated zero-push leaf lookup for Linux integer-key MapGetOrDefault.
        // RDI = map, RSI = key, RDX = default -> RAX = value or default.
        if !strings && !pe {
            self.bind(MapGetWord);
            self.load(R11, Rdi, 16); // ctrl
            self.load(R10, Rdi, 8); // cap
            self.load(Rcx, Rdi, 24); // kv_base
            self.imm(R9, 0x9e3779b97f4a7c15u64 as i64);
            self.operand(&[0x0f, 0xaf], R9, Rsi, None);
            self.mov(Rax, R9);
            self.bytes(&[0x48, 0xc1, 0xe8, 32, 0x49, 0x31, 0xc1]);
            self.mov(R8, R9);
            self.bytes(&[0x49, 0xc1, 0xe8, 3]);
            self.immediate(R9, Rsp, 127);
            self.immediate(R10, Rbp, 16);
            self.operand(&[0x21], R10, R8, None);
            self.bytes(&[0x45, 0x69, 0xc9, 0x01, 0x01, 0x01, 0x01]); // imul r9d, r9d, 0x01010101
            self.movq_xmm_gpr(0, R9);
            self.bytes(&[0x66, 0x0f, 0x70, 0xc0, 0]); // pshufd xmm0, xmm0, 0
            self.mov(Rdi, R8); // start group (zero-latency GPR rename; Rdi no longer needed)
            let grp = self.local();
            let cand = self.local();
            let nxt = self.local();
            let hit = self.local();
            let ret_def = self.local();
            self.bind(grp);
            self.bytes(&[0xf3, 0x43, 0x0f, 0x6f, 0x0c, 0x03]); // movdqu xmm1, [r11+r8]
            self.bytes(&[0x66, 0x0f, 0x74, 0xc8, 0x66, 0x0f, 0xd7, 0xc1]); // pcmpeqb xmm1,xmm0; pmovmskb eax,xmm1
            self.test(Rax);
            self.branch(EQUAL, nxt);
            self.bind(cand);
            self.bytes(&[0x4c, 0x0f, 0xbc, 0xc8]); // bsf r9, rax
            self.operand(&[1], R8, R9, None); // add r9, r8
            self.bytes(&[0x49, 0xc1, 0xe1, 4]); // shl r9, 4
            self.indexed(0x39, Rsi, Rcx, R9, 0); // cmp [rcx+r9], rsi
            self.branch(EQUAL, hit);
            self.lea(R9, Rax, -1);
            self.operand(&[0x21], R9, Rax, None); // rax &= rax - 1
            self.branch(NOT_EQUAL, cand);
            self.bind(nxt);
            self.bytes(&[0xf3, 0x43, 0x0f, 0x6f, 0x0c, 0x03]); // reload ctrl group (in L1)
            self.imm(Rax, 0x80808080);
            self.movq_xmm_gpr(2, Rax);
            self.bytes(&[0x66, 0x0f, 0x70, 0xd2, 0]);
            self.bytes(&[0x66, 0x0f, 0x74, 0xca, 0x66, 0x0f, 0xd7, 0xc1]); // pcmpeqb xmm1,xmm2; pmovmskb eax,xmm1
            self.test(Rax);
            self.branch(NOT_EQUAL, ret_def);
            self.immediate(R8, Rax, 16);
            self.operand(&[0x21], R10, R8, None);
            self.cmp(R8, Rdi);
            self.branch(NOT_EQUAL, grp);
            self.bind(ret_def);
            self.mov(Rax, Rdx);
            self.bytes(&[0xc3]);
            self.bind(hit);
            self.indexed_disp(0x8b, Rax, Rcx, R9, 0, 8); // mov rax, [rcx+r9+8]
            self.bytes(&[0xc3]);

            // Dedicated zero-push leaf insert for Linux integer-key MapSet.
            // RDI = map, RSI = key, RDX = val. Tail-jumps to Map(false) on grow or tombstone.
            self.bind(MapSetWord);
            let set_slow = self.local();
            self.load(Rax, Rdi, 0); // len
            self.load(R10, Rdi, 8); // cap
            self.mov(Rcx, R10);
            self.bytes(&[0x48, 0x6b, 0xc9, 7, 0x48, 0xc1, 0xe9, 3]); // cap * 7 / 8
            self.cmp(Rax, Rcx);
            self.branch(ABOVE_EQUAL, set_slow);
            self.load(R11, Rdi, 16); // ctrl
            self.load(Rcx, Rdi, 24); // kv_base
            self.imm(R9, 0x9e3779b97f4a7c15u64 as i64);
            self.operand(&[0x0f, 0xaf], R9, Rsi, None);
            self.mov(Rax, R9);
            self.bytes(&[0x48, 0xc1, 0xe8, 32, 0x49, 0x31, 0xc1]);
            self.mov(R8, R9);
            self.bytes(&[0x49, 0xc1, 0xe8, 3]);
            self.immediate(R9, Rsp, 127);
            self.immediate(R10, Rbp, 16);
            self.operand(&[0x21], R10, R8, None);
            self.bytes(&[0x45, 0x69, 0xc9, 0x01, 0x01, 0x01, 0x01]);
            self.movq_xmm_gpr(0, R9);
            self.bytes(&[0x66, 0x0f, 0x70, 0xc0, 0]);
            let sgrp = self.local();
            let scand = self.local();
            let snxt = self.local();
            let splace = self.local();
            let supd = self.local();
            self.bind(sgrp);
            self.bytes(&[0xf3, 0x43, 0x0f, 0x6f, 0x0c, 0x03]); // movdqu xmm1, [r11+r8]
            self.movapd(3, 1);
            self.bytes(&[0x66, 0x0f, 0x74, 0xd8, 0x66, 0x0f, 0xd7, 0xc3]); // pcmpeqb xmm3,xmm0; pmovmskb eax,xmm3
            self.test(Rax);
            self.branch(EQUAL, snxt);
            self.bind(scand);
            self.bytes(&[0x4c, 0x0f, 0xbc, 0xc8]); // bsf r9, rax
            self.operand(&[1], R8, R9, None);
            self.bytes(&[0x49, 0xc1, 0xe1, 4]);
            self.indexed(0x39, Rsi, Rcx, R9, 0);
            self.branch(EQUAL, supd);
            self.lea(R9, Rax, -1);
            self.operand(&[0x21], R9, Rax, None);
            self.branch(NOT_EQUAL, scand);
            self.bind(snxt);
            self.bytes(&[0x66, 0x0f, 0xd7, 0xc1]); // pmovmskb eax, xmm1 (bit 7 = EMPTY or DELETED)
            self.test(Rax);
            self.branch(NOT_EQUAL, splace);
            self.immediate(R8, Rax, 16);
            self.operand(&[0x21], R10, R8, None);
            self.jump(sgrp);
            self.bind(splace);
            self.bytes(&[0x4c, 0x0f, 0xbc, 0xc8]); // bsf r9, rax
            self.operand(&[1], R8, R9, None);
            self.bytes(&[0x43, 0x80, 0x3c, 0x0b, 0x80]); // cmp byte [r11+r9], 0x80
            self.branch(NOT_EQUAL, set_slow);
            self.movq_gpr_xmm(Rax, 0); // al = h2
            self.bytes(&[0x43, 0x88, 0x04, 0x0b]); // mov byte [r11+r9], al
            self.bytes(&[0x49, 0xc1, 0xe1, 4]);
            self.indexed(0x89, Rsi, Rcx, R9, 0);
            self.indexed_disp(0x89, Rdx, Rcx, R9, 0, 8);
            self.load(Rax, Rdi, 0);
            self.lea(Rax, Rax, 1);
            self.store(Rdi, 0, Rax);
            self.bytes(&[0xc3]);
            self.bind(supd);
            self.indexed_disp(0x89, Rdx, Rcx, R9, 0, 8);
            self.bytes(&[0xc3]);
            self.bind(set_slow);
            self.imm(Rcx, 1);
            self.jump(Map(false));
        }
    }
}

impl Asm {
    // Pool header at R15: generation, pending, count, function, two arguments,
    // length, and one result word per worker. Only the caller publishes jobs.
    fn futex(&mut self, offset: i32, wake: bool) {
        self.lea(Rdi, R15, offset);
        self.imm(Rsi, if wake { 129 } else { 128 }); // FUTEX_{WAKE,WAIT}_PRIVATE
        if wake {
            self.imm(Rdx, 8);
        } else {
            self.imm(R10, 0);
        }
        self.syscall(202);
    }
    fn parallel_sum(&mut self, chunk: Label, float: bool) {
        self.relative(&[0x48, 0x8d, 0x3d], chunk);
        self.call(Dispatch);
        self.load(Rdi, R13, POOL);
        self.load(Rcx, Rdi, 16);
        self.imm(Rax, 0);
        if float {
            self.bytes(&[0x66, 0x0f, 0xef, 0xc0]);
        }
        let sum = self.local();
        self.bind(sum);
        if float {
            self.sd_mem(0x58, 0, Rdi, 56);
        } else {
            self.operand(&[3], Rax, Rdi, Some(56));
        }
        self.lea(Rdi, Rdi, 8);
        self.immediate(Rcx, Rbp, 1);
        self.branch(NOT_EQUAL, sum);
        if float {
            self.movq_gpr_xmm(Rax, 0);
        }
    }
    // Advance the seed by the chunk offset using squared affine transforms.
    fn jump_seed(&mut self, f: Recurrence) {
        let step = self.local();
        let square = self.local();
        let done = self.local();
        self.imm(R8, f.mul);
        self.imm(R9, f.add);
        self.imm(R10, f.modulus);
        self.bind(step);
        self.test(Rdi);
        self.branch(EQUAL, done);
        self.bytes(&[0x40, 0xf6, 0xc7, 1]);
        self.branch(EQUAL, square);
        self.affine_remainder(Rsi, true);
        self.bind(square);
        self.affine_remainder(R9, true);
        self.affine_remainder(R8, false);
        self.bytes(&[0x48, 0xd1, 0xef]);
        self.jump(step);
        self.bind(done);
    }
    fn affine_remainder(&mut self, r: Reg, add: bool) {
        self.mov(Rax, r);
        self.operand(&[0x0f, 0xaf], Rax, R8, None);
        if add {
            self.operand(&[1], R9, Rax, None);
        }
        self.imm(Rdx, 0);
        self.bytes(&[0x49, 0xf7, 0xf2]);
        self.mov(r, Rdx);
    }
    fn worker_pool(&mut self) {
        let publish = self.local();
        let child = self.local();
        let failed = self.local();
        let launch = self.local();
        let caller = self.local();
        let run = self.local();
        self.bind(PoolSize);
        for r in [Rbx, R14, R15] {
            self.stack_reg(r, false);
        }
        self.load(R15, R13, POOL);
        self.load(Rax, R15, 16);
        self.test(Rax);
        self.branch(NOT_EQUAL, publish);

        // Count set bits in the returned affinity mask without requiring POPCNT.
        self.lea(Rsp, Rsp, -128);
        self.imm(Rdi, 0);
        self.imm(Rsi, 128);
        self.mov(Rdx, Rsp);
        self.syscall(204);
        self.imm(Rbx, 0);
        let counted = self.local();
        let word = self.local();
        let bit = self.local();
        let next = self.local();
        self.test(Rax);
        self.branch(LESS_EQUAL, counted);
        self.bind(word);
        self.immediate(Rax, Rbp, 8);
        self.indexed(0x8b, Rcx, Rsp, Rax, 0);
        self.bind(bit);
        self.test(Rcx);
        self.branch(EQUAL, next);
        self.lea(Rbx, Rbx, 1);
        self.immediate(Rbx, Rdi, 8);
        self.branch(EQUAL, counted);
        self.lea(Rdx, Rcx, -1);
        self.operand(&[0x21], Rdx, Rcx, None);
        self.jump(bit);
        self.bind(next);
        self.test(Rax);
        self.branch(NOT_EQUAL, word);
        self.bind(counted);
        self.lea(Rsp, Rsp, 128);
        self.imm(R14, 1);
        self.cmp(Rbx, R14);
        self.branch(LESS_EQUAL, failed);
        self.bind(launch);
        self.imm(Rdi, 0);
        self.imm(Rsi, 65536);
        self.imm(Rdx, 3);
        self.imm(R10, 0x22);
        self.imm(R8, -1);
        self.imm(R9, 0);
        self.syscall(9);
        self.test(Rax);
        self.branch(SIGN, failed);
        self.lea(Rsi, Rax, 65536);
        self.imm(Rdi, 0x10f00);
        self.syscall(56);
        self.test(Rax);
        self.branch(EQUAL, child);
        self.branch(SIGN, failed);
        self.lea(R14, R14, 1);
        self.cmp(R14, Rbx);
        self.branch(BELOW, launch);
        self.store(R15, 16, R14);
        self.jump(publish);
        self.bind(failed);
        self.imm(Rax, 1);
        self.store(R15, 16, Rax);
        self.bind(publish);
        self.load(Rax, R15, 16);
        for r in [R15, R14, Rbx] {
            self.stack_reg(r, true);
        }
        self.bytes(&[0xc3]);
        self.bind(Dispatch);
        for r in [Rbx, R14, R15] {
            self.stack_reg(r, false);
        }
        self.load(R15, R13, POOL);
        self.store(R15, 24, Rdi);
        self.store(R15, 32, Rsi);
        self.store(R15, 40, Rdx);
        self.store(R15, 48, Rcx);
        self.call(PoolSize);
        self.immediate(Rax, Rbp, 1);
        self.store(R15, 8, Rax);
        self.branch(EQUAL, caller);
        self.bytes(&[0xf0, 0x41, 0xff, 0x07]); // lock inc dword [r15]
        self.futex(0, true);
        self.bind(caller);
        self.imm(R14, 0);
        self.call(run);
        let join = self.local();
        let complete = self.local();
        let wait = self.local();
        self.imm(Rcx, 128);
        self.bind(join);
        self.load(Rdx, R15, 8);
        self.test(Rdx);
        self.branch(EQUAL, complete);
        self.test(Rcx);
        self.branch(EQUAL, wait);
        self.bytes(&[0xf3, 0x90]);
        self.lea(Rcx, Rcx, -1);
        self.jump(join);
        self.bind(wait);
        self.futex(8, false);
        self.imm(Rcx, 0);
        self.jump(join);
        self.bind(complete);
        for r in [R15, R14, Rbx] {
            self.stack_reg(r, true);
        }
        self.bytes(&[0xc3]);

        // Each child owns its stack and remembers the last generation it ran.
        let idle = self.local();
        let work = self.local();
        self.bind(child);
        self.imm(Rbx, 0);
        self.bind(idle);
        self.load(Rax, R15, 0);
        self.cmp(Rax, Rbx);
        self.branch(NOT_EQUAL, work);
        self.mov(Rdx, Rbx);
        self.futex(0, false);
        self.jump(idle);
        self.bind(work);
        self.mov(Rbx, Rax);
        self.call(run);
        self.bytes(&[0xf0, 0x41, 0xff, 0x4f, 8]); // lock dec dword [r15+8]
        self.branch(NOT_EQUAL, idle);
        self.futex(8, true);
        self.jump(idle);

        // All workers get floor(n / W) elements. The last takes the remainder.
        self.bind(run);
        self.load(Rax, R15, 48);
        self.imm(Rdx, 0);
        self.bytes(&[0x49, 0xf7, 0x77, 16]); // div qword [r15+16]
        self.mov(Rdi, Rax);
        self.operand(&[0x0f, 0xaf], Rdi, R14, None);
        self.mov(Rcx, Rax);
        self.operand(&[1], Rdx, Rax, None);
        self.lea(Rdx, R14, 1);
        self.operand(&[0x3b], Rdx, R15, Some(16));
        self.cmov(EQUAL, Rcx, Rax);
        self.load(Rsi, R15, 32);
        self.load(Rdx, R15, 40);
        self.stack_reg(Rbp, false);
        self.bytes(&[0x41, 0xff, 0x57, 24]);
        self.stack_reg(Rbp, true);
        self.indexed_disp(0x89, Rax, R15, R14, 3, 56);
        self.bytes(&[0xc3]);
    }
}

impl Asm {
    // Limit temporary storage independently of the input dimensions. Workers
    // write disjoint rows/chains, then the caller folds each page in order.
    fn ordered_kernel(&mut self, args: &[VReg], matrix: bool, emit: impl FnOnce(&mut Self)) {
        const PAGE: i32 = 16384;
        let frame = PAGE + 32 + args.len() as i32 * 8;
        self.lea(Rsp, Rsp, -frame);
        for (i, &v) in args.iter().enumerate() {
            self.get(Rax, v);
            self.store(Rsp, PAGE + 32 + 8 * i as i32, Rax);
        }
        let done = self.local();
        let chunk = self.local();
        let page = self.local();
        let serial = self.local();
        let fold = self.local();
        self.imm(Rax, 0);
        self.store(Rsp, PAGE, Rax);
        self.store(Rsp, PAGE + 8, Rax);
        self.load(Rcx, Rsp, PAGE + 32);
        self.test(Rcx);
        self.branch(LESS_EQUAL, done);
        if matrix {
            // Use checked products so a wrapped dimension cannot pass the bounds guard.
            for (dim, list) in [(0, 24), (16, 32)] {
                self.load(Rax, Rsp, PAGE + 32 + dim);
                self.test(Rax);
                self.branch(LESS_EQUAL, done);
                self.load(Rdx, Rsp, PAGE + 40);
                self.test(Rdx);
                self.branch(LESS_EQUAL, done);
                self.operand(&[0x0f, 0xaf], Rax, Rdx, None);
                self.branch(0, done);
                self.load(Rdi, Rsp, PAGE + 32 + list);
                self.operand(&[0x3b], Rax, Rdi, Some(0));
                self.branch(GREATER, done);
                self.load(Rdi, Rdi, 16);
                self.store(Rsp, PAGE + 32 + list, Rdi);
            }
        }
        self.bind(page);
        self.lea(Rsi, Rsp, PAGE + 32);
        self.mov(Rdx, Rsp);
        self.load(Rcx, Rsi, 0);
        self.operand(&[0x2b], Rcx, Rsi, Some(-24));
        self.imm(Rax, (PAGE / 8).into());
        self.cmp(Rcx, Rax);
        self.cmov(GREATER, Rcx, Rax);
        self.store(Rsi, -16, Rcx);
        self.immediate(Rcx, Rdi, 16);
        self.branch(LESS, serial);
        self.load(Rax, Rsi, 8);
        self.test(Rax);
        self.branch(LESS_EQUAL, serial);
        let parallel = self.local();
        if matrix {
            self.operand(&[0x0f, 0xaf], Rax, Rsi, Some(16));
        }
        self.operand(&[0x0f, 0xaf], Rax, Rsi, Some(0));
        self.branch(0, parallel);
        self.immediate(Rax, Rdi, 2_000_000);
        self.branch(LESS, serial);
        self.bind(parallel);
        self.relative(&[0x48, 0x8d, 0x3d], chunk);
        self.call(Dispatch);
        self.jump(fold);
        self.bind(serial);
        self.imm(Rdi, 0);
        self.call(chunk);
        self.bind(fold);
        self.load_sd(0, Rsp, PAGE);
        self.mov(Rdx, Rsp);
        self.load(Rcx, Rsp, PAGE + 16);
        self.operand(&[1], Rcx, Rsp, Some(PAGE + 8));
        let next = self.local();
        self.bind(next);
        self.sd_mem(0x58, 0, Rdx, 0);
        self.lea(Rdx, Rdx, 8);
        self.immediate(Rcx, Rbp, 1);
        self.branch(NOT_EQUAL, next);
        self.store_sd(Rsp, PAGE, 0);
        self.load(Rax, Rsp, PAGE + 8);
        self.operand(&[0x3b], Rax, Rsp, Some(PAGE + 32));
        self.branch(LESS, page);
        self.jump(done);
        self.bind(chunk);
        self.indexed(0x8d, Rdx, Rdx, Rdi, 3);
        self.operand(&[3], Rdi, Rsi, Some(-24));
        emit(self);
        self.bytes(&[0xc3]);
        self.bind(done);
        self.load(Rax, Rsp, PAGE);
        self.lea(Rsp, Rsp, frame);
    }

    fn matrix_rows(&mut self) {
        self.stack_reg(Rbp, false);
        self.stack_reg(Rbx, false);
        self.lea(Rsp, Rsp, -80);
        self.store_sd(Rsp, 64, 6);
        self.load(Rbp, Rsi, 24);
        self.operand(&[0x0f, 0xaf], Rdi, Rsi, Some(8));
        self.indexed_disp(0x8d, Rbp, Rbp, Rdi, 3, 0);
        self.load(R11, Rsi, 16);
        self.bytes(&[0x49, 0xc1, 0xe3, 3]);
        let row = self.local();
        self.bind(row);
        self.load(Rdi, Rsi, 32);
        self.load(Rbx, Rsi, 16);
        self.xmm_op(0x66, 0xef, 6, 6);
        for (width, wide) in [(32, true), (16, false), (8, false), (1, false)] {
            let skip = self.local();
            let columns = self.local();
            let inner = self.local();
            if width > 1 {
                self.require_feature(if wide { AVX512F } else { AVX2 }, skip);
            }
            self.immediate(Rbx, Rdi, width);
            self.branch(LESS, skip);
            self.bind(columns);
            let lanes = if wide {
                8
            } else if width > 1 {
                4
            } else {
                1
            };
            let vectors = (width / lanes) as u8;
            for i in 0..vectors {
                if width == 1 {
                    self.xmm_op(0x66, 0xef, 0, 0);
                } else {
                    self.bytes(&[0xc5, 0xfd - 8 * i, 0x57, 0xc0 + 9 * i]);
                }
            }
            self.mov(R8, Rbp);
            self.mov(R9, Rdi);
            self.load(R10, Rsi, 8);
            self.bind(inner);
            if wide {
                self.bytes(&[0x62, 0xd2, 0xfd, 0x48, 0x19, 0x20]);
            } else if width > 1 {
                self.bytes(&[0xc4, 0xc2, 0x7d, 0x19, 0x20]);
            } else {
                self.load_sd(4, R8, 0);
            }
            for i in 0..vectors {
                if wide {
                    self.bytes(&[0x62, 0xd1, 0xdd, 0x48, 0x59, 0x69, i]);
                    self.zmm(1, 0x58, i, i, 5);
                } else if width > 1 {
                    self.bytes(&[0xc4, 0xc1, 0x5d, 0x59, 0x69, 32 * i]);
                    self.packed(1, 0x58, i, i, 5);
                } else {
                    self.sd_mem(0x59, 4, R9, 0);
                    self.xmm_op(0xf2, 0x58, 0, 4);
                }
            }
            self.lea(R8, R8, 8);
            self.operand(&[1], R11, R9, None);
            self.immediate(R10, Rbp, 1);
            self.branch(NOT_EQUAL, inner);
            for i in 0..vectors {
                if width == 1 {
                    self.xmm_op(0xf2, 0x58, 6, 0);
                    continue;
                }
                if wide {
                    self.bytes(&[0x62, 0xf1, 0xfd, 0x48, 0x11, 0x04 + 8 * i, 0x24]);
                } else {
                    self.bytes(&[0xc5, 0xfd, 0x11, 0x04 + 8 * i, 0x24]);
                }
                for lane in 0..lanes {
                    self.sd_mem(0x58, 6, Rsp, lane * 8);
                }
            }
            if width > 1 {
                self.bytes(&[0xc5, 0xf8, 0x77]);
            }
            self.lea(Rdi, Rdi, width * 8);
            self.immediate(Rbx, Rbp, width);
            self.immediate(Rbx, Rdi, width);
            self.branch(GREATER_EQUAL, columns);
            self.bind(skip);
        }
        self.mov(Rbp, R8);
        self.store_sd(Rdx, 0, 6);
        self.lea(Rdx, Rdx, 8);
        self.immediate(Rcx, Rbp, 1);
        self.branch(NOT_EQUAL, row);
        self.load_sd(6, Rsp, 64);
        self.lea(Rsp, Rsp, 80);
        self.stack_reg(Rbx, true);
        self.stack_reg(Rbp, true);
    }
}

impl Asm {
    fn float_chains(
        &mut self,
        inputs: usize,
        init: &[SimdFloatOp],
        body: &[SimdFloatOp],
        result: u8,
    ) {
        self.lea(Rsp, Rsp, -144);
        for d in 6..16 {
            self.store_sd(Rsp, 64 + 8 * (d - 6), d as u8);
        }
        for lanes in [8, 4, 1] {
            let tail = self.local();
            let group = self.local();
            let step = self.local();
            let store = self.local();
            if lanes > 1 {
                self.require_feature(if lanes == 8 { AVX512F } else { AVX2 }, tail);
            }
            self.immediate(Rcx, Rdi, lanes);
            self.branch(LESS, tail);
            self.bind(group);
            for i in 0..lanes {
                self.lea(Rax, Rdi, i);
                self.bytes(&[0xf2, 0x48, 0x0f, 0x2a, 0xc0]);
                if lanes > 1 {
                    self.store_sd(Rsp, 8 * i, 0);
                }
            }
            match lanes {
                8 => self.bytes(&[0x62, 0xf1, 0xfd, 0x48, 0x10, 0x04, 0x24]),
                4 => self.bytes(&[0xc5, 0xfd, 0x10, 0x04, 0x24]),
                _ => {}
            }
            for i in inputs as u8 + 1..14 {
                if lanes > 1 {
                    self.packed(1, 0x57, i, i, i);
                } else {
                    self.xmm_op(0x66, 0xef, i, i);
                }
            }
            for i in 0..inputs {
                self.load_sd(1 + i as u8, Rsi, 16 + 8 * i as i32);
                self.broadcast(lanes, 1 + i as u8);
            }
            self.batch_ops(lanes, init);
            self.load(Rax, Rsi, 8);
            self.test(Rax);
            self.branch(LESS_EQUAL, store);
            // Hoist loop-invariant float constants (and Neg sign bit) into zmm16..zmm31 on AVX-512F.
            let mut hoisted: BTreeMap<u64, u8> = BTreeMap::new();
            if lanes == 8 {
                let mut next_z = 16u8;
                let mut add_const = |a: &mut Self, bits: u64| {
                    if !hoisted.contains_key(&bits) && next_z <= 31 {
                        let z = next_z;
                        next_z += 1;
                        a.imm(R8, bits as i64);
                        a.movq_xmm_gpr(15, R8);
                        a.zmm(2, 0x19, z, 0, 15);
                        hoisted.insert(bits, z);
                    }
                };
                for op in body {
                    match *op {
                        SimdFloatOp::Const { bits, .. } => add_const(self, bits),
                        SimdFloatOp::Neg { .. } => add_const(self, i64::MIN as u64),
                        _ => {}
                    }
                }
            }
            self.bind(step);
            if lanes == 8 && !hoisted.is_empty() {
                self.batch_ops_avx512_hoisted(body, &hoisted);
            } else {
                self.batch_ops(lanes, body);
            }
            self.immediate(Rax, Rbp, 1);
            self.branch(NOT_EQUAL, step);
            self.bind(store);
            let reg = (result & 7) << 3;
            match lanes {
                8 => self.bytes(&[0x62, 0xf1 ^ ((result & 8) << 4), 0xfd, 0x48, 0x11, reg | 2]),
                4 => self.bytes(&[0xc5, 0xfd ^ ((result & 8) << 4), 0x11, reg | 2]),
                _ => self.store_sd(Rdx, 0, result),
            }
            self.lea(Rdi, Rdi, lanes);
            self.lea(Rdx, Rdx, 8 * lanes);
            self.immediate(Rcx, Rbp, lanes);
            self.immediate(Rcx, Rdi, lanes);
            self.branch(GREATER_EQUAL, group);
            if lanes > 1 {
                self.bytes(&[0xc5, 0xf8, 0x77]);
            }
            self.bind(tail);
        }
        for d in 6..16 {
            self.load_sd(d as u8, Rsp, 64 + 8 * (d - 6));
        }
        self.lea(Rsp, Rsp, 144);
    }
    fn broadcast(&mut self, lanes: i32, d: u8) {
        match lanes {
            8 => self.zmm(2, 0x19, d, 0, d),
            4 => self.packed(2, 0x19, d, 0, d),
            _ => {}
        }
    }
    fn batch_ops_avx512_hoisted(&mut self, ops: &[SimdFloatOp], hoisted: &BTreeMap<u64, u8>) {
        use SimdFloatOp::*;
        let mut alias: [Option<u8>; 16] = [None; 16];
        let resolve = |a: &[Option<u8>; 16], reg: u8| -> u8 { a[reg as usize].unwrap_or(reg) };
        for op in ops {
            match *op {
                Const { dst, bits } => {
                    if let Some(&z) = hoisted.get(&bits) {
                        alias[dst as usize] = Some(z);
                    } else {
                        alias[dst as usize] = None;
                        self.imm(R8, bits as i64);
                        self.movq_xmm_gpr(dst, R8);
                        self.broadcast(8, dst);
                    }
                }
                Copy { dst, src } => {
                    let s = resolve(&alias, src);
                    if s >= 16 {
                        alias[dst as usize] = Some(s);
                    } else {
                        alias[dst as usize] = None;
                        if dst != s {
                            self.zmm(1, 0x28, dst, 0, s);
                        }
                    }
                }
                Neg { dst, src } => {
                    let s = resolve(&alias, src);
                    alias[dst as usize] = None;
                    if let Some(&sign_z) = hoisted.get(&(i64::MIN as u64)) {
                        self.zmm(1, 0xef, dst, s, sign_z);
                    } else {
                        self.imm(R8, i64::MIN);
                        self.movq_xmm_gpr(14, R8);
                        self.broadcast(8, 14);
                        self.zmm(1, 0xef, dst, s, 14);
                    }
                }
                Add { dst, lhs, rhs }
                | Sub { dst, lhs, rhs }
                | Mul { dst, lhs, rhs }
                | Div { dst, lhs, rhs } => {
                    let code = match op {
                        Add { .. } => 0x58,
                        Sub { .. } => 0x5c,
                        Mul { .. } => 0x59,
                        _ => 0x5e,
                    };
                    let l = resolve(&alias, lhs);
                    let r = resolve(&alias, rhs);
                    alias[dst as usize] = None;
                    self.zmm(1, code, dst, l, r);
                }
                SelectCmp {
                    dst,
                    cmp,
                    lhs,
                    rhs,
                    then_v,
                    else_v,
                } => {
                    let (l0, r0) = if matches!(cmp, 2 | 3) {
                        (rhs, lhs)
                    } else {
                        (lhs, rhs)
                    };
                    let l = resolve(&alias, l0);
                    let r = resolve(&alias, r0);
                    let tv = resolve(&alias, then_v);
                    let ev = resolve(&alias, else_v);
                    let pred = [1, 2, 1, 2, 0, 4][cmp as usize];
                    alias[dst as usize] = None;
                    self.zmm(1, 0xc2, 1, l, r);
                    self.bytes(&[pred]);
                    self.zmm(2, 0x65, dst, ev, tv);
                    let mask = self.code.len() - 3;
                    self.code[mask] |= 1;
                }
            }
        }
        // Materialize any register still aliased to a hoisted constant before loop exit / next step.
        for (reg, &z_opt) in alias.iter().enumerate().take(14) {
            if let Some(z) = z_opt {
                self.zmm(1, 0x28, reg as u8, 0, z);
            }
        }
    }

    fn batch_ops(&mut self, lanes: i32, ops: &[SimdFloatOp]) {
        use SimdFloatOp::*;
        for op in ops {
            match *op {
                Const { dst, bits } => {
                    self.imm(R8, bits as i64);
                    self.movq_xmm_gpr(dst, R8);
                    self.broadcast(lanes, dst);
                }
                Copy { dst, src } => match lanes {
                    8 => self.zmm(1, 0x28, dst, 0, src),
                    4 => self.packed(1, 0x28, dst, 0, src),
                    _ => self.movapd(dst, src),
                },
                Neg { dst, src } => {
                    self.imm(R8, i64::MIN);
                    self.movq_xmm_gpr(14, R8);
                    self.broadcast(lanes, 14);
                    match lanes {
                        8 => self.zmm(1, 0xef, dst, src, 14),
                        4 => self.packed(1, 0x57, dst, src, 14),
                        _ => {
                            self.movapd(dst, src);
                            self.xmm_op(0x66, 0x57, dst, 14);
                        }
                    }
                }
                Add { dst, lhs, rhs }
                | Sub { dst, lhs, rhs }
                | Mul { dst, lhs, rhs }
                | Div { dst, lhs, rhs } => {
                    let code = match op {
                        Add { .. } => 0x58,
                        Sub { .. } => 0x5c,
                        Mul { .. } => 0x59,
                        _ => 0x5e,
                    };
                    match lanes {
                        8 => self.zmm(1, code, dst, lhs, rhs),
                        4 => self.packed(1, code, dst, lhs, rhs),
                        _ => {
                            self.movapd(14, lhs);
                            self.xmm_op(0xf2, code, 14, rhs);
                            self.movapd(dst, 14);
                        }
                    }
                }
                SelectCmp {
                    dst,
                    cmp,
                    lhs,
                    rhs,
                    then_v,
                    else_v,
                } => {
                    let (l, r) = if matches!(cmp, 2 | 3) {
                        (rhs, lhs)
                    } else {
                        (lhs, rhs)
                    };
                    let pred = [1, 2, 1, 2, 0, 4][cmp as usize];
                    match lanes {
                        8 => {
                            self.zmm(1, 0xc2, 1, l, r);
                            self.bytes(&[pred]);
                            self.zmm(2, 0x65, dst, else_v, then_v);
                            let mask = self.code.len() - 3;
                            self.code[mask] |= 1;
                        }
                        4 => {
                            self.packed(1, 0xc2, 14, l, r);
                            self.bytes(&[pred]);
                            self.packed(3, 0x4b, dst, else_v, then_v);
                            self.bytes(&[0xe0]);
                        }
                        _ => {
                            self.movapd(14, l);
                            self.cmpsd(14, r, pred);
                            self.movapd(15, then_v);
                            self.xmm_op(0x66, 0x54, 15, 14);
                            self.xmm_op(0x66, 0x55, 14, else_v);
                            self.xmm_op(0x66, 0x56, 15, 14);
                            self.movapd(dst, 15);
                        }
                    }
                }
            }
        }
    }
}

use crate::ir::CoupledModLane;
pub(super) fn coupled_safe(m: i64, lanes: &[CoupledModLane]) -> bool {
    m <= SIMD_LIMIT
        && lanes.iter().all(|l| {
            let w = l.other.map_or(0, |(_, w, _)| w);
            l.mul >= 0
                && w >= 0
                && l.add >= 0
                && (m - 1) as i128 * (l.mul as i128 + w as i128) + (l.add as i128) < 1i128 << 52
        })
}
// Below 2^50, adding half a unit centers the quotient far enough from
// either rounding boundary. Up to 2^52 the reciprocal product error is
// less than 1/m, so only exact multiples can need one correction (m -> 0).
pub(super) fn centered_reciprocal(m: i64, lanes: &[CoupledModLane]) -> bool {
    lanes
        .iter()
        .all(|l| (m - 1) * (l.mul + l.other.map_or(0, |(_, w, _)| w)) + l.add < 1 << 50)
}
pub(super) fn transition(data: &mut Vec<u8>, m: i64, lanes: &[CoupledModLane]) -> usize {
    let n = lanes.len() + 1;
    let mut matrix = vec![0i64; n * n];
    matrix[n * n - 1] = 1;
    for (i, l) in lanes.iter().enumerate() {
        matrix[i * n + i] = l.mul % m;
        matrix[i * n + n - 1] = l.add % m;
        if let Some((j, w, new)) = l.other {
            let j = j as usize;
            for k in 0..n {
                let base = if new {
                    matrix[j * n + k]
                } else {
                    i64::from(j == k)
                };
                matrix[i * n + k] = (matrix[i * n + k] + (w % m) * base) % m;
            }
        }
    }
    let off = data.len();
    for x in matrix {
        data.extend(x.to_le_bytes());
    }
    off
}
impl Asm {
    // RSI (n x n) times RDI (n x cols) into R10. At most nine
    // products of residues below 2^25 fit in one unsigned dividend.
    fn matrix_product(&mut self) {
        self.bind(MatrixProduct);
        let saved = [Rbx, Rbp, R14, R15];
        for r in saved {
            self.stack_reg(r, false);
        }
        self.mov(Rbx, R8);
        let row = self.local();
        let col = self.local();
        let inner = self.local();
        self.bind(row);
        self.imm(Rbp, 0);
        self.bind(col);
        self.mov(R14, Rsi);
        self.indexed(0x8d, R15, Rdi, Rbp, 3);
        self.mov(Rdx, R8);
        self.imm(Rax, 0);
        self.bind(inner);
        self.load(R11, R14, 0);
        self.operand(&[0x0f, 0xaf], R11, R15, Some(0));
        self.operand(&[1], R11, Rax, None);
        self.lea(R14, R14, 8);
        self.indexed(0x8d, R15, R15, Rcx, 3);
        self.immediate(Rdx, Rbp, 1);
        self.branch(NOT_EQUAL, inner);
        self.bytes(&[0x49, 0xf7, 0xf1]); // div r9
        self.store(R10, 0, Rdx);
        self.lea(R10, R10, 8);
        self.lea(Rbp, Rbp, 1);
        self.cmp(Rbp, Rcx);
        self.branch(LESS, col);
        self.mov(Rsi, R14);
        self.immediate(Rbx, Rbp, 1);
        self.branch(NOT_EQUAL, row);
        for r in saved.into_iter().rev() {
            self.stack_reg(r, true);
        }
        self.bytes(&[0xc3]);
    }

    fn coupled(&mut self, m: i64, steps: VReg, lanes: &[CoupledModLane]) {
        let fast = coupled_safe(m, lanes);
        let frame = if fast { 5696 } else { 208 };
        self.lea(Rsp, Rsp, -frame);
        for (i, l) in lanes.iter().enumerate() {
            self.get(Rax, l.init);
            self.store(Rsp, 8 * i as i32, Rax);
        }
        self.get(Rcx, steps);
        self.imm(R11, 0);
        let scalar = self.local();
        let done = self.local();
        if fast {
            self.immediate(Rcx, Rdi, 256);
            self.branch(LESS, scalar);
            for i in 0..lanes.len() {
                self.load(Rax, Rsp, 8 * i as i32);
                self.immediate(Rax, Rdi, m as i32);
                self.branch(ABOVE_EQUAL, scalar);
            }
            let narrow = self.local();
            let prepare = self.local();
            let size = self.local();
            self.require_feature(AVX512F, narrow);
            self.imm(Rax, 8);
            self.jump(size);
            self.bind(narrow);
            self.require_feature(AVX2, scalar);
            self.imm(Rax, 4);
            self.bind(size);
            self.store(Rsp, 120, Rax);
            self.immediate(Rcx, Rdi, 500_000);
            self.branch(LESS, prepare);
            self.stack_reg(Rcx, false);
            self.call(PoolSize);
            self.stack_reg(Rcx, true);
            self.operand(&[0x0f, 0xaf], Rax, Rsp, Some(120));
            self.bind(prepare);
            self.coupled_seeds(m, lanes);
            let avx2 = self.local();
            let tail = self.local();
            let chunk = self.local();
            let serial = self.local();
            self.lea(Rsi, Rsp, 1600);
            self.load(Rdx, Rsp, 88);
            self.load(Rcx, Rsp, 96);
            self.operand(&[0x3b], Rcx, Rsp, Some(120));
            self.branch(EQUAL, serial);
            self.load(Rax, R13, POOL);
            self.load(Rcx, Rax, 16);
            self.parallel_sum(chunk, false);
            self.jump(tail);
            self.bind(serial);
            self.imm(Rdi, 0);
            self.imm(Rcx, 1);
            self.call(chunk);
            self.jump(tail);
            self.bind(chunk);
            self.require_feature(AVX512F, avx2);
            self.coupled_vectors(m, lanes, true);
            self.bytes(&[0xc3]);
            self.bind(avx2);
            self.coupled_vectors(m, lanes, false);
            self.bytes(&[0xc3]);
            self.bind(tail);
            self.mov(R11, Rax);
            self.load(Rcx, Rsp, 80);
        }
        self.bind(scalar);
        self.test(Rcx);
        self.branch(LESS_EQUAL, done);
        self.imm(R9, m);
        let body = self.local();
        self.bind(body);
        for i in 0..lanes.len() {
            self.load(Rax, Rsp, 8 * i as i32);
            self.store(Rsp, 128 + 8 * i as i32, Rax);
        }
        for (i, l) in lanes.iter().enumerate() {
            self.imm(Rax, l.mul);
            self.operand(&[0x0f, 0xaf], Rax, Rsp, Some(128 + 8 * i as i32));
            if let Some((j, w, new)) = l.other {
                self.imm(R8, w);
                self.operand(
                    &[0x0f, 0xaf],
                    R8,
                    Rsp,
                    Some(if new { 0 } else { 128 } + 8 * j as i32),
                );
                self.operand(&[1], R8, Rax, None);
            }
            self.imm(R8, l.add);
            self.operand(&[1], R8, Rax, None);
            self.bytes(&[0x48, 0x99, 0x49, 0xf7, 0xf9]);
            self.store(Rsp, 8 * i as i32, Rdx);
            self.imm(R8, l.acc_weight);
            self.operand(&[0x0f, 0xaf], Rdx, R8, None);
            self.operand(&[1], Rdx, R11, None);
        }
        self.immediate(Rcx, Rbp, 1);
        self.branch(NOT_EQUAL, body);
        self.bind(done);
        self.mov(Rax, R11);
        self.lea(Rsp, Rsp, frame);
    }

    // RAX = number of time slices. Build M^S by scanning the exponent
    // from its leading bit, then apply it once per seed, including the tail.
    fn coupled_seeds(&mut self, m: i64, lanes: &[CoupledModLane]) {
        let n = lanes.len() as i64 + 1;
        let off = transition(&mut self.data, m, lanes);
        self.store(Rsp, 96, Rax);
        self.mov(R8, Rax);
        self.mov(Rax, Rcx);
        self.imm(Rdx, 0);
        self.bytes(&[0x49, 0xf7, 0xf0]);
        self.store(Rsp, 80, Rdx);
        self.store(Rsp, 88, Rax);
        self.bytes(&[0x48, 0x0f, 0xbd, 0xc8]); // bsr rcx,rax
        self.imm(Rax, 1);
        self.store(Rsp, 8 * (n - 1) as i32, Rax);
        self.bytes(&[0x48, 0xd3, 0xe0]);
        self.store(Rsp, 104, Rax);
        self.imm(R8, n);
        self.imm(R9, m);
        self.address(Rsi, off);
        self.lea(Rdi, Rsp, 256);
        self.imm(Rcx, n * n);
        self.bytes(&[0xf3, 0x48, 0xa5]);
        let bit = self.local();
        let copy = self.local();
        let seeds = self.local();
        self.bind(bit);
        self.load(Rax, Rsp, 104);
        self.bytes(&[0x48, 0xd1, 0xe8]);
        self.branch(EQUAL, seeds);
        self.store(Rsp, 104, Rax);
        self.lea(Rsi, Rsp, 256);
        self.mov(Rdi, Rsi);
        self.lea(R10, Rsp, 912);
        self.imm(Rcx, n);
        self.call(MatrixProduct);
        self.load(Rax, Rsp, 104);
        self.operand(&[0x85], Rax, Rsp, Some(88));
        self.branch(EQUAL, copy);
        self.lea(Rsi, Rsp, 912);
        self.address(Rdi, off);
        self.lea(R10, Rsp, 256);
        self.call(MatrixProduct);
        self.jump(bit);
        self.bind(copy);
        self.lea(Rsi, Rsp, 912);
        self.lea(Rdi, Rsp, 256);
        self.imm(Rcx, n * n);
        self.bytes(&[0xf3, 0x48, 0xa5]);
        self.jump(bit);
        self.bind(seeds);
        self.imm(Rax, 0);
        self.store(Rsp, 112, Rax);
        let seed = self.local();
        self.bind(seed);
        self.indexed(0x8d, Rdi, Rsp, Rax, 3);
        for i in 0..lanes.len() as i32 {
            self.load(Rax, Rsp, 8 * i);
            self.bytes(&[0xf2, 0x48, 0x0f, 0x2a, 0xc0]);
            self.store_sd(Rdi, 1600 + 512 * i, 0);
        }
        self.lea(Rsi, Rsp, 256);
        self.mov(Rdi, Rsp);
        self.lea(R10, Rsp, 912);
        self.imm(Rcx, 1);
        self.call(MatrixProduct);
        self.lea(Rsi, Rsp, 912);
        self.mov(Rdi, Rsp);
        self.imm(Rcx, n);
        self.bytes(&[0xf3, 0x48, 0xa5]);
        self.load(Rax, Rsp, 112);
        self.lea(Rax, Rax, 1);
        self.store(Rsp, 112, Rax);
        self.operand(&[0x3b], Rax, Rsp, Some(96));
        self.branch(LESS, seed);
    }
}

impl Asm {
    fn packed_memory(&mut self, wide: bool, store: bool, d: u8, base: Reg, off: i32) {
        let ext = (d & 8) << 4;
        if wide {
            self.bytes(&[0x62, 0xf1 ^ ext, 0xfd, 0x48]);
        } else {
            self.bytes(&[0xc5, 0xfd ^ ext]);
        }
        self.bytes(&[
            if store { 0x11 } else { 0x10 },
            0x80 | ((d & 7) << 3) | base as u8,
        ]);
        if base == Rsp {
            self.bytes(&[0x24]);
        }
        self.bytes(&off.to_le_bytes());
    }
    fn vector_constant(&mut self, wide: bool, d: u8, x: f64) {
        self.imm(Rax, x.to_bits() as i64);
        self.bytes(&[
            0xc4,
            0xe1 ^ ((d & 8) << 4),
            0xf9,
            0x6e,
            0xc0 | ((d & 7) << 3),
        ]);
        self.broadcast(if wide { 8 } else { 4 }, d);
    }
    fn coupled_vectors(&mut self, m: i64, lanes: &[CoupledModLane], wide: bool) {
        let op = if wide { Self::zmm } else { Self::packed };
        let centered = centered_reciprocal(m, lanes);
        self.lea(Rsp, Rsp, -1104);
        for d in 6..16 {
            self.store_sd(Rsp, 1024 + 8 * (d - 6), d as u8);
        }
        self.bytes(&[0x48, 0xc1, 0xe7, if wide { 6 } else { 5 }]);
        self.operand(&[1], Rdi, Rsi, None);
        self.imm(R11, 0);
        self.vector_constant(wide, 13, 0.5);
        self.vector_constant(wide, 14, m as f64);
        self.vector_constant(wide, 15, 1. / m as f64);
        let group = self.local();
        let chunk = self.local();
        let body = self.local();
        self.bind(group);
        for i in 0..lanes.len() as u8 {
            self.packed_memory(wide, false, i, Rsi, 512 * i as i32);
        }
        self.mov(R8, Rdx);
        self.bind(chunk);
        self.imm(R9, 16384);
        self.cmp(R8, R9);
        self.cmov(LESS, R9, R8);
        self.operand(&[0x29], R9, R8, None);
        op(self, 1, 0xef, 8, 8, 8);
        for i in 0..lanes.len() as i32 {
            self.packed_memory(wide, true, 8, Rsp, 64 * i);
        }
        self.bind(body);
        for (i, l) in lanes.iter().enumerate() {
            let d = i as u8;
            if lanes[i + 1..]
                .iter()
                .any(|next| matches!(next.other,Some((j,_,false)) if j==d))
            {
                self.packed_memory(wide, true, d, Rsp, 512 + 64 * i as i32);
            }
            self.vector_constant(wide, 8, l.mul as f64);
            op(self, 1, 0x59, 8, d, 8);
            if let Some((j, w, new)) = l.other {
                let base = if !new && j < d {
                    self.packed_memory(wide, false, 10, Rsp, 512 + 64 * j as i32);
                    10
                } else {
                    j
                };
                self.vector_constant(wide, 9, w as f64);
                op(self, 1, 0x59, 9, base, 9);
                op(self, 1, 0x58, 8, 8, 9);
            }
            if l.add != 0 {
                self.vector_constant(wide, 9, l.add as f64);
                op(self, 1, 0x58, 8, 8, 9);
            }
            if centered {
                op(self, 1, 0x58, 9, 8, 13);
            }
            op(self, 1, 0x59, 9, if centered { 9 } else { 8 }, 15);
            op(self, 3, 9, 9, 0, 9);
            self.bytes(&[1]);
            op(self, 1, 0x59, 9, 9, 14);
            op(self, 1, 0x5c, d, 8, 9);
            if !centered {
                if wide {
                    self.zmm(1, 0xc2, 1, d, 14);
                    self.bytes(&[1]); // k1 = r < m
                    self.zmm(1, 0x28, d, 0, d);
                    let mask = self.code.len() - 3;
                    self.code[mask] |= 0x81;
                } else {
                    self.packed(1, 0xc2, 9, d, 14);
                    self.bytes(&[1]);
                    self.packed(1, 0x54, d, d, 9);
                }
            }
            self.packed_memory(wide, false, 10, Rsp, 64 * i as i32);
            op(self, 1, 0x58, 10, 10, d);
            self.packed_memory(wide, true, 10, Rsp, 64 * i as i32);
        }
        self.immediate(R9, Rbp, 1);
        self.branch(NOT_EQUAL, body);
        for (i, l) in lanes.iter().enumerate() {
            self.imm(R10, 0);
            for j in 0..if wide { 8 } else { 4 } {
                self.load(Rax, Rsp, 64 * i as i32 + 8 * j);
                self.bytes(&[0xc4, 0x61, 0xf9, 0x6e, 0xc0, 0xc4, 0xc1, 0xfb, 0x2c, 0xc0]);
                self.operand(&[1], Rax, R10, None);
            }
            self.imm(Rax, l.acc_weight);
            self.operand(&[0x0f, 0xaf], Rax, R10, None);
            self.operand(&[1], Rax, R11, None);
        }
        self.test(R8);
        self.branch(NOT_EQUAL, chunk);
        self.lea(Rsi, Rsi, if wide { 64 } else { 32 });
        self.immediate(Rcx, Rbp, 1);
        self.branch(NOT_EQUAL, group);
        self.bytes(&[0xc5, 0xf8, 0x77]);
        for d in 6..16 {
            self.load_sd(d as u8, Rsp, 1024 + 8 * (d - 6));
        }
        self.lea(Rsp, Rsp, 1104);
        self.mov(Rax, R11);
    }
}
